"""Deterministic floating-point conditioning, fair-baseline, ablation & scaling suite (v2).

Remediates all v1.0.0 numerical & statistical findings:
  1. Cross-process determinism: replaces Python `hash()` with SHA-256 `stable_seed_offset`.
  2. True i.i.d. symmetric Gaussian noise (zero Frobenius-sphere normalization):
       E_{pp} ~ N(0, sigma_e^2),  E_{pq} = E_{qp} ~ N(0, sigma_e^2 / 2) (p < q),
       with sigma_e = sigma / sqrt(m_tri), m_tri = (u+1)(u+2)/2, so E[||E||_F^2] = sigma^2
       and Cov(svec(E)) = sigma_e^2 I_{m_tri}.
  3. Exact matched classical linearized Gaussian Cramér-Rao lower bound (CRLB):
       - Theoretical RMS CRLB  vs. empirical RMS relative Frobenius error
       - Theoretical Gaussian-linearized median reference vs. empirical median (with IQR & 95% CI)
       - Both conditional (finite-only) and unconditional medians + pass_1e3_rate + finite_rate.
  4. Fair baselines & ablations: raw K=L+2 peeling, K=L+2 + LM, matched-budget cold-start
     multistart K=6 LM, Ho-Kalman block-Hankel SVD realization diagnostic, K6_ref, K6_dual,
     K6_specJ (with and without SVD singular-tail branch), K6_specJ + LM, and clearly labeled
     diagnostic-only near-truth oracle LM.
  5. Spectral-norm assumption & independent rho robustness: benchmarks user-specified
     inaccurate rho / ||M(H)||_2 in [0.90, 2.00] AND observable-only rho_obs = 2 + sqrt(lmax(L_4 - I_u))
     computed strictly from noisy R_4 without ground-truth H.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np


# =============================================================================
# 1. Deterministic Seeding & Exact Float64 Forward Operator / Analytical Jacobian
# =============================================================================


def stable_seed_offset(fname: str, nm: str, sig: float) -> int:
    """Process-independent deterministic 64-bit seed offset using SHA-256 (zero Python hash())."""
    key = f"{fname}|{nm}|{float(sig).hex()}".encode("utf-8")
    return int.from_bytes(hashlib.sha256(key).digest()[:8], "big") % 100000


def stable_tag_seed(base_seed: int, tag: str) -> int:
    """Process-independent deterministic 32-bit child seed from (base_seed, tag)."""
    key = f"{int(base_seed)}|{tag}".encode("utf-8")
    return int.from_bytes(hashlib.sha256(key).digest()[:4], "big")


def build_M_float64(H: np.ndarray) -> np.ndarray:
    """Construct the symmetric (2u + 1 + L) x (2u + 1 + L) operator M(H) in float64."""
    H = np.asarray(H, dtype=np.float64)
    u, L = H.shape
    s = u + 1
    d = s + u + L
    M = np.zeros((d, d), dtype=np.float64)
    for i in range(u):
        M[i, s + i] = 1.0
        M[s + i, i] = 1.0
    M[u, s + u] = 1.0
    M[s + u, u] = 1.0
    for j in range(L - 1):
        M[s + u + j, s + u + j + 1] = 1.0
        M[s + u + j + 1, s + u + j] = 1.0
    M[s : s + u, s + u : s + u + L] = H
    M[s + u : s + u + L, s : s + u] = H.T
    return M


def observe_float64(H: np.ndarray, K: int) -> np.ndarray:
    """Return exact float64 readings R[0..K] of shape (K+1, u+1, u+1)."""
    H = np.asarray(H, dtype=np.float64)
    u, _L = H.shape
    s = u + 1
    M = build_M_float64(H)
    d = M.shape[0]
    V = np.zeros((d, s), dtype=np.float64)
    V[:s, :] = np.eye(s, dtype=np.float64)
    R = np.zeros((K + 1, s, s), dtype=np.float64)
    R[0] = np.eye(s, dtype=np.float64)
    for k in range(1, K + 1):
        V = M @ V
        blk = V[:s, :]
        R[k] = 0.5 * (blk + blk.T)
    return R


def _upper_tri_indices(s: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Upper-triangular indices (rows, cols) and Frobenius-isometric weights (1 diag, sqrt(2) off-diag)."""
    rs, cs = np.triu_indices(s)
    mult = np.where(rs == cs, 1.0, math.sqrt(2.0))
    return rs, cs, mult


def _sample_iid_sym_gaussian(s: int, sigma_block_rms: float, rng: np.random.Generator) -> np.ndarray:
    """Sample true i.i.d. symmetric Gaussian matrix E with Cov(svec(E)) = (sigma^2 / m_tri) I.

    Diagonal entries ~ N(0, sigma_e^2), off-diagonal entries ~ N(0, sigma_e^2 / 2),
    where sigma_e = sigma_block_rms / sqrt(m_tri), m_tri = s(s+1)/2.
    Therefore E[||E||_F^2] = sigma_block_rms^2 identically (NO Frobenius-sphere normalization).
    """
    rs, cs, mult = _upper_tri_indices(s)
    m_tri = len(rs)
    sigma_e = float(sigma_block_rms) / math.sqrt(m_tri)
    z = rng.standard_normal(m_tri) * sigma_e
    E = np.zeros((s, s), dtype=np.float64)
    E[rs, cs] = z / mult
    E[cs, rs] = E[rs, cs]
    return E


def observe_and_jacobian_float64(
    H: np.ndarray,
    K: int,
    block_weights: Optional[np.ndarray] = None,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Compute readings R[0..K], weighted isometric upper-tri vector y (k=3..K), and exact Jacobian J."""
    H = np.asarray(H, dtype=np.float64)
    u, L = H.shape
    s = u + 1
    M = build_M_float64(H)
    d = M.shape[0]
    V = np.zeros((K + 1, d, s), dtype=np.float64)
    V[0, :s, :] = np.eye(s, dtype=np.float64)
    R = np.zeros((K + 1, s, s), dtype=np.float64)
    R[0] = np.eye(s, dtype=np.float64)
    for k in range(1, K + 1):
        V[k] = M @ V[k - 1]
        blk = V[k, :s, :]
        R[k] = 0.5 * (blk + blk.T)

    if block_weights is None:
        block_weights = np.ones(K + 1, dtype=np.float64)

    rs, cs, mult = _upper_tri_indices(s)
    m_tri = len(rs)
    n_blocks = max(0, K - 2)
    y = np.zeros(n_blocks * m_tri, dtype=np.float64)
    J = np.zeros((n_blocks * m_tri, u * L), dtype=np.float64)

    VU = V[:, s : s + u, :]
    VW = V[:, s + u : s + u + L, :]

    for idx_b, k in enumerate(range(3, K + 1)):
        wk = float(block_weights[k])
        row0 = idx_b * m_tri
        y[row0 : row0 + m_tri] = wk * mult * R[k, rs, cs]
        T = np.einsum("ria,rjb->ijab", VU[:k], VW[k - 1 :: -1])
        dR = T + np.swapaxes(T, 2, 3)
        dR_tri = dR[:, :, rs, cs].reshape(u * L, m_tri).T
        J[row0 : row0 + m_tri, :] = (wk * mult)[:, None] * dR_tri

    return R, y, J


def estimate_rho_observable_from_R4(R_obs: np.ndarray, u: int, slack: float = 1.05) -> float:
    """Observable-only spectral upper bound on ||M(H)||_2 using ONLY noisy R_4 (zero ground-truth H).

    Uses Weyl's inequality: M(H) = M_0 + B(H) where ||M_0||_2 < 2 (decoupled S-U stars and path P_{L+1})
    and ||B(H)||_2 = ||H||_2 = sqrt(lambda_max(H H^T)) = sqrt(lambda_max(L_4 - I_u)).
    """
    L4 = R_obs[4, :u, :u]
    evals = np.linalg.eigvalsh(0.5 * (L4 + L4.T) - np.eye(u, dtype=np.float64))
    h_op_est = math.sqrt(max(float(evals[-1]), 0.0))
    return float(slack) * (2.0 + h_op_est)


def _linearized_gaussian_median_rel(
    svals: np.ndarray,
    sigma_e: float,
    h_norm: float,
    n_draws: int = 2000,
    seed: int = 1234567,
) -> float:
    """Deterministic median of ||delta H||_F / ||H||_F when delta H ~ N(0, sigma_e^2 (J^T J)^{-1})."""
    if len(svals) == 0 or svals[-1] <= 0:
        return float("inf")
    inv_var = (sigma_e / svals) ** 2  # eigenvalues of Cov(delta H)
    rng = np.random.default_rng(seed)
    z2 = rng.standard_normal((n_draws, len(svals))) ** 2
    norms = np.sqrt(z2 @ inv_var) / h_norm
    return float(np.median(norms))


def observation_jacobian_conditioning(
    H: np.ndarray,
    K: int,
    *,
    noise_model: str = "relative_per_moment",
    phys_alpha: float = 1.25,
    rho_override: Optional[float] = None,
) -> Dict[str, float]:
    """Exact classical linearized Gaussian CRLB & Jacobian conditioning for H |-> (R_3..R_K)."""
    u = H.shape[0]
    s = u + 1
    m_tri = s * (s + 1) // 2
    R_clean = observe_float64(H, K)
    if noise_model == "relative_per_moment":
        w = np.array([1.0 / max(np.linalg.norm(R_clean[k], "fro"), 1.0) for k in range(K + 1)])
    elif noise_model == "physical_normalized_additive":
        rho = float(rho_override) if rho_override is not None else phys_alpha * float(np.linalg.norm(build_M_float64(H), 2))
        w = np.array([rho ** (-k) for k in range(K + 1)])
    else:
        raise ValueError(f"Unknown noise_model: {noise_model}")

    _, _, J = observe_and_jacobian_float64(H, K, block_weights=w)
    svals = np.linalg.svd(J, compute_uv=False)
    smax = float(svals[0]) if len(svals) else 0.0
    smin = float(svals[-1]) if len(svals) else 0.0
    cond = (smax / smin) if smin > 0 else float("inf")
    h_norm = max(float(np.linalg.norm(H, "fro")), 1e-30)
    # Since Cov(svec(E_k)) = (sigma^2 / m_tri) I, per-sigma_e = 1 / sqrt(m_tri):
    sigma_e_unit = 1.0 / math.sqrt(m_tri)
    rms_amp = float(sigma_e_unit * math.sqrt(np.sum(1.0 / np.maximum(svals ** 2, 1e-300))) / h_norm) if smin > 0 else float("inf")
    med_amp = _linearized_gaussian_median_rel(svals, sigma_e_unit, h_norm)
    return {
        "sigma_max": smax,
        "sigma_min": smin,
        "cond": cond,
        "classical_crlb_rms_rel_per_sigma": rms_amp,
        "classical_crlb_median_rel_per_sigma": med_amp,
    }


def add_symmetric_noise(
    R_clean: np.ndarray,
    sigma: float,
    rng: np.random.Generator,
    *,
    noise_model: str = "relative_per_moment",
    rho: Optional[float] = None,
    weight_rho: Optional[float] = None,
    legacy_sphere_norm: bool = False,
) -> Tuple[np.ndarray, np.ndarray]:
    """Perturb R_clean[3..K] with true i.i.d. symmetric Gaussian noise; keep structural R_0..R_2 exact.

    When `legacy_sphere_norm=True` (used ONLY for archived v1 comparison audit), reproduces v1.0.0's
    Frobenius-sphere normalization; default `False` uses true i.i.d. symmetric Gaussian noise.
    `weight_rho` optionally supplies an estimator-side spectral scale independent of true `rho`.
    """
    R_noisy = R_clean.copy()
    K = R_clean.shape[0] - 1
    s = R_clean.shape[1]
    weights = np.ones(K + 1, dtype=np.float64)

    for k in range(3, K + 1):
        if legacy_sphere_norm:
            E = rng.standard_normal((s, s))
            Esym = 0.5 * (E + E.T)
            en = float(np.linalg.norm(Esym, "fro"))
            Esym = Esym / max(en, 1e-30)
            noise_blk = sigma * Esym
        else:
            noise_blk = _sample_iid_sym_gaussian(s, sigma, rng)

        if noise_model == "relative_per_moment":
            scale = max(float(np.linalg.norm(R_clean[k], "fro")), 1.0)
            R_noisy[k] = R_clean[k] + scale * noise_blk
            weights[k] = 1.0 / max(float(np.linalg.norm(R_noisy[k], "fro")), 1.0)
        elif noise_model == "physical_normalized_additive":
            if rho is None or rho <= 0:
                raise ValueError("rho > 0 required for physical_normalized_additive noise model")
            R_noisy[k] = R_clean[k] + (rho ** k) * noise_blk
            w_scale = float(weight_rho) if (weight_rho is not None and weight_rho > 0) else float(rho)
            weights[k] = w_scale ** (-k)
        else:
            raise ValueError(f"Unknown noise_model: {noise_model}")
    return R_noisy, weights


# =============================================================================
# 2. Float64 Decoders, Fair Baselines & Ablation Variants
# =============================================================================


@dataclass
class FloatDecodeResult:
    method: str
    status: str  # "ok" | "failed"
    depth_used: int
    H: Optional[np.ndarray]
    branch: str = ""
    rel_replay_residual: float = float("inf")
    wall_ms: float = 0.0
    diagnostics: Dict[str, Any] = None


def _safe_half_sq_norm(r: np.ndarray) -> float:
    """Overflow-safe 0.5 * ||r||_2^2 returning +inf instead of silent overflow/NaN."""
    if not np.all(np.isfinite(r)):
        return float("inf")
    if r.size == 0:
        return 0.0
    m = float(np.max(np.abs(r)))
    if m > 1e140:
        return float("inf")
    val = 0.5 * float(np.dot(r, r))
    return val if math.isfinite(val) else float("inf")


def _weighted_replay_residual(
    H: Optional[np.ndarray],
    R_obs: np.ndarray,
    K: int,
    block_weights: np.ndarray,
) -> float:
    if H is None or not np.all(np.isfinite(H)):
        return float("inf")
    if float(np.linalg.norm(H, "fro")) > 1e6:
        return float("inf")
    R_hat = observe_float64(H, K)
    if not np.all(np.isfinite(R_hat)):
        return float("inf")
    num = 0.0
    den = 0.0
    for k in range(3, K + 1):
        wk = float(block_weights[k])
        diff = wk * (R_hat[k] - R_obs[k])
        ref = wk * R_obs[k]
        if not np.all(np.isfinite(diff)) or float(np.max(np.abs(diff))) > 1e140:
            return float("inf")
        num += float(np.sum(diff * diff))
        den += float(np.sum(ref * ref))
    if not math.isfinite(num):
        return float("inf")
    return math.sqrt(num / max(den, 1e-300))


def _peel_prefix_columns_float64(R: np.ndarray, u: int, num_cols: int) -> np.ndarray:
    polys: List[Dict[Tuple[int, int], float]] = [
        {(0, u): 1.0},
        {(1, u): 1.0},
    ]
    cols = np.zeros((u, num_cols), dtype=np.float64)
    for j in range(1, num_cols + 1):
        wj = polys[j]
        hj = np.zeros(u, dtype=np.float64)
        for (p, a), coeff in wj.items():
            hj += coeff * R[p + 2, :u, a]
        cols[:, j - 1] = hj
        if j < num_cols:
            nxt: Dict[Tuple[int, int], float] = {}
            for (p, a), coeff in wj.items():
                nxt[(p + 1, a)] = nxt.get((p + 1, a), 0.0) + coeff
            for (p, a), coeff in polys[j - 1].items():
                nxt[(p, a)] = nxt.get((p, a), 0.0) - coeff
            for i in range(u):
                nxt[(1, i)] = nxt.get((1, i), 0.0) - float(hj[i])
            polys.append({k: v for k, v in nxt.items() if abs(v) > 0.0})
    return cols


def decode_col_by_col_float64(
    R_obs: np.ndarray,
    u: int,
    L: int,
    block_weights: np.ndarray,
) -> FloatDecodeResult:
    """Raw K = L + 2 column-by-column polynomial peeling (no iterative refinement)."""
    t0 = time.perf_counter()
    K = L + 2
    H = _peel_prefix_columns_float64(R_obs[: K + 1], u, L)
    dt = (time.perf_counter() - t0) * 1e3
    res = _weighted_replay_residual(H, R_obs, K, block_weights)
    return FloatDecodeResult("col_by_col_kL2", "ok", K, H, "poly_peel", res, dt, {})


def decode_eight_step_float64(
    R_obs: np.ndarray,
    u: int,
    L: int,
    block_weights: np.ndarray,
) -> FloatDecodeResult:
    """K = L + 1 fallback using h_1..h_{L-1} plus least-squares solve of h_{L-1} h_L^T + h_L h_{L-1}^T."""
    t0 = time.perf_counter()
    K = L + 1
    first = _peel_prefix_columns_float64(R_obs[: K + 1], u, L - 1)
    G1 = R_obs[5, :u, :u]
    rem = G1.copy()
    for j in range(L - 2):
        h_a, h_b = first[:, j], first[:, j + 1]
        rem -= np.outer(h_a, h_b) + np.outer(h_b, h_a)
    rem = 0.5 * (rem + rem.T)
    u_vec = first[:, L - 2]
    norm_sq = float(np.dot(u_vec, u_vec))
    if norm_sq < 1e-24:
        return FloatDecodeResult("fallback_kL1", "failed", K, None, "zero_h_Lm1", float("inf"), (time.perf_counter() - t0) * 1e3, {})
    rem_u = rem @ u_vec
    u_rem_u = float(np.dot(u_vec, rem_u))
    h_last = (rem_u - (u_rem_u / (2.0 * norm_sq)) * u_vec) / norm_sq
    H = np.column_stack([first, h_last])
    dt = (time.perf_counter() - t0) * 1e3
    res = _weighted_replay_residual(H, R_obs, K, block_weights)
    return FloatDecodeResult("fallback_kL1", "ok", K, H, "ls_sym_outer", res, dt, {"h_Lm1_norm": math.sqrt(norm_sq)})


def _build_square_tail_residuals_float64(
    R_obs: np.ndarray,
    u: int,
    L: int,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    p = L - u
    K_sq = p + 2
    first = _peel_prefix_columns_float64(R_obs[: K_sq + 1], u, p)
    L4, L5, L6 = R_obs[4, :u, :u], R_obs[5, :u, :u], R_obs[6, :u, :u]
    G0 = L4 - np.eye(u, dtype=np.float64)
    G1 = L5
    h1 = first[:, 0]
    G2 = L6 - (L4 @ L4) - np.outer(h1, h1)

    A = G0 - first @ first.T
    B = G1.copy()
    for j in range(p - 1):
        B -= np.outer(first[:, j], first[:, j + 1]) + np.outer(first[:, j + 1], first[:, j])
    C = G2 - np.outer(first[:, 1], first[:, 1])
    for j in range(1, p - 1):
        v = first[:, j - 1] + first[:, j + 1]
        C -= np.outer(v, v)

    A = 0.5 * (A + A.T)
    B = 0.5 * (B + B.T)
    C = 0.5 * (C + C.T)
    return first, first[:, p - 2], first[:, p - 1], A, B, C


def _reconstruct_tail_from_x1_float64(
    first: np.ndarray,
    b: np.ndarray,
    B: np.ndarray,
    Q: np.ndarray,
    x1: np.ndarray,
    u: int,
) -> np.ndarray:
    K_op = (B - np.outer(x1, b)) @ Q
    tail = [x1]
    if u >= 2:
        tail.append(K_op @ x1 - b)
    for _t in range(2, u):
        tail.append(K_op @ tail[-1] - tail[-2])
    return np.column_stack([first] + tail)


def _singular_tail_ker_peel_float64(
    first: np.ndarray,
    a: np.ndarray,
    b: np.ndarray,
    A: np.ndarray,
    B: np.ndarray,
    C: np.ndarray,
    u: int,
) -> Optional[np.ndarray]:
    evals, evecs = np.linalg.eigh(A)
    if float(np.max(np.abs(evals))) < 1e-12 * max(float(np.linalg.norm(first, "fro") ** 2), 1.0):
        return np.column_stack([first, np.zeros((u, u), dtype=np.float64)])
    n = evecs[:, 0]
    bn = float(np.dot(b, n))
    if abs(bn) < 1e-12:
        return None
    an = float(np.dot(a, n))
    x1 = (B @ n) / bn
    x2 = ((C @ n) - an * (a + x1)) / bn - b
    tail = [x1, x2]
    A_r = 0.5 * ((A - np.outer(x1, x1) - np.outer(x2, x2)) + (A - np.outer(x1, x1) - np.outer(x2, x2)).T)
    B_r = B - (np.outer(b, x1) + np.outer(x1, b)) - (np.outer(x1, x2) + np.outer(x2, x1))
    B_r = 0.5 * (B_r + B_r.T)

    while len(tail) < u:
        if float(np.linalg.norm(A_r, "fro")) < 1e-12 * max(float(np.linalg.norm(A, "fro")), 1.0):
            tail.append(np.zeros(u, dtype=np.float64))
            continue
        prev = tail[-1]
        if len(tail) == u - 1:
            pns = float(np.dot(prev, prev))
            if pns < 1e-20:
                return None
            br_p = B_r @ prev
            p_br_p = float(np.dot(prev, br_p))
            tail.append((br_p - (p_br_p / (2.0 * pns)) * prev) / pns)
            break
        _ev, evec_r = np.linalg.eigh(A_r)
        nr = evec_r[:, 0]
        pn = float(np.dot(prev, nr))
        if abs(pn) < 1e-12:
            return None
        xn = (B_r @ nr) / pn
        tail.append(xn)
        A_r = 0.5 * ((A_r - np.outer(xn, xn)) + (A_r - np.outer(xn, xn)).T)
        B_r = 0.5 * ((B_r - np.outer(prev, xn) - np.outer(xn, prev)) + (B_r - np.outer(prev, xn) - np.outer(xn, prev)).T)
    return np.column_stack([first] + tail)


def decode_six_step_ref_float64(
    R_obs: np.ndarray,
    u: int,
    L: int,
    block_weights: np.ndarray,
) -> FloatDecodeResult:
    """Direct float64 port of the unstabilized beta-division square-tail formula."""
    t0 = time.perf_counter()
    K_sq = L - u + 2
    first, a, b, A, B, C = _build_square_tail_residuals_float64(R_obs, u, L)
    svals = np.linalg.svd(A, compute_uv=False)
    cond_A = float(svals[0] / svals[-1]) if svals[-1] > 0 else float("inf")
    if svals[-1] <= 1e-14 * max(svals[0], 1.0):
        return FloatDecodeResult("k6_ref_float", "failed", K_sq, None, "singular_A", float("inf"), (time.perf_counter() - t0) * 1e3, {"cond_A": cond_A})
    try:
        Q = np.linalg.inv(A)
    except np.linalg.LinAlgError:
        return FloatDecodeResult("k6_ref_float", "failed", K_sq, None, "singular_A", float("inf"), (time.perf_counter() - t0) * 1e3, {"cond_A": cond_A})
    Qb = Q @ b
    lam = 1.0 + float(np.dot(b, Qb))
    c = a - B @ Qb
    J = 0.5 * (lam * (C - np.outer(a, a) - B @ Q @ B) + np.outer(c, c))
    J = J + J.T
    beta = 0.5 * lam * float(np.trace(Q @ B)) + float(np.dot(c, Qb))
    if abs(beta) < 1e-14 or abs(lam) < 1e-14:
        return FloatDecodeResult("k6_ref_float", "failed", K_sq, None, "vanishing_beta", float("inf"), (time.perf_counter() - t0) * 1e3, {"cond_A": cond_A, "beta": beta})
    v = (J @ Qb) / beta
    x1 = (v - c) / lam
    H = _reconstruct_tail_from_x1_float64(first, b, B, Q, x1, u)
    dt = (time.perf_counter() - t0) * 1e3
    return FloatDecodeResult("k6_ref_float", "ok", K_sq, H, "ref_beta", _weighted_replay_residual(H, R_obs, K_sq, block_weights), dt, {"cond_A": cond_A, "beta": beta})


def decode_six_step_dual_pivot_float64(
    R_obs: np.ndarray,
    u: int,
    L: int,
    block_weights: np.ndarray,
    *,
    singular_rcond: float = 1e-9,
) -> FloatDecodeResult:
    """Beta/gamma max-SNR pivot selection + SVD singular-tail kernel peeling."""
    t0 = time.perf_counter()
    K_sq = L - u + 2
    first, a, b, A, B, C = _build_square_tail_residuals_float64(R_obs, u, L)
    svals = np.linalg.svd(A, compute_uv=False)
    smax_A, smin_A = (float(svals[0]), float(svals[-1])) if len(svals) else (0.0, 0.0)
    cond_A = (smax_A / smin_A) if smin_A > 0 else float("inf")

    if smin_A <= singular_rcond * max(smax_A, 1.0):
        H_sing = _singular_tail_ker_peel_float64(first, a, b, A, B, C, u)
        dt = (time.perf_counter() - t0) * 1e3
        if H_sing is not None:
            return FloatDecodeResult("k6_dual_pivot", "ok", K_sq, H_sing, "svd_ker_peel", _weighted_replay_residual(H_sing, R_obs, K_sq, block_weights), dt, {"cond_A": cond_A})
        return FloatDecodeResult("k6_dual_pivot", "failed", K_sq, None, "singular_A_unpeelable", float("inf"), dt, {"cond_A": cond_A})

    Q = np.linalg.inv(A)
    Qb = Q @ b
    lam = 1.0 + float(np.dot(b, Qb))
    c = a - B @ Qb
    J = lam * (C - np.outer(a, a) - B @ Q @ B) + np.outer(c, c)
    J = 0.5 * (J + J.T)

    beta = 0.5 * lam * float(np.trace(Q @ B)) + float(np.dot(c, Qb))
    Qc = Q @ c
    gamma = 0.5 * (float(np.trace(Q @ J)) + float(np.dot(c, Qc)) - lam * lam)

    J_norm = max(float(np.linalg.norm(J, "fro")), 1e-30)
    snr_beta = abs(beta) / max(math.sqrt(J_norm) * float(np.linalg.norm(Qb)), 1e-30)
    snr_gamma = abs(gamma) / max(math.sqrt(J_norm) * float(np.linalg.norm(Qc)), 1e-30)

    if snr_beta >= snr_gamma and abs(beta) > 1e-14:
        v, branch = (J @ Qb) / beta, "beta_pivot"
    elif abs(gamma) > 1e-14:
        v, branch = (J @ Qc) / gamma, "gamma_pivot"
    else:
        evals, evecs = np.linalg.eigh(J)
        v, branch = math.sqrt(max(float(evals[-1]), 0.0)) * evecs[:, -1], "j_eig_fallback"

    x1 = (v - c) / lam
    H = _reconstruct_tail_from_x1_float64(first, b, B, Q, x1, u)
    dt = (time.perf_counter() - t0) * 1e3
    return FloatDecodeResult("k6_dual_pivot", "ok", K_sq, H, branch, _weighted_replay_residual(H, R_obs, K_sq, block_weights), dt, {"cond_A": cond_A, "beta": beta, "gamma": gamma})


def decode_six_step_spectral_j_float64(
    R_obs: np.ndarray,
    u: int,
    L: int,
    block_weights: np.ndarray,
    *,
    enable_svd_branch: bool = True,
    singular_rcond: float = 1e-9,
    method_name: str = "k6_spectral_j",
) -> FloatDecodeResult:
    """Pole-free leading eigenpair of J = v v^T + replay-selected sign (+ optional SVD ker-peel)."""
    t0 = time.perf_counter()
    K_sq = L - u + 2
    first, a, b, A, B, C = _build_square_tail_residuals_float64(R_obs, u, L)
    svals = np.linalg.svd(A, compute_uv=False)
    smax_A, smin_A = (float(svals[0]), float(svals[-1])) if len(svals) else (0.0, 0.0)
    cond_A = (smax_A / smin_A) if smin_A > 0 else float("inf")

    candidates: List[Tuple[float, np.ndarray, str]] = []
    if enable_svd_branch and smin_A <= max(singular_rcond, 5e-2) * max(smax_A, 1.0):
        H_sing = _singular_tail_ker_peel_float64(first, a, b, A, B, C, u)
        if H_sing is not None and np.all(np.isfinite(H_sing)):
            candidates.append((_weighted_replay_residual(H_sing, R_obs, K_sq, block_weights), H_sing, "svd_ker_peel"))

    if smin_A > 1e-14 * max(smax_A, 1.0):
        Q = np.linalg.inv(A)
        Qb = Q @ b
        lam = 1.0 + float(np.dot(b, Qb))
        c = a - B @ Qb
        J = lam * (C - np.outer(a, a) - B @ Q @ B) + np.outer(c, c)
        J = 0.5 * (J + J.T)
        evals, evecs = np.linalg.eigh(J)
        v_abs = math.sqrt(max(float(evals[-1]), 0.0)) * evecs[:, -1]
        for sign, tag in ((1.0, "spectral_j_plus"), (-1.0, "spectral_j_minus")):
            x1 = (sign * v_abs - c) / lam
            Hc = _reconstruct_tail_from_x1_float64(first, b, B, Q, x1, u)
            if np.all(np.isfinite(Hc)):
                candidates.append((_weighted_replay_residual(Hc, R_obs, K_sq, block_weights), Hc, tag))

    dt = (time.perf_counter() - t0) * 1e3
    if not candidates:
        return FloatDecodeResult(method_name, "failed", K_sq, None, "no_candidate", float("inf"), dt, {"cond_A": cond_A})

    best_res, best_H, best_branch = min(candidates, key=lambda t: t[0])
    return FloatDecodeResult(method_name, "ok", K_sq, best_H, best_branch, best_res, dt, {"cond_A": cond_A})


def lm_polish_float64(
    H_init: np.ndarray,
    R_obs: np.ndarray,
    K: int,
    block_weights: np.ndarray,
    *,
    max_iters: int = 8,
    tol: float = 1e-14,
) -> Tuple[np.ndarray, float, int]:
    """Zero-extra-depth damped Levenberg-Marquardt polish strictly against R_obs[3..K]."""
    H = np.asarray(H_init, dtype=np.float64).copy()
    if not np.all(np.isfinite(H)) or float(np.linalg.norm(H, "fro")) > 1e6:
        return H, float("inf"), 0
    u, L = H.shape
    s = u + 1
    rs, cs, mult = _upper_tri_indices(s)
    y_obs = np.concatenate(
        [float(block_weights[k]) * mult * R_obs[k, rs, cs] for k in range(3, K + 1)]
    )
    obs_norm = max(float(np.linalg.norm(y_obs)), 1e-300)

    mu = 1e-6
    _, y_cur, J = observe_and_jacobian_float64(H, K, block_weights=block_weights)
    if not (np.all(np.isfinite(y_cur)) and np.all(np.isfinite(J))):
        return H, float("inf"), 0
    r = y_cur - y_obs
    cost = _safe_half_sq_norm(r)
    if not math.isfinite(cost):
        return H, float("inf"), 0
    iters_done = 0

    for _it in range(max_iters):
        if math.sqrt(2.0 * cost) / obs_norm < tol:
            break
        if float(np.max(np.abs(J))) > 1e140:
            break
        JTJ = J.T @ J
        g = J.T @ r
        if not (np.all(np.isfinite(JTJ)) and np.all(np.isfinite(g))):
            break
        diag = np.maximum(np.diag(JTJ), 1e-12)
        accepted = False
        for _try in range(6):
            A_lm = JTJ + mu * np.diag(diag)
            try:
                step = -np.linalg.solve(A_lm, g)
            except np.linalg.LinAlgError:
                mu *= 10.0
                continue
            H_new = H + step.reshape(u, L)
            if not np.all(np.isfinite(H_new)) or float(np.linalg.norm(H_new, "fro")) > 1e6:
                mu *= 10.0
                continue
            _, y_new, J_new = observe_and_jacobian_float64(H_new, K, block_weights=block_weights)
            if not (np.all(np.isfinite(y_new)) and np.all(np.isfinite(J_new))):
                mu *= 10.0
                continue
            r_new = y_new - y_obs
            cost_new = _safe_half_sq_norm(r_new)
            if cost_new < cost:
                H, y_cur, J, r, cost = H_new, y_new, J_new, r_new, cost_new
                mu = max(mu * 0.25, 1e-15)
                iters_done += 1
                accepted = True
                if float(np.linalg.norm(step)) <= 1e-13 * max(float(np.linalg.norm(H, "fro")), 1.0):
                    return H, math.sqrt(2.0 * cost) / obs_norm, iters_done
                break
            mu *= 10.0
        if not accepted:
            break

    return H, (math.sqrt(2.0 * cost) / obs_norm if math.isfinite(cost) else float("inf")), iters_done


def decode_six_step_spectral_lm_float64(
    R_obs: np.ndarray,
    u: int,
    L: int,
    block_weights: np.ndarray,
    *,
    max_iters: int = 8,
    enable_svd_branch: bool = True,
    method_name: str = "k6_spectral_lm",
) -> FloatDecodeResult:
    """Multi-branch algebraic warm start (spectral-J +/- & SVD ker-peel) + analytical-Jacobian LM polish."""
    t0 = time.perf_counter()
    K_sq = L - u + 2
    first, a, b, A, B, C = _build_square_tail_residuals_float64(R_obs, u, L)
    svals = np.linalg.svd(A, compute_uv=False)
    smax_A, smin_A = (float(svals[0]), float(svals[-1])) if len(svals) else (0.0, 0.0)
    cond_A = (smax_A / smin_A) if smin_A > 0 else float("inf")

    seeds: List[Tuple[float, np.ndarray, str]] = []
    if enable_svd_branch and smin_A <= 5e-2 * max(smax_A, 1.0):
        H_sing = _singular_tail_ker_peel_float64(first, a, b, A, B, C, u)
        if H_sing is not None and np.all(np.isfinite(H_sing)):
            seeds.append((_weighted_replay_residual(H_sing, R_obs, K_sq, block_weights), H_sing, "svd_ker_peel"))
    if smin_A > 1e-14 * max(smax_A, 1.0):
        Q = np.linalg.inv(A)
        Qb = Q @ b
        lam = 1.0 + float(np.dot(b, Qb))
        c = a - B @ Qb
        J = lam * (C - np.outer(a, a) - B @ Q @ B) + np.outer(c, c)
        J = 0.5 * (J + J.T)
        evals, evecs = np.linalg.eigh(J)
        v_abs = math.sqrt(max(float(evals[-1]), 0.0)) * evecs[:, -1]
        for sign, tag in ((1.0, "spectral_j_plus"), (-1.0, "spectral_j_minus")):
            x1 = (sign * v_abs - c) / lam
            Hc = _reconstruct_tail_from_x1_float64(first, b, B, Q, x1, u)
            if np.all(np.isfinite(Hc)):
                seeds.append((_weighted_replay_residual(Hc, R_obs, K_sq, block_weights), Hc, tag))

    if not seeds:
        return FloatDecodeResult(method_name, "failed", K_sq, None, "no_seed", float("inf"), (time.perf_counter() - t0) * 1e3, {"cond_A": cond_A})

    seeds.sort(key=lambda t: t[0])
    to_polish = seeds[:2] if cond_A > 50.0 else seeds[:1]
    best_out: Optional[Tuple[float, np.ndarray, str, int]] = None
    for _sres, H_seed, tag in to_polish:
        H_pol, rel_res, n_it = lm_polish_float64(H_seed, R_obs, K_sq, block_weights, max_iters=max_iters)
        if best_out is None or rel_res < best_out[0]:
            best_out = (rel_res, H_pol, f"{tag}+lm", n_it)

    dt = (time.perf_counter() - t0) * 1e3
    assert best_out is not None
    return FloatDecodeResult(method_name, "ok", K_sq, best_out[1], best_out[2], best_out[0], dt, {"cond_A": cond_A, "lm_iters": best_out[3]})


def decode_col_by_col_lm_float64(
    R_obs: np.ndarray,
    u: int,
    L: int,
    block_weights: np.ndarray,
    *,
    max_iters: int = 8,
) -> FloatDecodeResult:
    """K = L + 2 peeling warm start + analytical-Jacobian LM polish on R_obs[3..L+2]."""
    t0 = time.perf_counter()
    seed = decode_col_by_col_float64(R_obs, u, L, block_weights)
    if seed.H is None or not np.all(np.isfinite(seed.H)) or float(np.linalg.norm(seed.H, "fro")) > 1e6:
        dt = (time.perf_counter() - t0) * 1e3
        return FloatDecodeResult("col_by_col_kL2_lm", "failed", seed.depth_used, seed.H, "seed_overflow_skipped_lm", float("inf"), dt, {"lm_iters": 0})
    H_pol, rel_res, n_it = lm_polish_float64(seed.H, R_obs, seed.depth_used, block_weights, max_iters=max_iters)
    dt = (time.perf_counter() - t0) * 1e3
    return FloatDecodeResult("col_by_col_kL2_lm", "ok", seed.depth_used, H_pol, "poly_peel+lm", rel_res, dt, {"lm_iters": n_it})


def decode_cold_multistart_k6_lm_float64(
    R_obs: np.ndarray,
    u: int,
    L: int,
    block_weights: np.ndarray,
    rng: np.random.Generator,
    *,
    n_restarts: int = 5,
    max_iters: int = 20,
    method_name: str = "cold_multistart_k6_lm",
) -> FloatDecodeResult:
    """Fair nonlinear-LS baseline: matched-observation K_sq analytical-Jacobian LM from random starts.

    Scale is estimated strictly from observable tr(L_4 - I_u) (zero truth leakage).
    """
    t0 = time.perf_counter()
    K_sq = L - u + 2
    est_norm_sq = max(float(np.trace(R_obs[4, :u, :u] - np.eye(u))), 1.0)
    entry_std = math.sqrt(est_norm_sq / (u * L))
    best: Optional[Tuple[float, np.ndarray]] = None
    for _ in range(n_restarts):
        H0 = rng.standard_normal((u, L)) * entry_std
        Hp, res, _ = lm_polish_float64(H0, R_obs, K_sq, block_weights, max_iters=max_iters)
        if best is None or res < best[0]:
            best = (res, Hp)
    dt = (time.perf_counter() - t0) * 1e3
    assert best is not None
    return FloatDecodeResult(method_name, "ok", K_sq, best[1], f"rand{n_restarts}+lm", best[0], dt, {})


def decode_oracle_near_truth_k6_lm_diagnostic(
    H_true: np.ndarray,
    R_obs: np.ndarray,
    block_weights: np.ndarray,
    rng: np.random.Generator,
    *,
    max_iters: int = 12,
) -> FloatDecodeResult:
    """DIAGNOSTIC ONLY (uses ground truth H_true + 5% perturbation): measures local MLE / CRLB floor."""
    t0 = time.perf_counter()
    u, L = H_true.shape
    K_sq = L - u + 2
    pert = rng.standard_normal((u, L))
    pert = pert / max(float(np.linalg.norm(pert, "fro")), 1e-30) * (0.05 * float(np.linalg.norm(H_true, "fro")))
    Hp, res, nit = lm_polish_float64(H_true + pert, R_obs, K_sq, block_weights, max_iters=max_iters)
    dt = (time.perf_counter() - t0) * 1e3
    return FloatDecodeResult("oracle_near_truth_k6_lm_DIAGNOSTIC", "ok", K_sq, Hp, "oracle_diag+lm", res, dt, {"lm_iters": nit})


def hankel_svd_realization_diagnostic(H: np.ndarray, K: int) -> Dict[str, Any]:
    """Block-Hankel / Ho-Kalman SVD diagnostic from R_0..R_K.

    Constructs the symmetric block Hankel matrix H_blk[i, j] = R_{i+j} for 0 <= i, j <= r,
    where 2r <= K. Shows why Ho-Kalman SVD at K=6 (r=3 -> block size 4(u+1) >= d = 3u+5)
    captures a minimal realization ONLY up to unknown orthogonal coordinate change Q_hid in O(d-u-1),
    rather than directly yielding the structured sparsity pattern H.
    """
    u, L = H.shape
    s = u + 1
    d = 2 * u + 1 + L
    R = observe_float64(H, K)
    r = K // 2
    nb = r + 1
    H0 = np.zeros((nb * s, nb * s), dtype=np.float64)
    for i in range(nb):
        for j in range(nb):
            H0[i * s : (i + 1) * s, j * s : (j + 1) * s] = R[i + j]
    svals = np.linalg.svd(H0, compute_uv=False)
    num_rank = int(np.sum(svals > 1e-10 * svals[0]))
    cond_min = float(svals[0] / svals[min(d, len(svals)) - 1]) if (len(svals) >= d and svals[d - 1] > 1e-14) else float("inf")
    return {
        "u": u,
        "L": L,
        "ambient_d": d,
        "K": K,
        "hankel_dim": nb * s,
        "hankel_numerical_rank": num_rank,
        "hankel_cond_at_d": cond_min,
        "recovers_structured_H_directly": False,
        "note": "Ho-Kalman SVD recovers an unstructured minimal realization up to unknown O(d - u - 1) hidden-state rotation; coordinate reduction to canonical star+path form is not supplied by generic SVD realization.",
    }


# =============================================================================
# 3. Benchmark Instance Generators (Deterministic)
# =============================================================================


MIXED_EXAMPLE = np.array(
    [
        [1, -1, 2, 1, -2, 1, 2],
        [-2, 1, 1, -1, 2, -2, 1],
        [1, 2, -1, 2, 1, 1, -2],
    ],
    dtype=np.float64,
)


def _compute_exact_beta(H: np.ndarray) -> Tuple[float, float]:
    u, L = H.shape
    R = observe_float64(H, L - u + 2)
    _, a, b, A, B, _ = _build_square_tail_residuals_float64(R, u, L)
    svals = np.linalg.svd(A, compute_uv=False)
    cond_A = float(svals[0] / svals[-1]) if svals[-1] > 1e-15 else float("inf")
    if not math.isfinite(cond_A):
        return cond_A, 0.0
    Q = np.linalg.inv(A)
    Qb = Q @ b
    lam = 1.0 + float(np.dot(b, Qb))
    c = a - B @ Qb
    beta = 0.5 * lam * float(np.trace(Q @ B)) + float(np.dot(c, Qb))
    return cond_A, beta


def gen_well_conditioned_family(u: int, L: int, count: int, rng: np.random.Generator) -> List[np.ndarray]:
    out: List[np.ndarray] = []
    p = L - u
    while len(out) < count:
        H = rng.uniform(-2.0, 2.0, size=(u, L))
        U_m, _ = np.linalg.qr(rng.standard_normal((u, u)))
        V_m, _ = np.linalg.qr(rng.standard_normal((u, u)))
        s_tail = np.linspace(2.2, 0.8, u)
        H[:, p : p + u] = U_m @ np.diag(s_tail) @ V_m.T
        cond_A, beta = _compute_exact_beta(H)
        if cond_A <= 16.0 and abs(beta) >= 0.2:
            out.append(H)
    return out


def gen_near_vanishing_beta_family(count: int, rng: np.random.Generator) -> List[np.ndarray]:
    out: List[np.ndarray] = []
    eps_cycle = [0.0, 1e-6, 1e-4, 1e-3, 1e-2]
    while len(out) < count:
        H = rng.uniform(-2.0, 2.0, size=(3, 7))
        X = H[:, 4:7]
        if np.linalg.cond(X @ X.T) > 25.0:
            continue
        eps = eps_cycle[len(out) % len(eps_cycle)]
        H[:, 3] = eps * H[:, 3]
        out.append(H)
    return out


def gen_ill_conditioned_tail_family(count: int, rng: np.random.Generator) -> List[np.ndarray]:
    out: List[np.ndarray] = []
    smin_cycle = [1e-1, 3e-2, 1e-2, 3e-3, 1e-3]
    for idx in range(count):
        H = rng.uniform(-2.0, 2.0, size=(3, 7))
        U_m, _ = np.linalg.qr(rng.standard_normal((3, 3)))
        V_m, _ = np.linalg.qr(rng.standard_normal((3, 3)))
        smin = smin_cycle[idx % len(smin_cycle)]
        H[:, 4:7] = U_m @ np.diag(np.array([2.5, 1.2, smin])) @ V_m.T
        out.append(H)
    return out


def gen_rank2_singular_tail_family(count: int, rng: np.random.Generator) -> List[np.ndarray]:
    out: List[np.ndarray] = []
    while len(out) < count:
        H = rng.uniform(-2.0, 2.0, size=(3, 7))
        x = rng.uniform(-2.0, 2.0, size=3)
        y = rng.uniform(-2.0, 2.0, size=3)
        z = rng.uniform(-1.5, 1.5) * x + rng.uniform(-1.5, 1.5) * y
        H[:, 4], H[:, 5], H[:, 6] = x, y, z
        n = np.cross(x, y)
        nn = float(np.linalg.norm(n))
        if nn < 0.5:
            continue
        n = n / nn
        if abs(float(np.dot(H[:, 3], n))) < 0.4:
            continue
        out.append(H)
    return out


# =============================================================================
# 4. Statistical Summary (Matched RMS, Median, IQR, Bootstrap CI, Conditional/Unconditional)
# =============================================================================


def _rel_err(H_hat: Optional[np.ndarray], H_true: np.ndarray) -> float:
    if H_hat is None or not np.all(np.isfinite(H_hat)):
        return float("inf")
    return float(np.linalg.norm(H_hat - H_true, "fro") / max(np.linalg.norm(H_true, "fro"), 1e-30))


def _bootstrap_median_ci(vals: Sequence[float], seed: int = 999001, n_boot: int = 500) -> Tuple[Optional[float], Optional[float]]:
    arr = np.array([v for v in vals if math.isfinite(v)], dtype=np.float64)
    if len(arr) < 2:
        return (float(arr[0]), float(arr[0])) if len(arr) == 1 else (None, None)
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, len(arr), size=(n_boot, len(arr)))
    meds = np.median(arr[idx], axis=1)
    return float(np.percentile(meds, 2.5)), float(np.percentile(meds, 97.5))


def summarize_errors_v2(
    errs: List[float],
    wall_ms: List[float],
    *,
    tol_pass: float = 1e-3,
    n_matrices: int = 1,
    trials_per_matrix: int = 1,
) -> Dict[str, Any]:
    """Compute strictly matched statistical summaries (conditional & unconditional, RMS, median, IQR, 95% CI)."""
    n = len(errs)
    finite = [e for e in errs if math.isfinite(e)]
    # Unconditional median treats non-finite failures as +inf
    sorted_all = sorted(errs)
    uncond_med = sorted_all[n // 2] if n > 0 else float("inf")
    if not finite:
        return {
            "n": n,
            "finite_rate": 0.0,
            "pass_1e3_rate": 0.0,
            "rms_rel_err": None,
            "median_rel_err": None,
            "unconditional_median_rel_err": None,
            "iqr_rel_err": [None, None],
            "median_ci95": [None, None],
            "p90_rel_err": None,
            "max_rel_err": None,
            "median_wall_ms": float(np.median(wall_ms)) if wall_ms else 0.0,
        }

    arr = np.array(finite, dtype=np.float64)
    passed = [e for e in finite if e <= tol_pass]
    ci_lo, ci_hi = _bootstrap_median_ci(finite)
    rms_all = float(math.sqrt(float(np.mean(arr ** 2)))) if len(finite) == n else None
    rms_cond = float(math.sqrt(float(np.mean(arr ** 2))))
    rms_pass = float(math.sqrt(float(np.mean(np.array(passed, dtype=np.float64) ** 2)))) if passed else None

    # Matrix-level aggregated median & CI when n_matrices > 1
    mat_level = None
    if n_matrices > 1 and trials_per_matrix >= 1 and len(errs) == n_matrices * trials_per_matrix:
        mat_meds = []
        for m_idx in range(n_matrices):
            chunk = errs[m_idx * trials_per_matrix : (m_idx + 1) * trials_per_matrix]
            fchunk = [x for x in chunk if math.isfinite(x)]
            if fchunk:
                mat_meds.append(float(np.median(fchunk)))
        if mat_meds:
            m_lo, m_hi = _bootstrap_median_ci(mat_meds, seed=999002)
            mat_level = {
                "n_matrices_finite": len(mat_meds),
                "median_of_matrix_medians": float(np.median(mat_meds)),
                "matrix_level_ci95": [m_lo, m_hi],
            }

    out = {
        "n": n,
        "finite_rate": len(finite) / n,
        "pass_1e3_rate": len(passed) / n,
        "rms_rel_err": rms_all,
        "conditional_rms_rel_err": rms_cond,
        "conditional_pass_rms_rel_err": rms_pass,
        "median_rel_err": float(np.median(arr)),
        "unconditional_median_rel_err": float(uncond_med) if math.isfinite(uncond_med) else None,
        "iqr_rel_err": [float(np.percentile(arr, 25)), float(np.percentile(arr, 75))],
        "median_ci95": [ci_lo, ci_hi],
        "p90_rel_err": float(np.percentile(arr, 90)),
        "max_rel_err": float(np.max(arr)),
        "median_wall_ms": float(np.median(wall_ms)) if wall_ms else 0.0,
    }
    if mat_level is not None:
        out["matrix_level"] = mat_level
    return out


def evaluate_ensemble(
    matrices: Sequence[np.ndarray],
    sigma: float,
    *,
    noise_model: str,
    trials_per_matrix: int = 1,
    seed: int = 20261219,
    phys_alpha: float = 1.25,
    include_k8: bool = True,
    include_k9_lm: bool = True,
    include_cold_multistart: bool = False,
    include_ablation_no_svd: bool = False,
    include_oracle_diagnostic: bool = False,
    legacy_sphere_norm: bool = False,
    estimator_rho_mode: str = "true_alpha",  # "true_alpha" | "observable_R4" | "fixed_ratio"
    estimator_rho_ratio: Optional[float] = None,
) -> Dict[str, Any]:
    """Evaluate float64 decoders on identical noisy realizations with exact matched classical CRLB."""
    rng = np.random.default_rng(seed)
    u, L = matrices[0].shape
    K_sq = L - u + 2
    K_max = L + 2

    method_names = [
        "col_by_col_kL2",
        "k6_ref_float",
        "k6_dual_pivot",
        "k6_spectral_j",
        "k6_spectral_lm",
    ]
    if include_k8:
        method_names.insert(1, "fallback_kL1")
    if include_k9_lm:
        method_names.append("col_by_col_kL2_lm")
    if include_cold_multistart:
        method_names.append("cold_multistart_k6_lm")
    if include_ablation_no_svd:
        method_names.extend(["k6_spectral_j_no_svd", "k6_spectral_lm_no_svd"])
    if include_oracle_diagnostic:
        method_names.append("oracle_near_truth_k6_lm_DIAGNOSTIC")

    errs: Dict[str, List[float]] = {m: [] for m in method_names}
    times: Dict[str, List[float]] = {m: [] for m in method_names}
    cr_rms_k6: List[float] = []
    cr_rms_kw: List[float] = []
    cr_med_k6: List[float] = []
    cr_med_kw: List[float] = []
    cond_k6: List[float] = []
    cond_kw: List[float] = []

    for H in matrices:
        R_clean = observe_float64(H, K_max)
        op_norm = float(np.linalg.norm(build_M_float64(H), 2))
        rho_true = phys_alpha * op_norm if noise_model == "physical_normalized_additive" else None

        c6 = observation_jacobian_conditioning(H, K_sq, noise_model=noise_model, phys_alpha=phys_alpha)
        cw = observation_jacobian_conditioning(H, K_max, noise_model=noise_model, phys_alpha=phys_alpha)
        cr_rms_k6.append(c6["classical_crlb_rms_rel_per_sigma"] * sigma)
        cr_rms_kw.append(cw["classical_crlb_rms_rel_per_sigma"] * sigma)
        cr_med_k6.append(c6["classical_crlb_median_rel_per_sigma"] * sigma)
        cr_med_kw.append(cw["classical_crlb_median_rel_per_sigma"] * sigma)
        cond_k6.append(c6["cond"])
        cond_kw.append(cw["cond"])

        for _ in range(trials_per_matrix):
            weight_rho = None
            if noise_model == "physical_normalized_additive":
                if estimator_rho_mode == "fixed_ratio" and estimator_rho_ratio is not None:
                    weight_rho = estimator_rho_ratio * op_norm
            R_noisy, w = add_symmetric_noise(
                R_clean, sigma, rng, noise_model=noise_model, rho=rho_true, weight_rho=weight_rho,
                legacy_sphere_norm=legacy_sphere_norm,
            )
            if noise_model == "physical_normalized_additive" and estimator_rho_mode == "observable_R4":
                rho_est = estimate_rho_observable_from_R4(R_noisy, u, slack=1.05)
                w = np.array([rho_est ** (-k) for k in range(K_max + 1)], dtype=np.float64)

            results = [
                decode_col_by_col_float64(R_noisy, u, L, w),
                decode_six_step_ref_float64(R_noisy, u, L, w),
                decode_six_step_dual_pivot_float64(R_noisy, u, L, w),
                decode_six_step_spectral_j_float64(R_noisy, u, L, w),
                decode_six_step_spectral_lm_float64(R_noisy, u, L, w),
            ]
            if include_k8:
                results.append(decode_eight_step_float64(R_noisy, u, L, w))
            if include_k9_lm:
                results.append(decode_col_by_col_lm_float64(R_noisy, u, L, w))
            if include_cold_multistart:
                results.append(decode_cold_multistart_k6_lm_float64(R_noisy, u, L, w, rng))
            if include_ablation_no_svd:
                results.append(decode_six_step_spectral_j_float64(R_noisy, u, L, w, enable_svd_branch=False, method_name="k6_spectral_j_no_svd"))
                results.append(decode_six_step_spectral_lm_float64(R_noisy, u, L, w, enable_svd_branch=False, method_name="k6_spectral_lm_no_svd"))
            if include_oracle_diagnostic:
                results.append(decode_oracle_near_truth_k6_lm_diagnostic(H, R_noisy, w, rng))

            for r in results:
                errs[r.method].append(_rel_err(r.H, H))
                times[r.method].append(r.wall_ms)

    def _agg_rms(vals: List[float]) -> Optional[float]:
        fin = [x for x in vals if math.isfinite(x)]
        return float(math.sqrt(float(np.mean(np.array(fin) ** 2)))) if fin else None

    def _agg_med(vals: List[float]) -> Optional[float]:
        fin = [x for x in vals if math.isfinite(x)]
        return float(np.median(fin)) if fin else None

    return {
        "u": u,
        "L": L,
        "K_sq": K_sq,
        "K_worst": K_max,
        "sigma": sigma,
        "noise_model": noise_model,
        "noise_distribution": "legacy_frobenius_sphere" if legacy_sphere_norm else "iid_symmetric_gaussian",
        "estimator_rho_mode": estimator_rho_mode,
        "num_matrices": len(matrices),
        "trials_per_matrix": trials_per_matrix,
        "classical_crlb_rms_rel_err": {"K_sq": _agg_rms(cr_rms_k6), "K_worst": _agg_rms(cr_rms_kw)},
        "classical_crlb_median_rel_err": {"K_sq": _agg_med(cr_med_k6), "K_worst": _agg_med(cr_med_kw)},
        "jacobian_cond_median": {"K_sq": _agg_med(cond_k6), "K_worst": _agg_med(cond_kw)},
        "methods": {
            m: summarize_errors_v2(errs[m], times[m], n_matrices=len(matrices), trials_per_matrix=trials_per_matrix)
            for m in method_names
        },
    }


def run_full_stability_study(seed: int = 20261219, *, include_extended_scaling: bool = True) -> Dict[str, Any]:
    """Run deterministic v2 stability, ablation, rho-robustness & scaling benchmark suite.

    Every experiment block and every matrix generator uses an independent SHA-256-derived
    RNG stream (`stable_tag_seed`) so execution of any experiment cannot affect downstream draws.
    """
    t_start = time.perf_counter()

    # Sweep 1: Mixed 3x7 across 6 noise decades x 2 noise models (30 trials each, true i.i.d. Gaussian)
    sigmas = [1e-14, 1e-12, 1e-10, 1e-8, 1e-6, 1e-4]
    mixed_sweep: Dict[str, List[Dict[str, Any]]] = {"relative_per_moment": [], "physical_normalized_additive": []}
    for nm in ("relative_per_moment", "physical_normalized_additive"):
        for idx_s, sig in enumerate(sigmas):
            mixed_sweep[nm].append(
                evaluate_ensemble(
                    [MIXED_EXAMPLE],
                    sig,
                    noise_model=nm,
                    trials_per_matrix=30,
                    seed=stable_tag_seed(seed, f"mixed|{nm}|{idx_s}"),
                    include_cold_multistart=(sig == 1e-8),
                    include_oracle_diagnostic=(sig == 1e-8),
                )
            )

    # Sweep 2: 14D Family-stratified stress tests + ablations (independent SHA-256 RNG stream per family!)
    families = {
        "well_conditioned_dense": gen_well_conditioned_family(3, 7, 40, np.random.default_rng(stable_tag_seed(seed, "gen|fam|well_conditioned_dense"))),
        "near_vanishing_beta": gen_near_vanishing_beta_family(30, np.random.default_rng(stable_tag_seed(seed, "gen|fam|near_vanishing_beta"))),
        "ill_conditioned_tail": gen_ill_conditioned_tail_family(30, np.random.default_rng(stable_tag_seed(seed, "gen|fam|ill_conditioned_tail"))),
        "rank2_singular_tail": gen_rank2_singular_tail_family(20, np.random.default_rng(stable_tag_seed(seed, "gen|fam|rank2_singular_tail"))),
    }
    family_sweeps: Dict[str, Dict[str, Any]] = {}
    for fname, mats in families.items():
        family_sweeps[fname] = {}
        for nm in ("relative_per_moment", "physical_normalized_additive"):
            for sig in (1e-8, 1e-6):
                key = f"{nm}__sigma_{sig:.0e}"
                family_sweeps[fname][key] = evaluate_ensemble(
                    mats,
                    sig,
                    noise_model=nm,
                    trials_per_matrix=3,
                    seed=seed + stable_seed_offset(fname, nm, sig),
                    include_cold_multistart=(sig == 1e-8 and nm == "physical_normalized_additive"),
                    include_ablation_no_svd=(fname in ("rank2_singular_tail", "ill_conditioned_tail") and sig == 1e-8),
                    include_oracle_diagnostic=(sig == 1e-8 and nm == "physical_normalized_additive"),
                )

    # Sweep 3: Multi-dimension balanced scaling L = u + 4 (2,6)..(16,20) + unbalanced (3,9), (4,10)
    dim_list = [(2, 6), (3, 7), (4, 8), (5, 9), (6, 10)]
    if include_extended_scaling:
        dim_list += [(8, 12), (10, 14), (12, 16), (16, 20), (3, 9), (4, 10)]

    dim_scaling: Dict[str, Dict[str, Any]] = {}
    for u, L in dim_list:
        n_mats = 20 if u <= 6 else (10 if u <= 12 else 5)
        n_trials = 3 if u <= 8 else 2
        mats = gen_well_conditioned_family(u, L, n_mats, np.random.default_rng(stable_tag_seed(seed, f"gen|dim|{u}|{L}")))
        dkey = f"u{u}_L{L}"
        dim_scaling[dkey] = {}
        for nm in ("relative_per_moment", "physical_normalized_additive"):
            dim_scaling[dkey][nm] = evaluate_ensemble(
                mats,
                1e-8,
                noise_model=nm,
                trials_per_matrix=n_trials,
                seed=stable_tag_seed(seed, f"dim|{u}|{L}|{nm}"),
                include_k8=False,
                include_k9_lm=(u <= 10),
                include_cold_multistart=(u in (3, 6) and nm == "physical_normalized_additive"),
            )

    # Sweep 4: Independent rho robustness (zero ground-truth access to ||M(H)||_2 for estimator weights!)
    rho_mats_60 = gen_well_conditioned_family(6, 10, 15, np.random.default_rng(stable_tag_seed(seed, "gen|rho|60links")))
    rho_robustness: Dict[str, Any] = {}
    for label, mode, ratio in (
        ("true_1.25x_ref", "true_alpha", None),
        ("observable_R4_no_truth", "observable_R4", None),
        ("est_rho_0.90x", "fixed_ratio", 0.90),
        ("est_rho_1.00x", "fixed_ratio", 1.00),
        ("est_rho_1.50x", "fixed_ratio", 1.50),
        ("est_rho_2.00x", "fixed_ratio", 2.00),
    ):
        rho_robustness[label] = evaluate_ensemble(
            rho_mats_60,
            1e-8,
            noise_model="physical_normalized_additive",
            trials_per_matrix=3,
            seed=stable_tag_seed(seed, f"rho|{label}"),
            include_k8=False,
            include_k9_lm=True,
            estimator_rho_mode=mode,
            estimator_rho_ratio=ratio,
        )

    # Sweep 5: Fresh independent seed check (seed=20261222) on (3,7) and (6,10)
    fresh_seed_check = {
        "seed": 20261222,
        "u3_L7": evaluate_ensemble(
            gen_well_conditioned_family(3, 7, 25, np.random.default_rng(stable_tag_seed(20261222, "gen|fresh|3|7"))),
            1e-8,
            noise_model="physical_normalized_additive",
            trials_per_matrix=3,
            seed=stable_tag_seed(20261222, "fresh|3|7"),
            include_k8=False,
        ),
        "u6_L10": evaluate_ensemble(
            gen_well_conditioned_family(6, 10, 20, np.random.default_rng(stable_tag_seed(20261222, "gen|fresh|6|10"))),
            1e-8,
            noise_model="physical_normalized_additive",
            trials_per_matrix=3,
            seed=stable_tag_seed(20261222, "fresh|6|10"),
            include_k8=False,
        ),
    }

    # Sweep 6: Ho-Kalman Block-Hankel SVD diagnostic across (2,6)..(6,10)
    hankel_diag = {
        f"u{u}_L{u+4}": hankel_svd_realization_diagnostic(
            MIXED_EXAMPLE if u == 3 else gen_well_conditioned_family(u, u + 4, 1, np.random.default_rng(stable_tag_seed(seed, f"hk|{u}")))[0],
            6,
        )
        for u in (2, 3, 4, 5, 6)
    }

    # Sweep 7: Traceable noise-model audit (v1 Frobenius-sphere vs v2 true i.i.d. Gaussian on MIXED_EXAMPLE)
    noise_model_comparison = {
        "v1_legacy_sphere_norm": evaluate_ensemble(
            [MIXED_EXAMPLE], 1e-8, noise_model="physical_normalized_additive",
            trials_per_matrix=50, seed=stable_tag_seed(seed, "cmp|sphere"), legacy_sphere_norm=True,
        ),
        "v2_iid_sym_gaussian": evaluate_ensemble(
            [MIXED_EXAMPLE], 1e-8, noise_model="physical_normalized_additive",
            trials_per_matrix=50, seed=stable_tag_seed(seed, "cmp|gauss"), legacy_sphere_norm=False,
        ),
    }

    return {
        "schema": "shared_axis_numerical_stability_v2_1",
        "seed": seed,
        "rng_policy": "independent_per_experiment_sha256_streams",
        "median_reference_method": "monte_carlo_linearized_gaussian_2000_draws",
        "generator_selection_bounds": {
            "well_conditioned_family": {
                "prefix_entries": "Uniform[-2, 2]",
                "tail_singular_values": "linspace(2.2, 0.8, u)",
                "cond_A_max": 16.0,
                "abs_beta_min": 0.2,
            },
            "near_vanishing_beta_3x7": {"cond_A_max": 25.0, "h4_scale_cycle": [0.0, 1e-6, 1e-4, 1e-3, 1e-2]},
            "ill_conditioned_tail_3x7": {"tail_singular_values": "[2.5, 1.2, smin]", "smin_cycle": [1e-1, 3e-2, 1e-2, 3e-3, 1e-3]},
            "rank2_singular_tail_3x7": {"cross_norm_min": 0.5, "abs_b_dot_n_min": 0.4},
        },
        "elapsed_sec": round(time.perf_counter() - t_start, 3),
        "mixed_sweep": mixed_sweep,
        "family_sweeps": family_sweeps,
        "dim_scaling": dim_scaling,
        "rho_robustness_60links": rho_robustness,
        "fresh_seed_check": fresh_seed_check,
        "hankel_svd_diagnostic": hankel_diag,
        "noise_model_comparison": noise_model_comparison,
    }


def _fe(v: Optional[float]) -> str:
    return "FAIL" if (v is None or not math.isfinite(v)) else f"{v:.2e}"


def print_summary_tables(report: Dict[str, Any]) -> None:
    print(f"=== Shared-Axis v2 Deterministic Stability & Conditioning Study (elapsed {report['elapsed_sec']}s) ===\n")
    print("--- Balanced Scaling L = u + 4 (Physical Attenuation, true i.i.d. Gaussian, sigma = 1e-8) ---")
    hdr = f"  {'(u,L) [Kw]':<14} | {'CR_rms':>8} {'K6LM_rms':>8} | {'Kw_peel':>8} {'K6_spJ':>8} {'K6_LM':>8} {'Kw_LM':>8} | {'ms peel':>7} {'ms K6LM':>7} {'ms KwLM':>7}"
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))
    for dkey, ddata in report["dim_scaling"].items():
        row = ddata["physical_normalized_additive"]
        m = row["methods"]
        cr = row["classical_crlb_rms_rel_err"]["K_sq"]
        lbl = f"({row['u']},{row['L']}) [K={row['K_worst']}]"
        kw_lm_err = _fe(m["col_by_col_kL2_lm"]["median_rel_err"]) if "col_by_col_kL2_lm" in m else "   --   "
        kw_lm_ms = f"{m['col_by_col_kL2_lm']['median_wall_ms']:7.2f}" if "col_by_col_kL2_lm" in m else "   --  "
        print(
            f"  {lbl:<14} | {_fe(cr):>8} {_fe(m['k6_spectral_lm']['rms_rel_err']):>8} | "
            f"{_fe(m['col_by_col_kL2']['median_rel_err']):>8} "
            f"{_fe(m['k6_spectral_j']['median_rel_err']):>8} "
            f"{_fe(m['k6_spectral_lm']['median_rel_err']):>8} "
            f"{kw_lm_err:>8} | "
            f"{m['col_by_col_kL2']['median_wall_ms']:7.2f} "
            f"{m['k6_spectral_lm']['median_wall_ms']:7.2f} "
            f"{kw_lm_ms}"
        )


def main() -> None:
    report = run_full_stability_study(seed=20261219, include_extended_scaling=True)
    print_summary_tables(report)
    out_path = Path(__file__).resolve().parents[2] / "data" / "numerical_stability_results_v2.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved v2 results to {out_path}")


if __name__ == "__main__":
    main()
