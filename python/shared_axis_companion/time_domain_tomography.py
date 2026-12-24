"""Simulated continuous-time boundary Green's function & Chebyshev/QSP tomography (v2).

Remediates all v1.0.0 statistical, sampling, and spectral-norm findings:
  1. True i.i.d. complex symmetric Gaussian readout noise (zero Frobenius-sphere normalization):
       Re(E_m), Im(E_m) independent symmetric Gaussian with isometric entry std
       sigma_e = sigma_noise / sqrt(2 * m_tri), so E[||E_m||_F^2] = sigma_noise^2.
  2. Exact classical linearized Cramér-Rao lower bound (CRLB) under additive complex
     symmetric Gaussian readout noise (NOT Quantum Fisher Information or multinomial photon-counting models):
       - Theoretical RMS CRLB vs. empirical RMS relative Frobenius error
       - Theoretical Gaussian-linearized median reference vs. empirical median (IQR + 95% CI)
       - Explicit matrix-level AND trial-level bootstrap 95% CIs.
  3. Expanded sample sizes: 25 independent matrices x 3 noise realizations = 75 trials at
     60 links (6,10) (up from 5 x 2 = 10 in v1.0.0), 20 x 3 = 60 across (2,6)..(5,9),
     and consistent 3-restart (8,12) (96 links, no runtime-dependent pilot gating).
  4. Independent spectral-bound rho robustness without ground-truth H:
       - Fixed user-specified rho / ||M(H)||_2 sweep across {0.90, 0.95, 1.00, 1.05, 1.10, 1.25, 1.50, 2.00}
       - Observable-only Block-Hankel ESPRIT spectral estimator `estimate_rho_from_G(G_obs, times, gamma)` (zero truth access).
  5. Fair baselines: Kw_JA_peel, K6_JA_ref, K6_JA_mLM, K6_JA_dkLM, Kw_JA_dkLM, Rand3_dkLM,
     matched-budget Rand10_dkLM, and diagnostic-only Oracle_dkLM.
  6. All physical tomography experiments are explicitly simulation-based.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
import math
from pathlib import Path
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.special import jv

from .numerical_stability import (
    MIXED_EXAMPLE,
    _linearized_gaussian_median_rel,
    _sample_iid_sym_gaussian,
    build_M_float64,
    decode_col_by_col_float64,
    decode_col_by_col_lm_float64,
    decode_six_step_ref_float64,
    decode_six_step_spectral_j_float64,
    decode_six_step_spectral_lm_float64,
    gen_near_vanishing_beta_family,
    gen_rank2_singular_tail_family,
    gen_well_conditioned_family,
    stable_tag_seed,
    summarize_errors_v2,
)


# =============================================================================
# 1. Chebyshev/Monomial Conversions, Forward Simulators & Classical Gaussian CRLB
# =============================================================================


def cheb_to_monomial_matrix(K: int) -> np.ndarray:
    T = np.zeros((K + 1, K + 1), dtype=np.float64)
    T[0, 0] = 1.0
    if K >= 1:
        T[1, 1] = 1.0
    for j in range(2, K + 1):
        T[j, 1:] += 2.0 * T[j - 1, :-1]
        T[j, :] -= T[j - 2, :]
    return np.linalg.inv(T)


def simulate_chebyshev_qsp(H: np.ndarray, K: int, rho: float) -> np.ndarray:
    H = np.asarray(H, dtype=np.float64)
    u, _L = H.shape
    s = u + 1
    M_hat = build_M_float64(H) / float(rho)
    d = M_hat.shape[0]
    V_prev = np.zeros((d, s), dtype=np.float64)
    V_prev[:s, :] = np.eye(s, dtype=np.float64)
    V_cur = M_hat @ V_prev

    C = np.zeros((K + 1, s, s), dtype=np.float64)
    C[0] = np.eye(s, dtype=np.float64)
    if K >= 1:
        C[1] = 0.5 * (V_cur[:s, :] + V_cur[:s, :].T)
    for k in range(2, K + 1):
        V_nxt = 2.0 * (M_hat @ V_cur) - V_prev
        blk = V_nxt[:s, :]
        C[k] = 0.5 * (blk + blk.T)
        V_prev, V_cur = V_cur, V_nxt
    return C


def chebyshev_to_monomial_readings(
    C_est: np.ndarray,
    rho: float,
    C_var: Optional[np.ndarray] = None,
) -> Tuple[np.ndarray, np.ndarray]:
    K = C_est.shape[0] - 1
    s = C_est.shape[1]
    if C_var is None:
        C_var = np.array([0.0 if k < 3 else 1.0 for k in range(K + 1)], dtype=np.float64)
    c2m = cheb_to_monomial_matrix(K)
    R_est = np.zeros_like(C_est)
    weights = np.ones(K + 1, dtype=np.float64)
    for k in range(K + 1):
        scale = rho ** k
        blk = np.zeros((s, s), dtype=np.float64)
        var_k = 0.0
        for j in range(k + 1):
            coef = c2m[k, j]
            if coef != 0.0:
                blk += (scale * coef) * C_est[j]
                var_k += ((scale * coef) ** 2) * float(C_var[j])
        R_est[k] = 0.5 * (blk + blk.T)
        if k >= 3:
            weights[k] = 1.0 / max(math.sqrt(var_k), 1e-30)
    R_est[0] = np.eye(s, dtype=np.float64)
    if K >= 1:
        R_est[1] = np.zeros((s, s), dtype=np.float64)
    if K >= 2:
        R_est[2] = np.eye(s, dtype=np.float64)
    return R_est, weights


def _upper_tri_indices(s: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    rs, cs = np.triu_indices(s)
    mult = np.where(rs == cs, 1.0, math.sqrt(2.0))
    return rs, cs, mult


def simulate_time_domain(
    H: np.ndarray,
    times: np.ndarray,
    gamma: float = 0.0,
) -> np.ndarray:
    H = np.asarray(H, dtype=np.float64)
    times = np.asarray(times, dtype=np.float64)
    u, _L = H.shape
    s = u + 1
    M = build_M_float64(H)
    evals, Q = np.linalg.eigh(M)
    US = Q[:s, :]
    phases = np.exp((-gamma - 1j * evals[None, :]) * times[:, None])
    G = np.einsum("pa,ma,qa->mpq", US, phases, US)
    return 0.5 * (G + np.swapaxes(G, 1, 2))


def simulate_and_jacobian_time_domain(
    H: np.ndarray,
    times: np.ndarray,
    gamma: float = 0.0,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return G(t_m), stacked Re/Im isometric upper-tri vector y, and exact Daleckii-Krein Jacobian J."""
    H = np.asarray(H, dtype=np.float64)
    times = np.asarray(times, dtype=np.float64)
    u, L = H.shape
    s = u + 1
    M = build_M_float64(H)
    evals, Q = np.linalg.eigh(M)

    US = Q[:s, :]
    UU = Q[s : s + u, :]
    UW = Q[s + u : s + u + L, :]
    nt = len(times)

    decay = np.exp(-gamma * times)
    exp_l = np.exp(-1j * times[:, None] * evals[None, :])
    G = np.einsum("pa,ma,qa->mpq", US, decay[:, None] * exp_l, US)
    G = 0.5 * (G + np.swapaxes(G, 1, 2))

    diff = evals[:, None] - evals[None, :]
    same = np.abs(diff) <= 1e-10
    safe_diff = np.where(same, 1.0, diff)
    mean_l = 0.5 * (evals[:, None] + evals[None, :])

    num = exp_l[:, :, None] - exp_l[:, None, :]
    Phi_diff = num / safe_diff[None, :, :]
    Phi_same = (-1j * times[:, None, None]) * np.exp(-1j * times[:, None, None] * mean_l[None, :, :])
    Phi = np.where(same[None, :, :], Phi_same, Phi_diff)

    XU = US[:, None, :] * UU[None, :, :]
    XW = US[:, None, :] * UW[None, :, :]
    Z = np.einsum("pia,mab->mpib", XU, Phi, optimize=True)
    T = np.einsum("mpib,qjb->mpqij", Z, XW, optimize=True)
    dG = decay[:, None, None, None, None] * (T + np.swapaxes(T, 1, 2))

    rs, cs, mult = _upper_tri_indices(s)
    m_tri = len(rs)
    G_tri = G[:, rs, cs] * mult[None, :]
    dG_tri = (dG[:, rs, cs, :, :] * mult[None, :, None, None]).reshape(nt * m_tri, u * L)

    y = np.concatenate([G_tri.real.reshape(-1), G_tri.imag.reshape(-1)])
    J = np.vstack([dG_tri.real, dG_tri.imag])
    return G, y, J


def classical_time_domain_crlb(
    H: np.ndarray,
    times: np.ndarray,
    gamma: float,
    sigma_noise: float,
) -> Dict[str, float]:
    """Exact classical linearized Gaussian CRLB for additive complex symmetric Gaussian readout noise.

    Noise model: at each time step t_m, Re(E_m) and Im(E_m) are independent symmetric Gaussian
    matrices whose isometric upper-tri vectorizations satisfy
      Cov(svec(Re E_m)) = Cov(svec(Im E_m)) = sigma_e^2 I_{m_tri},
      sigma_e = sigma_noise / sqrt(2 * m_tri),   E[||E_m||_F^2] = sigma_noise^2.
    Fisher information: I(H) = sigma_e^{-2} J^T J.
    """
    _, _, J = simulate_and_jacobian_time_domain(H, times, gamma=gamma)
    svals = np.linalg.svd(J, compute_uv=False)
    smax = float(svals[0]) if len(svals) else 0.0
    smin = float(svals[-1]) if len(svals) else 0.0
    cond = (smax / smin) if smin > 0 else float("inf")
    h_norm = max(float(np.linalg.norm(H, "fro")), 1e-30)
    u = H.shape[0]
    s = u + 1
    m_tri = s * (s + 1) // 2
    sigma_e = float(sigma_noise) / math.sqrt(2.0 * m_tri)
    rms_rel = float(sigma_e * math.sqrt(np.sum(1.0 / np.maximum(svals ** 2, 1e-300))) / h_norm) if smin > 0 else float("inf")
    med_rel = _linearized_gaussian_median_rel(svals, sigma_e, h_norm)
    return {
        "cond": cond,
        "sigma_min": smin,
        "classical_crlb_rms_rel_err": rms_rel,
        "classical_crlb_median_rel_err": med_rel,
    }


def add_time_domain_noise(
    G_clean: np.ndarray,
    sigma_noise: float,
    rng: np.random.Generator,
    *,
    legacy_sphere_norm: bool = False,
) -> np.ndarray:
    """Add true i.i.d. complex symmetric Gaussian readout noise with E[||E_m||_F^2] = sigma_noise^2."""
    G_noisy = G_clean.copy()
    nt, s, _ = G_clean.shape
    comp_rms = float(sigma_noise) / math.sqrt(2.0)
    for m in range(nt):
        if legacy_sphere_norm:
            Er = rng.standard_normal((s, s))
            Ei = rng.standard_normal((s, s))
            Ec = 0.5 * (Er + Er.T) + 1j * 0.5 * (Ei + Ei.T)
            en = float(np.linalg.norm(Ec, "fro"))
            Ec = Ec / max(en, 1e-30)
            G_noisy[m] = G_clean[m] + sigma_noise * Ec
        else:
            Er = _sample_iid_sym_gaussian(s, comp_rms, rng)
            Ei = _sample_iid_sym_gaussian(s, comp_rms, rng)
            G_noisy[m] = G_clean[m] + (Er + 1j * Ei)
    return G_noisy


def estimate_rho_hann_fft_legacy(
    G_obs: np.ndarray,
    times: np.ndarray,
    *,
    gamma: float = 0.0,
    power_threshold: float = 5e-3,
    safety_factor: float = 1.15,
) -> float:
    """Legacy v2.0.0 Hann-FFT heuristic (retained ONLY for spectral-leakage diagnostic audit).

    WARNING: Not a guaranteed upper bound; at power_threshold=5e-3, weakly observable extreme
    eigenmodes fall below threshold and the returned frequency tracks Hann-window main-lobe
    width (~12.64 / T), matching a damped constant-signal control and underestimating ||M||_2
    at longer horizons.
    """
    times = np.asarray(times, dtype=np.float64)
    nt = len(times)
    dt = float(times[1] - times[0])
    comp = np.minimum(np.exp(gamma * times), 3.0)
    G_w = G_obs * comp[:, None, None]
    win = np.hanning(nt)[:, None, None]
    n_fft = max(1024, 8 * nt)
    spec = np.fft.fft(G_w * win, n=n_fft, axis=0)
    power = np.sum(np.abs(spec) ** 2, axis=(1, 2))
    freqs = np.abs(2.0 * math.pi * np.fft.fftfreq(n_fft, d=dt))
    peak = float(np.max(power))
    active = freqs[power >= power_threshold * peak]
    omega_max = float(np.max(active)) if len(active) > 0 else float(math.pi / dt)
    return float(safety_factor) * omega_max


def estimate_rho_esprit_from_G(
    G_obs: np.ndarray,
    times: np.ndarray,
    *,
    gamma: float = 0.0,
    safety_factor: float = 1.10,
) -> float:
    """Observable-only Block-Hankel ESPRIT heuristic spectral-scale estimator (zero ground-truth H).

    Forms a block-Hankel matrix from G_obs(t_m), estimates the singular-value noise floor from
    the lower half of the singular spectrum, extracts damped complex poles z_k = exp((-gamma - i*lambda_k)*dt)
    via shift-invariance least squares, and returns safety_factor * max_k |arg(z_k)| / dt.

    IMPORTANT LIMITATIONS (not a guaranteed upper bound):
      1. Eliminates Hann-window spectral leakage (returns 0.0 on a damped constant-signal control).
      2. Subject to Nyquist aliasing when dt * ||M(H)||_2 > pi (angles wrap modulo 2*pi/dt).
      3. Weakly observable extreme eigenmodes whose boundary projection falls below the SVD
         noise-floor threshold can still be missed and lead to underestimation.
    """
    del gamma  # pole angles are invariant to uniform damping gamma
    times = np.asarray(times, dtype=np.float64)
    nt, s, _ = G_obs.shape
    dt = float(times[1] - times[0])
    L_h = nt // 2
    K_h = nt - L_h
    H_blk = np.empty((L_h * s, K_h * s), dtype=np.complex128)
    for i in range(L_h):
        for j in range(K_h):
            H_blk[i * s : (i + 1) * s, j * s : (j + 1) * s] = G_obs[i + j]
    U, sv, _ = np.linalg.svd(H_blk, full_matrices=False)
    if len(sv) == 0 or sv[0] <= 0.0:
        return 0.0
    tail = sv[len(sv) // 2 :]
    nf = float(np.median(tail)) if len(tail) else 0.0
    thresh = max(1e-4 * float(sv[0]), 12.0 * nf)
    r = int(np.sum(sv > thresh))
    r = max(1, min(r, (L_h - 1) * s))
    U1, U2 = U[:-s, :r], U[s:, :r]
    Z, _, _, _ = np.linalg.lstsq(U1, U2, rcond=None)
    eigs = np.linalg.eigvals(Z)
    valid = eigs[(np.abs(eigs) > 0.05) & (np.abs(eigs) < 1.05)]
    if len(valid) == 0:
        return 0.0
    omegas = np.abs(np.angle(valid)) / dt
    return float(safety_factor) * float(np.max(omegas))


# Default observable-only time-domain spectral-scale heuristic (ESPRIT replaces legacy Hann-FFT)
estimate_rho_from_G = estimate_rho_esprit_from_G


# =============================================================================
# 2. Regularized Jacobi-Anger Extraction & Direct Daleckii-Krein Time LM
# =============================================================================


def extract_moments_jacobi_anger(
    G_noisy: np.ndarray,
    times: np.ndarray,
    K_target: int,
    rho: float,
    *,
    gamma: float = 0.0,
    ridge: float = 1e-5,
) -> Tuple[np.ndarray, np.ndarray]:
    times = np.asarray(times, dtype=np.float64)
    nt, s, _ = G_noisy.shape
    decay = np.exp(-gamma * times)
    x = rho * times

    k_max = K_target
    while k_max < 2 * nt - 4 and float(np.max(np.abs(jv(k_max + 2, x)))) > 1e-6:
        k_max += 2
    even_ks = list(range(4, max(k_max, K_target) + 1, 2))
    odd_ks = list(range(3, max(k_max, K_target) + 1, 2))

    eye_s = np.eye(s, dtype=np.float64)
    C0 = eye_s
    C2 = (2.0 / (rho ** 2) - 1.0) * eye_s

    rhs_e = (
        G_noisy.real
        - (decay * jv(0, x))[:, None, None] * C0[None]
        + (2.0 * decay * jv(2, x))[:, None, None] * C2[None]
    )
    A_e = np.column_stack([2.0 * decay * ((-1.0) ** (k // 2)) * jv(k, x) for k in even_ks])
    pinv_e = np.linalg.solve(A_e.T @ A_e + (ridge ** 2) * np.eye(len(even_ks)), A_e.T)
    sol_e = pinv_e @ rhs_e.reshape(nt, s * s)

    rhs_o = (-G_noisy.imag).reshape(nt, s * s)
    A_o = np.column_stack([2.0 * decay * ((-1.0) ** ((k - 1) // 2)) * jv(k, x) for k in odd_ks])
    pinv_o = np.linalg.solve(A_o.T @ A_o + (ridge ** 2) * np.eye(len(odd_ks)), A_o.T)
    sol_o = pinv_o @ rhs_o

    C_est = np.zeros((K_target + 1, s, s), dtype=np.float64)
    C_est[0] = C0
    if K_target >= 2:
        C_est[2] = C2
    C_var = np.zeros(K_target + 1, dtype=np.float64)

    for idx, k in enumerate(even_ks):
        if k <= K_target:
            blk = sol_e[idx].reshape(s, s)
            C_est[k] = 0.5 * (blk + blk.T)
            C_var[k] = float(np.sum(pinv_e[idx] ** 2))
    for idx, k in enumerate(odd_ks):
        if k <= K_target:
            blk = sol_o[idx].reshape(s, s)
            C_est[k] = 0.5 * (blk + blk.T)
            C_var[k] = float(np.sum(pinv_o[idx] ** 2))

    return chebyshev_to_monomial_readings(C_est, rho, C_var)


def _safe_half_sq_norm_t(r: np.ndarray) -> float:
    if not np.all(np.isfinite(r)):
        return float("inf")
    if r.size == 0:
        return 0.0
    if float(np.max(np.abs(r))) > 1e140:
        return float("inf")
    val = 0.5 * float(np.dot(r, r))
    return val if math.isfinite(val) else float("inf")


def time_domain_lm_polish(
    H_init: np.ndarray,
    G_obs: np.ndarray,
    times: np.ndarray,
    *,
    gamma: float = 0.0,
    max_iters: int = 18,
    tol: float = 1e-13,
) -> Tuple[np.ndarray, float, int]:
    H = np.asarray(H_init, dtype=np.float64).copy()
    if not np.all(np.isfinite(H)) or float(np.linalg.norm(H, "fro")) > 1e5:
        return H, float("inf"), 0
    u, L = H.shape
    s = u + 1
    rs, cs, mult = _upper_tri_indices(s)
    G_tri = G_obs[:, rs, cs] * mult[None, :]
    y_obs = np.concatenate([G_tri.real.reshape(-1), G_tri.imag.reshape(-1)])
    obs_norm = max(float(np.linalg.norm(y_obs)), 1e-300)

    mu = 1e-5
    _, y_cur, J = simulate_and_jacobian_time_domain(H, times, gamma=gamma)
    if not (np.all(np.isfinite(y_cur)) and np.all(np.isfinite(J))):
        return H, float("inf"), 0
    r = y_cur - y_obs
    cost = _safe_half_sq_norm_t(r)
    if not math.isfinite(cost):
        return H, float("inf"), 0
    iters = 0

    for _ in range(max_iters):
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
        for _try in range(7):
            A_lm = JTJ + mu * np.diag(diag)
            try:
                step = -np.linalg.solve(A_lm, g)
            except np.linalg.LinAlgError:
                mu *= 10.0
                continue
            H_new = H + step.reshape(u, L)
            if not np.all(np.isfinite(H_new)) or float(np.linalg.norm(H_new, "fro")) > 1e5:
                mu *= 10.0
                continue
            G_new = simulate_time_domain(H_new, times, gamma=gamma)
            G_new_tri = G_new[:, rs, cs] * mult[None, :]
            y_new = np.concatenate([G_new_tri.real.reshape(-1), G_new_tri.imag.reshape(-1)])
            r_new = y_new - y_obs
            cost_new = _safe_half_sq_norm_t(r_new)
            if cost_new < cost:
                H = H_new
                mu = max(mu * 0.25, 1e-14)
                iters += 1
                accepted = True
                if float(np.linalg.norm(step)) <= 1e-12 * max(float(np.linalg.norm(H, "fro")), 1.0):
                    return H, math.sqrt(2.0 * cost_new) / obs_norm, iters
                _, y_cur, J = simulate_and_jacobian_time_domain(H, times, gamma=gamma)
                if not (np.all(np.isfinite(y_cur)) and np.all(np.isfinite(J))):
                    return H, math.sqrt(2.0 * cost_new) / obs_norm, iters
                r = y_cur - y_obs
                cost = _safe_half_sq_norm_t(r)
                break
            mu *= 10.0
        if not accepted:
            break

    return H, (math.sqrt(2.0 * cost) / obs_norm if math.isfinite(cost) else float("inf")), iters


@dataclass
class TimeDecodeResult:
    method: str
    status: str
    H: Optional[np.ndarray]
    time_rel_residual: float
    wall_ms: float
    branch: str = ""


def _time_residual(H: Optional[np.ndarray], G_obs: np.ndarray, times: np.ndarray, gamma: float) -> float:
    if H is None or not np.all(np.isfinite(H)) or float(np.linalg.norm(H, "fro")) > 1e5:
        return float("inf")
    G_hat = simulate_time_domain(H, times, gamma=gamma)
    if not np.all(np.isfinite(G_hat)):
        return float("inf")
    diff = G_hat - G_obs
    if not np.all(np.isfinite(diff)) or float(np.max(np.abs(diff))) > 1e140:
        return float("inf")
    return float(np.linalg.norm(diff)) / max(float(np.linalg.norm(G_obs)), 1e-300)


def decode_time_domain_methods(
    G_obs: np.ndarray,
    times: np.ndarray,
    u: int,
    L: int,
    rho: float,
    *,
    gamma: float = 0.0,
    ridge: float = 1e-5,
    rng: np.random.Generator,
    n_random_restarts: int = 3,
    include_rand10: bool = False,
    lm_iters: int = 18,
    H_true_diagnostic: Optional[np.ndarray] = None,
) -> Dict[str, TimeDecodeResult]:
    K_sq = L - u + 2
    K_w = L + 2
    out: Dict[str, TimeDecodeResult] = {}

    t0 = time.perf_counter()
    R6, w6 = extract_moments_jacobi_anger(G_obs, times, K_sq, rho, gamma=gamma, ridge=ridge)
    dt_ja6 = (time.perf_counter() - t0) * 1e3

    t0 = time.perf_counter()
    Rw, ww = extract_moments_jacobi_anger(G_obs, times, K_w, rho, gamma=gamma, ridge=ridge)
    dt_jaw = (time.perf_counter() - t0) * 1e3

    t0 = time.perf_counter()
    r_peel = decode_col_by_col_float64(Rw, u, L, ww)
    dt_p = dt_jaw + (time.perf_counter() - t0) * 1e3
    out["Kw_JA_peel"] = TimeDecodeResult(
        "Kw_JA_peel", r_peel.status, r_peel.H,
        _time_residual(r_peel.H, G_obs, times, gamma) if r_peel.H is not None else float("inf"),
        dt_p, "ja+peel",
    )

    t0 = time.perf_counter()
    r_ref = decode_six_step_ref_float64(R6, u, L, w6)
    dt_ref = dt_ja6 + (time.perf_counter() - t0) * 1e3
    out["K6_JA_ref"] = TimeDecodeResult(
        "K6_JA_ref", r_ref.status, r_ref.H,
        _time_residual(r_ref.H, G_obs, times, gamma) if r_ref.H is not None else float("inf"),
        dt_ref, f"ja+{r_ref.branch}",
    )

    t0 = time.perf_counter()
    r_m6 = decode_six_step_spectral_lm_float64(R6, u, L, w6, max_iters=8)
    dt_m6 = dt_ja6 + (time.perf_counter() - t0) * 1e3
    out["K6_JA_mLM"] = TimeDecodeResult(
        "K6_JA_mLM", r_m6.status, r_m6.H,
        _time_residual(r_m6.H, G_obs, times, gamma) if r_m6.H is not None else float("inf"),
        dt_m6, f"ja+{r_m6.branch}",
    )

    t0 = time.perf_counter()
    if r_m6.H is not None and np.all(np.isfinite(r_m6.H)) and float(np.linalg.norm(r_m6.H, "fro")) < 1e4:
        H_k6_dk, res_k6_dk, _ = time_domain_lm_polish(r_m6.H, G_obs, times, gamma=gamma, max_iters=lm_iters)
        out["K6_JA_dkLM"] = TimeDecodeResult(
            "K6_JA_dkLM", "ok", H_k6_dk, res_k6_dk, dt_m6 + (time.perf_counter() - t0) * 1e3, f"ja+{r_m6.branch}+dk_lm"
        )
    else:
        out["K6_JA_dkLM"] = TimeDecodeResult("K6_JA_dkLM", "failed", None, float("inf"), dt_m6, "seed_failed")

    t0 = time.perf_counter()
    if r_peel.H is not None and np.all(np.isfinite(r_peel.H)) and float(np.linalg.norm(r_peel.H, "fro")) < 1e4:
        H_kw_dk, res_kw_dk, _ = time_domain_lm_polish(r_peel.H, G_obs, times, gamma=gamma, max_iters=lm_iters)
        out["Kw_JA_dkLM"] = TimeDecodeResult(
            "Kw_JA_dkLM", "ok", H_kw_dk, res_kw_dk, dt_p + (time.perf_counter() - t0) * 1e3, "ja+peel+dk_lm"
        )
    else:
        out["Kw_JA_dkLM"] = TimeDecodeResult("Kw_JA_dkLM", "failed", None, float("inf"), dt_p, "seed_diverged")

    est_h_norm = math.sqrt(max(float(np.trace(R6[4, :u, :u] - np.eye(u))), 1.0))
    entry_scale = est_h_norm / math.sqrt(u * L)

    t0 = time.perf_counter()
    best_r3: Optional[Tuple[float, np.ndarray]] = None
    for _ in range(n_random_restarts):
        H0 = rng.standard_normal((u, L)) * entry_scale
        H_r, res_r, _ = time_domain_lm_polish(H0, G_obs, times, gamma=gamma, max_iters=lm_iters)
        if best_r3 is None or res_r < best_r3[0]:
            best_r3 = (res_r, H_r)
    dt_r3 = (time.perf_counter() - t0) * 1e3
    assert best_r3 is not None
    rand_key = f"Rand{n_random_restarts}_dkLM"
    out[rand_key] = TimeDecodeResult(rand_key, "ok", best_r3[1], best_r3[0], dt_r3, f"rand{n_random_restarts}+dk_lm")

    if include_rand10:
        t0 = time.perf_counter()
        best_r10 = best_r3
        for _ in range(max(0, 10 - n_random_restarts)):
            H0 = rng.standard_normal((u, L)) * entry_scale
            H_r, res_r, _ = time_domain_lm_polish(H0, G_obs, times, gamma=gamma, max_iters=lm_iters)
            if res_r < best_r10[0]:
                best_r10 = (res_r, H_r)
        dt_r10 = dt_r3 + (time.perf_counter() - t0) * 1e3
        out["Rand10_dkLM"] = TimeDecodeResult("Rand10_dkLM", "ok", best_r10[1], best_r10[0], dt_r10, "rand10+dk_lm")

    if H_true_diagnostic is not None:
        t0 = time.perf_counter()
        pert = rng.standard_normal((u, L))
        pert = pert / max(float(np.linalg.norm(pert, "fro")), 1e-30) * (0.05 * float(np.linalg.norm(H_true_diagnostic, "fro")))
        H_o, res_o, _ = time_domain_lm_polish(H_true_diagnostic + pert, G_obs, times, gamma=gamma, max_iters=lm_iters)
        out["Oracle_dkLM_DIAGNOSTIC"] = TimeDecodeResult("Oracle_dkLM_DIAGNOSTIC", "ok", H_o, res_o, (time.perf_counter() - t0) * 1e3, "oracle_diag+dk_lm")

    return out


# =============================================================================
# 3. Evaluation Harnesses (Matched Classical CRLB, Expanded Samples, Rho Sweep)
# =============================================================================


def _rel_err(H_hat: Optional[np.ndarray], H_true: np.ndarray) -> float:
    if H_hat is None or not np.all(np.isfinite(H_hat)):
        return float("inf")
    return float(np.linalg.norm(H_hat - H_true, "fro") / max(np.linalg.norm(H_true, "fro"), 1e-30))


def evaluate_time_ensemble(
    matrices: Sequence[np.ndarray],
    *,
    T_norm: Optional[float] = 12.0,
    gamma_ratio: Optional[float] = 0.05,
    T_fixed: Optional[float] = None,
    gamma_fixed: Optional[float] = None,
    sigma_noise: float,
    rho_mode: str = "fixed_slack",  # "fixed_slack" | "observable_esprit" | "legacy_hann_fft"
    rho_slack: float = 1.10,
    n_times: int = 64,
    trials_per_matrix: int = 1,
    seed: int = 20261219,
    n_random_restarts: int = 3,
    include_rand10: bool = False,
    include_oracle_diagnostic: bool = False,
    lm_iters: int = 18,
    legacy_sphere_norm: bool = False,
) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)
    u, L = matrices[0].shape
    rand_key = f"Rand{n_random_restarts}_dkLM"
    mnames = ["Kw_JA_peel", "K6_JA_ref", "K6_JA_mLM", "K6_JA_dkLM", "Kw_JA_dkLM", rand_key]
    if include_rand10:
        mnames.append("Rand10_dkLM")
    if include_oracle_diagnostic:
        mnames.append("Oracle_dkLM_DIAGNOSTIC")

    errs: Dict[str, List[float]] = {m: [] for m in mnames}
    walls: Dict[str, List[float]] = {m: [] for m in mnames}
    cr_rms_vals: List[float] = []
    cr_med_vals: List[float] = []
    rho_ratios_used: List[float] = []
    op_norms: List[float] = []

    ridge = max(sigma_noise, 1e-6)
    fixed_protocol = (T_fixed is not None and gamma_fixed is not None)
    for H in matrices:
        op_norm = float(np.linalg.norm(build_M_float64(H), 2))
        op_norms.append(op_norm)
        if fixed_protocol:
            T_end = float(T_fixed)
            gamma = float(gamma_fixed)
        else:
            assert T_norm is not None and gamma_ratio is not None
            T_end = float(T_norm) / op_norm
            gamma = float(gamma_ratio) * op_norm
        times = np.linspace(T_end / n_times, T_end, n_times)
        G_clean = simulate_time_domain(H, times, gamma=gamma)
        cr_info = classical_time_domain_crlb(H, times, gamma, sigma_noise)
        cr_rms_vals.append(cr_info["classical_crlb_rms_rel_err"])
        cr_med_vals.append(cr_info["classical_crlb_median_rel_err"])

        for _ in range(trials_per_matrix):
            G_noisy = add_time_domain_noise(G_clean, sigma_noise, rng, legacy_sphere_norm=legacy_sphere_norm)
            if rho_mode == "observable_esprit":
                rho = estimate_rho_esprit_from_G(G_noisy, times, gamma=gamma)
            elif rho_mode == "legacy_hann_fft":
                rho = estimate_rho_hann_fft_legacy(G_noisy, times, gamma=gamma)
            else:
                rho = rho_slack * op_norm
            rho_ratios_used.append(rho / op_norm)

            res = decode_time_domain_methods(
                G_noisy, times, u, L, rho, gamma=gamma, ridge=ridge, rng=rng,
                n_random_restarts=n_random_restarts, include_rand10=include_rand10,
                lm_iters=lm_iters, H_true_diagnostic=(H if include_oracle_diagnostic else None),
            )
            for m in mnames:
                errs[m].append(_rel_err(res[m].H, H))
                walls[m].append(res[m].wall_ms)

    return {
        "u": u,
        "L": L,
        "num_matrices": len(matrices),
        "trials_per_matrix": trials_per_matrix,
        "total_trials": len(matrices) * trials_per_matrix,
        "schedule_mode": "fixed_physical_T_and_gamma" if fixed_protocol else "norm_scaled_T_and_gamma",
        "T_norm": T_norm if not fixed_protocol else None,
        "gamma_ratio": gamma_ratio if not fixed_protocol else None,
        "T_fixed": T_fixed if fixed_protocol else None,
        "gamma_fixed": gamma_fixed if fixed_protocol else None,
        "op_norm_range": [float(min(op_norms)), float(max(op_norms))],
        "rho_mode": rho_mode,
        "rho_slack": rho_slack,
        "rho_ratio_median_used": float(np.median(rho_ratios_used)),
        "rho_ratio_range_used": [float(min(rho_ratios_used)), float(max(rho_ratios_used))],
        "sigma_noise": sigma_noise,
        "noise_distribution": "legacy_frobenius_sphere" if legacy_sphere_norm else "iid_complex_symmetric_gaussian",
        "n_times": n_times,
        "n_random_restarts": n_random_restarts,
        "classical_crlb_rms_rel_err": float(math.sqrt(float(np.mean(np.array(cr_rms_vals) ** 2)))),
        "classical_crlb_median_rel_err": float(np.median(cr_med_vals)),
        "median_reference_note": "Monte Carlo linearized Gaussian median reference (2000 draws), NOT an analytical closed-form median CRLB.",
        "methods": {
            m: summarize_errors_v2(errs[m], walls[m], n_matrices=len(matrices), trials_per_matrix=trials_per_matrix)
            for m in mnames
        },
    }


def evaluate_chebyshev_qsp_ensemble(
    matrices: Sequence[np.ndarray],
    *,
    sigma_noise: float,
    rho_slack: float = 1.10,
    trials_per_matrix: int = 3,
    seed: int = 20261219,
) -> Dict[str, Any]:
    """Protocol B: Simulated discrete-time Chebyshev QSP readout under true i.i.d. symmetric Gaussian noise."""
    rng = np.random.default_rng(seed)
    u, L = matrices[0].shape
    K_sq = L - u + 2
    K_w = L + 2
    s = u + 1
    mnames = ["qsp_Kw_peel", "qsp_K6_ref", "qsp_K6_specJ", "qsp_K6_LM", "qsp_Kw_LM"]
    errs: Dict[str, List[float]] = {m: [] for m in mnames}
    walls: Dict[str, List[float]] = {m: [] for m in mnames}

    for H in matrices:
        op_norm = float(np.linalg.norm(build_M_float64(H), 2))
        rho = rho_slack * op_norm
        C_clean = simulate_chebyshev_qsp(H, K_w, rho)
        for _ in range(trials_per_matrix):
            C_noisy = C_clean.copy()
            for k in range(3, K_w + 1):
                C_noisy[k] = C_clean[k] + _sample_iid_sym_gaussian(s, sigma_noise, rng)
            R_w, w_w = chebyshev_to_monomial_readings(C_noisy, rho)
            R_6, w_6 = R_w[: K_sq + 1], w_w[: K_sq + 1]

            r_p = decode_col_by_col_float64(R_w, u, L, w_w)
            r_ref = decode_six_step_ref_float64(R_6, u, L, w_6)
            r_sp = decode_six_step_spectral_j_float64(R_6, u, L, w_6)
            r_k6 = decode_six_step_spectral_lm_float64(R_6, u, L, w_6)
            r_kw = decode_col_by_col_lm_float64(R_w, u, L, w_w)
            for tag, r in (
                ("qsp_Kw_peel", r_p),
                ("qsp_K6_ref", r_ref),
                ("qsp_K6_specJ", r_sp),
                ("qsp_K6_LM", r_k6),
                ("qsp_Kw_LM", r_kw),
            ):
                errs[tag].append(_rel_err(r.H, H))
                walls[tag].append(r.wall_ms)

    return {
        "u": u,
        "L": L,
        "K_sq": K_sq,
        "K_worst": K_w,
        "num_matrices": len(matrices),
        "trials_per_matrix": trials_per_matrix,
        "sigma_noise": sigma_noise,
        "noise_distribution": "iid_symmetric_gaussian",
        "rho_slack": rho_slack,
        "methods": {
            m: summarize_errors_v2(errs[m], walls[m], n_matrices=len(matrices), trials_per_matrix=trials_per_matrix)
            for m in mnames
        },
    }


def run_spectral_estimator_diagnostic(seed: int = 20261219) -> Dict[str, Any]:
    """Explicit spectral-scale estimator diagnostic comparing legacy Hann-FFT vs. Block-Hankel ESPRIT.

    Tests:
      1. Strictly positive 6x10 matrix H_pos > 0 across T*||M||_2 in {12, 16, 24, 36} (noiseless & sigma=1e-5).
      2. Damped constant-signal control G_const(t) = exp(-Gamma*t) * I_s (proving legacy Hann-FFT tracks
         window main-lobe leakage ~12.64/T whereas ESPRIT returns 0.0).
      3. Adversarial Nyquist-aliased grid (dt * ||M||_2 > pi) demonstrating why neither estimator is
         a guaranteed universal upper bound without Nyquist & boundary-observability hypotheses.
    """
    rng = np.random.default_rng(stable_tag_seed(seed, "diag|spectral_est"))
    H_pos = rng.uniform(0.2, 2.0, size=(6, 10))
    M = build_M_float64(H_pos)
    op = float(np.linalg.norm(M, 2))
    evals, Q = np.linalg.eigh(M)
    US = Q[:7, :]
    proj_sq = np.sum(US ** 2, axis=0)

    horizon_rows = []
    for Tn in (12.0, 16.0, 24.0, 36.0):
        T_end = Tn / op
        gamma = 0.05 * op
        times = np.linspace(T_end / 64, T_end, 64)
        G_clean = simulate_time_domain(H_pos, times, gamma=gamma)
        G_noisy = add_time_domain_noise(G_clean, 1e-5, np.random.default_rng(stable_tag_seed(seed, f"diag|hpos|{Tn}")))
        G_const = np.exp(-gamma * times)[:, None, None] * np.eye(7, dtype=np.complex128)[None, :, :]
        horizon_rows.append({
            "T_norm": Tn,
            "legacy_hann_fft_ratio_clean": estimate_rho_hann_fft_legacy(G_clean, times, gamma=gamma) / op,
            "legacy_hann_fft_ratio_const_control": estimate_rho_hann_fft_legacy(G_const, times, gamma=gamma) / op,
            "esprit_ratio_clean": estimate_rho_esprit_from_G(G_clean, times, gamma=gamma) / op,
            "esprit_ratio_sigma_1e-5": estimate_rho_esprit_from_G(G_noisy, times, gamma=gamma) / op,
            "esprit_ratio_const_control": estimate_rho_esprit_from_G(G_const, times, gamma=gamma) / op,
        })

    # Explicit Nyquist-aliasing failure demonstration: dt * op = 4.0 > pi
    dt_alias = 4.0 / op
    t_alias = np.linspace(dt_alias, 64 * dt_alias, 64)
    G_alias = simulate_time_domain(H_pos, t_alias, gamma=0.01 * op)
    nyquist_ratio = estimate_rho_esprit_from_G(G_alias, t_alias) / op

    return {
        "positive_6x10_op_norm": op,
        "extreme_mode_boundary_weight_min_eval": float(proj_sq[0]),
        "extreme_mode_boundary_weight_max_eval": float(proj_sq[-1]),
        "horizon_comparison": horizon_rows,
        "nyquist_aliasing_test": {
            "dt_times_op_norm": 4.0,
            "nyquist_limit": math.pi,
            "esprit_ratio_aliased": nyquist_ratio,
            "underestimated_due_to_aliasing": bool(nyquist_ratio < 1.0),
        },
        "warning_note": "Neither FFT nor ESPRIT is a guaranteed mathematical upper bound on ||M(H)||_2 without Nyquist sampling (dt*||M||_2 < pi) and boundary observability of extreme eigenmodes.",
    }


def run_full_time_domain_study(
    seed: int = 20261219,
    *,
    include_u8: bool = True,
    checkpoint_path: Optional[Path] = None,
) -> Dict[str, Any]:
    """Run canonical deterministic time-domain & Chebyshev/QSP benchmark suite.

    Uses independent SHA-256-seeded RNG streams per experiment and zero runtime-dependent
    branching so results are invariant to host speed or partial experiment execution.
    """
    t0 = time.perf_counter()

    def _ckpt(partial: Dict[str, Any], stage: str) -> None:
        print(f"[time_domain_v2] completed {stage} ({time.perf_counter() - t0:.1f}s)", flush=True)
        if checkpoint_path is not None:
            checkpoint_path.parent.mkdir(parents=True, exist_ok=True)
            checkpoint_path.write_text(json.dumps(partial, indent=2), encoding="utf-8")

    out: Dict[str, Any] = {
        "schema": "shared_axis_time_domain_tomography_v2_1",
        "seed": seed,
        "rng_policy": "independent_per_experiment_sha256_streams",
        "pilot_gating": "disabled_canonical_fixed_grid",
    }

    # T1: Coherence-horizon sweep on Mixed 3x7
    horizon_sweep = []
    for idx, T_norm in enumerate((6.0, 8.0, 10.0, 12.0, 16.0)):
        horizon_sweep.append(
            evaluate_time_ensemble(
                [MIXED_EXAMPLE],
                T_norm=T_norm,
                gamma_ratio=0.05,
                sigma_noise=1e-5,
                rho_slack=1.10,
                n_times=64,
                trials_per_matrix=20,
                seed=stable_tag_seed(seed, f"T1|{idx}"),
            )
        )
    out["horizon_sweep"] = horizon_sweep
    _ckpt(out, "T1_horizon_sweep")

    # T2: Readout-noise & damping sweep on Mixed 3x7 at T*||M|| = 12.0
    noise_sweep = []
    for idx, (g_rat, sig) in enumerate(
        (
            (0.00, 1e-6),
            (0.00, 1e-5),
            (0.00, 1e-4),
            (0.05, 1e-6),
            (0.05, 1e-5),
            (0.05, 1e-4),
            (0.05, 1e-3),
            (0.15, 1e-5),
        )
    ):
        noise_sweep.append(
            evaluate_time_ensemble(
                [MIXED_EXAMPLE],
                T_norm=12.0,
                gamma_ratio=g_rat,
                sigma_noise=sig,
                rho_slack=1.10,
                n_times=64,
                trials_per_matrix=20,
                seed=stable_tag_seed(seed, f"T2|{idx}"),
            )
        )
    out["noise_sweep"] = noise_sweep
    _ckpt(out, "T2_noise_sweep")

    # T3: Independent spectral-scale rho robustness sweep (fixed slacks + observable ESPRIT + legacy Hann-FFT)
    mats_rho_37 = gen_well_conditioned_family(3, 7, 15, np.random.default_rng(stable_tag_seed(seed, "gen|T3|3x7")))
    mats_rho_60 = gen_well_conditioned_family(6, 10, 10, np.random.default_rng(stable_tag_seed(seed, "gen|T3|6x10")))
    rho_robustness_37 = []
    rho_robustness_60 = []
    for idx, (mode, slack, lbl) in enumerate(
        (
            ("fixed_slack", 0.90, "0.90x (under-est)"),
            ("fixed_slack", 0.95, "0.95x (under-est)"),
            ("fixed_slack", 1.00, "1.00x (tight)"),
            ("fixed_slack", 1.05, "1.05x (+5%)"),
            ("fixed_slack", 1.10, "1.10x (+10%)"),
            ("fixed_slack", 1.25, "1.25x (+25%)"),
            ("fixed_slack", 1.50, "1.50x (+50%)"),
            ("fixed_slack", 2.00, "2.00x (+100%)"),
            ("observable_esprit", 0.0, "observable_esprit (zero truth)"),
            ("legacy_hann_fft", 0.0, "legacy_hann_fft (diagnostic)"),
        )
    ):
        r37 = evaluate_time_ensemble(
            mats_rho_37, T_norm=12.0, gamma_ratio=0.05, sigma_noise=1e-5,
            rho_mode=mode, rho_slack=slack, n_times=64, trials_per_matrix=2,
            seed=stable_tag_seed(seed, f"T3_37|{idx}"), n_random_restarts=1,
        )
        r37["label"] = lbl
        rho_robustness_37.append(r37)

        r60 = evaluate_time_ensemble(
            mats_rho_60, T_norm=12.0, gamma_ratio=0.05, sigma_noise=1e-5,
            rho_mode=mode, rho_slack=slack, n_times=64, trials_per_matrix=2,
            seed=stable_tag_seed(seed, f"T3_60|{idx}"), n_random_restarts=1,
        )
        r60["label"] = lbl
        rho_robustness_60.append(r60)
    out["rho_robustness_3x7"] = rho_robustness_37
    out["rho_robustness_6x10"] = rho_robustness_60
    _ckpt(out, "T3_rho_robustness")

    # T4: Expanded adversarial 14D families & Multi-Dimension Scaling in Continuous-Time G(t)
    # Every family uses an independent SHA-256 RNG stream and consistent n_random_restarts=3 (Rand3_dkLM).
    families = {
        "well_conditioned_3x7": (gen_well_conditioned_family(3, 7, 20, np.random.default_rng(stable_tag_seed(seed, "gen|T4|wc_3x7"))), 3, True, 18),
        "near_vanishing_beta_3x7": (gen_near_vanishing_beta_family(20, np.random.default_rng(stable_tag_seed(seed, "gen|T4|vb_3x7"))), 3, False, 18),
        "rank2_singular_tail_3x7": (gen_rank2_singular_tail_family(20, np.random.default_rng(stable_tag_seed(seed, "gen|T4|r2_3x7"))), 3, False, 18),
        "sim_u2_L6_12links": (gen_well_conditioned_family(2, 6, 20, np.random.default_rng(stable_tag_seed(seed, "gen|T4|u2_L6"))), 3, False, 18),
        "sim_u4_L8_32links": (gen_well_conditioned_family(4, 8, 20, np.random.default_rng(stable_tag_seed(seed, "gen|T4|u4_L8"))), 3, False, 18),
        "sim_u5_L9_45links": (gen_well_conditioned_family(5, 9, 20, np.random.default_rng(stable_tag_seed(seed, "gen|T4|u5_L9"))), 3, False, 18),
        "sim_u6_L10_60links": (gen_well_conditioned_family(6, 10, 25, np.random.default_rng(stable_tag_seed(seed, "gen|T4|u6_L10"))), 3, True, 18),
    }
    if include_u8:
        families["sim_u8_L12_96links"] = (
            gen_well_conditioned_family(8, 12, 8, np.random.default_rng(stable_tag_seed(seed, "gen|T4|u8_L12"))),
            2, False, 14,
        )

    family_and_dim: Dict[str, Any] = {}
    for idx, (fname, (mats, n_tr, do_extra, lm_it)) in enumerate(families.items()):
        family_and_dim[fname] = evaluate_time_ensemble(
            mats,
            T_norm=12.0,
            gamma_ratio=0.05,
            sigma_noise=1e-5,
            rho_slack=1.10,
            n_times=64,
            trials_per_matrix=n_tr,
            seed=stable_tag_seed(seed, f"T4|{idx}|{fname}"),
            n_random_restarts=3,
            include_rand10=do_extra,
            include_oracle_diagnostic=do_extra,
            lm_iters=lm_it,
        )
        out["family_and_dim"] = family_and_dim
        _ckpt(out, f"T4_{fname}")

    # T5: Protocol B — Expanded Chebyshev QSP Scaling across (2,6)..(8,12) under true i.i.d. Gaussian noise
    qsp_scaling: Dict[str, Any] = {}
    for u, L in ((2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (8, 12)):
        n_m = 20 if u <= 6 else 10
        mats = gen_well_conditioned_family(u, L, n_m, np.random.default_rng(stable_tag_seed(seed, f"gen|T5|u{u}_L{L}")))
        qsp_scaling[f"u{u}_L{L}"] = {
            "sigma_1e-6": evaluate_chebyshev_qsp_ensemble(mats, sigma_noise=1e-6, trials_per_matrix=3, seed=stable_tag_seed(seed, f"QSP6|{u}")),
            "sigma_1e-5": evaluate_chebyshev_qsp_ensemble(mats, sigma_noise=1e-5, trials_per_matrix=3, seed=stable_tag_seed(seed, f"QSP5|{u}")),
        }
    out["qsp_scaling"] = qsp_scaling
    _ckpt(out, "T5_qsp_scaling")

    # T6: Traceable v1 Frobenius-sphere vs v2 true i.i.d. complex symmetric Gaussian comparison on (3,7)
    out["noise_audit_comparison"] = {
        "v1_legacy_sphere_norm": evaluate_time_ensemble(
            [MIXED_EXAMPLE], T_norm=12.0, gamma_ratio=0.05, sigma_noise=1e-5,
            n_times=64, trials_per_matrix=30, seed=stable_tag_seed(seed, "T6|sphere"),
            n_random_restarts=1, legacy_sphere_norm=True,
        ),
        "v2_iid_complex_sym_gaussian": evaluate_time_ensemble(
            [MIXED_EXAMPLE], T_norm=12.0, gamma_ratio=0.05, sigma_noise=1e-5,
            n_times=64, trials_per_matrix=30, seed=stable_tag_seed(seed, "T6|gauss"),
            n_random_restarts=1, legacy_sphere_norm=False,
        ),
    }
    _ckpt(out, "T6_noise_audit")

    # T7: Genuinely fixed physical horizon T=2.0, fixed damping Gamma=0.08, N_t=64 + observable ESPRIT rho
    #     (ZERO access to ground-truth ||M(H)||_2 in EITHER simulation grid OR estimator!)
    mats_fix_37 = gen_well_conditioned_family(3, 7, 20, np.random.default_rng(stable_tag_seed(seed, "gen|T7|3x7")))
    mats_fix_60 = gen_well_conditioned_family(6, 10, 20, np.random.default_rng(stable_tag_seed(seed, "gen|T7|6x10")))
    out["fixed_time_fixed_damping"] = {
        "u3_L7_T2_G008": evaluate_time_ensemble(
            mats_fix_37, T_norm=None, gamma_ratio=None, T_fixed=2.0, gamma_fixed=0.08,
            sigma_noise=1e-5, rho_mode="observable_esprit", rho_slack=0.0, n_times=64,
            trials_per_matrix=3, seed=stable_tag_seed(seed, "T7|3x7"), n_random_restarts=3,
        ),
        "u6_L10_T2_G008": evaluate_time_ensemble(
            mats_fix_60, T_norm=None, gamma_ratio=None, T_fixed=2.0, gamma_fixed=0.08,
            sigma_noise=1e-5, rho_mode="observable_esprit", rho_slack=0.0, n_times=64,
            trials_per_matrix=3, seed=stable_tag_seed(seed, "T7|6x10"), n_random_restarts=3,
        ),
    }
    _ckpt(out, "T7_fixed_time_fixed_damping")

    # T8: Spectral-scale estimator leakage & control diagnostic (Hann-FFT vs. constant control vs. ESPRIT)
    out["spectral_estimator_diagnostic"] = run_spectral_estimator_diagnostic(seed=seed)
    out["elapsed_sec"] = round(time.perf_counter() - t0, 3)
    _ckpt(out, "T8_complete")
    return out


def _fe(v: Optional[float]) -> str:
    return "FAIL" if (v is None or not math.isfinite(v)) else f"{v:.2e}"


def print_time_summary(rep: Dict[str, Any]) -> None:
    print(f"=== Simulated Continuous-Time G(t) & Chebyshev/QSP Tomography v2 (elapsed {rep['elapsed_sec']}s) ===\n")
    print("--- T4: Expanded Families & Scaling (true i.i.d. complex sym Gaussian, sigma=1e-5) ---")
    hdr = f"{'family / geometry':<25} | {'N':>3} | {'CR_rms':>8} {'K6_rms':>8} | {'CR_med':>8} {'K6_med':>8} {'Kw_med':>8} {'R3_med':>8} | {'pK6':>5} {'pKw':>5} {'pR3':>5}"
    print(hdr)
    print("-" * len(hdr))
    for fname, row in rep["family_and_dim"].items():
        m = row["methods"]
        print(
            f"{fname:<25} | {row['total_trials']:3d} | "
            f"{_fe(row['classical_crlb_rms_rel_err']):>8} {_fe(m['K6_JA_dkLM']['rms_rel_err']):>8} | "
            f"{_fe(row['classical_crlb_median_rel_err']):>8} {_fe(m['K6_JA_dkLM']['median_rel_err']):>8} "
            f"{_fe(m['Kw_JA_dkLM']['median_rel_err']):>8} {_fe(m['Rand3_dkLM']['median_rel_err']):>8} | "
            f"{100*m['K6_JA_dkLM']['pass_1e3_rate']:4.0f}% {100*m['Kw_JA_dkLM']['pass_1e3_rate']:4.0f}% {100*m['Rand3_dkLM']['pass_1e3_rate']:4.0f}%"
        )


def main() -> None:
    out = Path(__file__).resolve().parents[2] / "data" / "time_domain_tomography_results_v2.json"
    rep = run_full_time_domain_study(seed=20261219, include_u8=True, checkpoint_path=out)
    print_time_summary(rep)
    print(f"\nSaved v2 results to {out}")


if __name__ == "__main__":
    main()
