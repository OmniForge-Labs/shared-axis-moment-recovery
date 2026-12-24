#!/usr/bin/env python3
"""Independent pure-stdlib exact verifier for the all-u K=5 non-identifiability theorem (v3.0.0).

Strictly standalone (ZERO third-party imports, ZERO imports from shared_axis_companion,
ZERO `assert` statements so `python3 -O` cannot weaken any check, ZERO `float` in exact
checks; passes byte-identical under `python3 -I` and `python3 -IO`):

  1. Exact arbitrary-precision integer full M(H)^0..M(H)^6 verification of path-reversal
     collisions at h_3 = 0 for u in {2, 3, 4, 5, 6, 7, 8, 10, 12, 16}:
     confirms R_0..R_5 exact equality and R_6 (specifically m_6) exact separation.
  2. Exact fraction-free Bareiss integer Jacobian determinants det(DG_0(X_0)) and
     det(DG_0(X_0 P)) for u in {1, 2, 3, 4, 5, 6, 7, 8}:
     confirms |det DG_0(X_0)| = |det DG_0(X_0 P)| = 2^(2u), exact sign ratio
     (-1)^(u * floor((u+1)/2)), and nonvanishing det(DG_0(10 X_0 + 1 1^T)).
  3. High-precision (64-digit Decimal working precision, 1e-48 target / 1e-45 residual checks)
     strictly-positive continuation from b = h_3 = 0 to strictly positive b = h_3 > 0
     for u in {7, 8, 10, 12}, validated directly through full M(H)^0..M(H)^6 boundary
     moments (reporting residual, R_6 separation, distinctness, positivity margin, and
     Jacobian conditioning).
  4. Live tamper tests rejecting forged witnesses (cannot be bypassed by `-O`).
  5. Exports / checks parity against `data/all_u_k5_verification_v3.json`.
"""

from __future__ import annotations

import ast
from decimal import Decimal, localcontext
import json
from pathlib import Path
import sys
from typing import Any, Dict, List, Sequence, Tuple


WORK_PREC = 64
TARGET_TOL = Decimal("1e-48")


def require(cond: bool, msg: str) -> None:
    """Unconditional check that cannot be stripped by `python3 -O`."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# =============================================================================
# 1. Exact Arbitrary-Precision Integer Forward Moments M(H)^0..M(H)^K
# =============================================================================


def build_M_int(H: Sequence[Sequence[int]]) -> List[List[int]]:
    u = len(H)
    L = len(H[0])
    s = u + 1
    d = s + u + L
    M = [[0] * d for _ in range(d)]
    for i in range(u):
        M[i][s + i] = 1
        M[s + i][i] = 1
    M[u][s + u] = 1
    M[s + u][u] = 1
    for j in range(L - 1):
        M[s + u + j][s + u + j + 1] = 1
        M[s + u + j + 1][s + u + j] = 1
    for i in range(u):
        for j in range(L):
            val = H[i][j]
            M[s + i][s + u + j] = val
            M[s + u + j][s + i] = val
    return M


def observe_exact_int(H: Sequence[Sequence[int]], K: int) -> List[List[List[int]]]:
    """Direct exact integer matrix-power evaluation R_k = P M(H)^k P^T for k = 0..K."""
    u = len(H)
    L = len(H[0])
    s = u + 1
    M = build_M_int(H)
    d = len(M)
    # Build adjacency list of nonzero entries of M for exact fast multiplication
    nz_rows: List[List[Tuple[int, int]]] = [
        [(c, M[r][c]) for c in range(d) if M[r][c] != 0] for r in range(d)
    ]
    V = [[1 if r == c else 0 for c in range(s)] for r in range(d)]
    out: List[List[List[int]]] = [[row[:] for row in V[:s]]]
    for _ in range(K):
        V_next = [[0] * s for _ in range(d)]
        for r in range(d):
            row_nz = nz_rows[r]
            dst = V_next[r]
            for c in range(s):
                acc = 0
                for t, mval in row_nz:
                    vt = V[t][c]
                    if vt != 0:
                        acc += mval * vt
                dst[c] = acc
        V = V_next
        out.append([row[:] for row in V[:s]])
    return out


def verify_reversal_pair_int(u: int, H1: List[List[int]], H2: List[List[int]]) -> Dict[str, Any]:
    """Verify exact R_0..R_5 equality and R_6 (m_6) separation directly on M(H)^0..M(H)^6."""
    L = u + 4
    require(len(H1) == u and len(H1[0]) == L, f"bad H1 shape at u={u}")
    require(len(H2) == u and len(H2[0]) == L, f"bad H2 shape at u={u}")
    require(H1 != H2, f"H1 and H2 must be distinct at u={u}")
    R1 = observe_exact_int(H1, 6)
    R2 = observe_exact_int(H2, 6)
    for k in range(6):
        require(R1[k] == R2[k], f"R_{k} mismatch at u={u}")
    m6_1 = [R1[6][i][u] for i in range(u)]
    m6_2 = [R2[6][i][u] for i in range(u)]
    m6_diff = [m6_1[i] - m6_2[i] for i in range(u)]
    require(any(v != 0 for v in m6_diff), f"m_6 failed to separate at u={u}")
    require(R1[6] != R2[6], f"R_6 failed to separate at u={u}")
    return {
        "u": u,
        "L": L,
        "ambient_dim": 3 * u + 5,
        "R0_to_R5_exact_match": True,
        "R6_separated": True,
        "m6_diff_entry0": str(m6_diff[0]),
        "R6_00_H1": str(R1[6][0][0]),
        "R6_00_H2": str(R2[6][0][0]),
    }


def make_reversal_collision_pair_int(u: int, scale: int = 10) -> Tuple[List[List[int]], List[List[int]]]:
    """Construct strictly positive tail pair X1 = scale*X0 + 1*1^T, X2 = X1 P with h_1, h_2 > 0, h_3 = 0."""
    n = u + 1
    h1 = [1 + (i % 3) for i in range(u)]
    h2 = [1 + ((i + 1) % 3) for i in range(u)]
    X1 = [[(scale if i == j else 0) + 1 for j in range(n)] for i in range(u)]
    X2 = [row[::-1] for row in X1]
    H1 = [[h1[i], h2[i], 0] + X1[i] for i in range(u)]
    H2 = [[h1[i], h2[i], 0] + X2[i] for i in range(u)]
    return H1, H2


# =============================================================================
# 2. Exact Fraction-Free Bareiss Integer Jacobian Determinant for DG_0
# =============================================================================


def bareiss_det_int(mat: Sequence[Sequence[int]]) -> int:
    """Exact fraction-free Bareiss integer determinant (arbitrary-precision Python int)."""
    n = len(mat)
    require(n > 0 and all(len(row) == n for row in mat), "Bareiss requires non-empty square matrix")
    A = [list(row) for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap_r = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
            if swap_r is None:
                return 0
            A[k], A[swap_r] = A[swap_r], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            row_i = A[i]
            row_k = A[k]
            for j in range(k + 1, n):
                num = row_i[j] * piv - aik * row_k[j]
                if num % prev_pivot != 0:
                    raise RuntimeError("Bareiss exact divisibility violated")
                row_i[j] = num // prev_pivot
            row_i[k] = 0
        prev_pivot = piv
    return sign * A[n - 1][n - 1]


def build_DG0_matrix_int(X: Sequence[Sequence[int]]) -> List[List[int]]:
    """Build exact integer u(u+1) x u(u+1) Jacobian matrix DG_0(X).

    Conventions (identical to Theorem 6.4):
      - Columns: row-major entries X_{i,j} for i=0..u-1, j=0..u.
      - Rows: upper-triangular (a, b) with 0 <= a <= b < u of A_5 = X X^T,
        followed by upper-triangular (a, b) of B_5 = X T_{u+1} X^T.
    """
    u = len(X)
    n = u + 1
    n_vars = u * n
    # XT = X * T_{u+1}
    XT = [
        [(X[r][j - 1] if j > 0 else 0) + (X[r][j + 1] if j + 1 < n else 0) for j in range(n)]
        for r in range(u)
    ]
    rows: List[List[int]] = []
    for a in range(u):
        for b in range(a, u):
            g = [0] * n_vars
            for j in range(n):
                g[a * n + j] += X[b][j]
                g[b * n + j] += X[a][j]
            rows.append(g)
    for a in range(u):
        for b in range(a, u):
            g = [0] * n_vars
            for j in range(n):
                g[a * n + j] += XT[b][j]
                g[b * n + j] += XT[a][j]
            rows.append(g)
    return rows


def verify_jacobian_det_int(u: int, expected_abs_override: int | None = None) -> Dict[str, Any]:
    n = u + 1
    X0 = [[1 if i == j else 0 for j in range(n)] for i in range(u)]
    X0P = [row[::-1] for row in X0]
    Xeps10 = [[(10 if i == j else 0) + 1 for j in range(n)] for i in range(u)]

    det_X0 = bareiss_det_int(build_DG0_matrix_int(X0))
    det_X0P = bareiss_det_int(build_DG0_matrix_int(X0P))
    det_Xeps10 = bareiss_det_int(build_DG0_matrix_int(Xeps10))

    expected_abs = (1 << (2 * u)) if expected_abs_override is None else expected_abs_override
    expected_sign = -1 if ((u * ((u + 1) // 2)) % 2 == 1) else 1

    require(abs(det_X0) == expected_abs, f"u={u}: |det DG0(X0)|={abs(det_X0)} != {expected_abs}")
    require(abs(det_X0P) == expected_abs, f"u={u}: |det DG0(X0P)|={abs(det_X0P)} != {expected_abs}")
    require(det_X0P == expected_sign * det_X0, f"u={u}: sign ratio mismatch")
    require(det_Xeps10 != 0, f"u={u}: det DG0(10 X0 + 1 1^T) vanished unexpectedly")

    return {
        "u": u,
        "tail_dim": u * n,
        "det_DG0_X0": str(det_X0),
        "det_DG0_X0P": str(det_X0P),
        "expected_abs_2_pow_2u": str(1 << (2 * u)),
        "expected_sign_ratio": expected_sign,
        "det_DG0_10X0_plus_ones_nonzero": True,
        "det_DG0_10X0_plus_ones_bit_length": abs(det_Xeps10).bit_length(),
    }


# =============================================================================
# 3. 64-Digit Decimal Strictly-Positive Continuation (b = 0 -> b > 0)
#    and Direct Full M(H)^0..M(H)^6 Verification
# =============================================================================


def eval_Gb_dec(b: Sequence[Decimal], X: Sequence[Sequence[Decimal]]) -> List[Decimal]:
    """Evaluate vech(X X^T), vech(X T_{u+1} X^T + b x_0^T + x_0 b^T) in exact Decimal."""
    u = len(X)
    n = u + 1
    XT = [
        [
            (X[r][j - 1] if j > 0 else Decimal(0)) + (X[r][j + 1] if j + 1 < n else Decimal(0))
            for j in range(n)
        ]
        for r in range(u)
    ]
    out: List[Decimal] = []
    for a in range(u):
        for c in range(a, u):
            acc = Decimal(0)
            Xa, Xc = X[a], X[c]
            for j in range(n):
                acc += Xa[j] * Xc[j]
            out.append(acc)
    for a in range(u):
        for c in range(a, u):
            acc = b[a] * X[c][0] + X[a][0] * b[c]
            XTa, Xc = XT[a], X[c]
            for j in range(n):
                acc += XTa[j] * Xc[j]
            out.append(acc)
    return out


def build_DGb_dec(b: Sequence[Decimal], X: Sequence[Sequence[Decimal]]) -> List[List[Decimal]]:
    """Build exact Decimal Jacobian D_X G_b(X)."""
    u = len(X)
    n = u + 1
    n_vars = u * n
    XT = [
        [
            (X[r][j - 1] if j > 0 else Decimal(0)) + (X[r][j + 1] if j + 1 < n else Decimal(0))
            for j in range(n)
        ]
        for r in range(u)
    ]
    rows: List[List[Decimal]] = []
    zero = Decimal(0)
    for a in range(u):
        for c in range(a, u):
            g = [zero] * n_vars
            for j in range(n):
                g[a * n + j] += X[c][j]
                g[c * n + j] += X[a][j]
            rows.append(g)
    for a in range(u):
        for c in range(a, u):
            g = [zero] * n_vars
            for j in range(n):
                g[a * n + j] += XT[c][j]
                g[c * n + j] += XT[a][j]
            g[c * n + 0] += b[a]
            g[a * n + 0] += b[c]
            rows.append(g)
    return rows


def solve_linear_dec(A_in: Sequence[Sequence[Decimal]], rhs_in: Sequence[Decimal]) -> Tuple[List[Decimal], Decimal, Decimal]:
    """Partial-pivoting Gaussian elimination in high-precision Decimal.

    Returns (solution, min_abs_pivot, max_abs_pivot).
    """
    n = len(rhs_in)
    A = [list(row) for row in A_in]
    y = list(rhs_in)
    min_piv: Decimal | None = None
    max_piv = Decimal(0)
    for k in range(n):
        piv_r = k
        piv_abs = abs(A[k][k])
        for r in range(k + 1, n):
            cand = abs(A[r][k])
            if cand > piv_abs:
                piv_abs = cand
                piv_r = r
        require(piv_abs > Decimal("1e-40"), f"Near-singular Jacobian pivot {piv_abs} at step {k}")
        if min_piv is None or piv_abs < min_piv:
            min_piv = piv_abs
        if piv_abs > max_piv:
            max_piv = piv_abs
        if piv_r != k:
            A[k], A[piv_r] = A[piv_r], A[k]
            y[k], y[piv_r] = y[piv_r], y[k]
        piv = A[k][k]
        row_k = A[k]
        yk = y[k]
        for i in range(k + 1, n):
            aik = A[i][k]
            if aik == 0:
                continue
            fac = aik / piv
            row_i = A[i]
            for j in range(k + 1, n):
                row_i[j] -= fac * row_k[j]
            row_i[k] = Decimal(0)
            y[i] -= fac * yk
    x = [Decimal(0)] * n
    for i in range(n - 1, -1, -1):
        acc = y[i]
        row_i = A[i]
        for j in range(i + 1, n):
            acc -= row_i[j] * x[j]
        x[i] = acc / row_i[i]
    require(min_piv is not None, "Empty matrix in solve_linear_dec")
    return x, min_piv, max_piv  # type: ignore[return-value]


def observe_dec(H: Sequence[Sequence[Decimal]], K: int) -> List[List[List[Decimal]]]:
    """Direct high-precision Decimal matrix-power evaluation R_k = P M(H)^k P^T for k = 0..K."""
    u = len(H)
    L = len(H[0])
    s = u + 1
    d = s + u + L
    zero = Decimal(0)
    one = Decimal(1)
    nz_rows: List[List[Tuple[int, Decimal]]] = [[] for _ in range(d)]
    for i in range(u):
        nz_rows[i].append((s + i, one))
        nz_rows[s + i].append((i, one))
    nz_rows[u].append((s + u, one))
    nz_rows[s + u].append((u, one))
    for j in range(L - 1):
        nz_rows[s + u + j].append((s + u + j + 1, one))
        nz_rows[s + u + j + 1].append((s + u + j, one))
    for i in range(u):
        for j in range(L):
            val = H[i][j]
            if val != 0:
                nz_rows[s + i].append((s + u + j, val))
                nz_rows[s + u + j].append((s + i, val))
    V = [[one if r == c else zero for c in range(s)] for r in range(d)]
    out: List[List[List[Decimal]]] = [[row[:] for row in V[:s]]]
    for _ in range(K):
        V_next = [[zero] * s for _ in range(d)]
        for r in range(d):
            row_nz = nz_rows[r]
            dst = V_next[r]
            for c in range(s):
                acc = zero
                for t, mval in row_nz:
                    vt = V[t][c]
                    if vt != 0:
                        acc += mval * vt
                dst[c] = acc
        V = V_next
        out.append([row[:] for row in V[:s]])
    return out


def verify_positive_continuation_dec(
    u: int,
    *,
    eps_str: str = "0.1",
    b_scale_str: str = "0.01",
    tamper_H2_delta: Decimal | None = None,
) -> Dict[str, Any]:
    """Continue (b=0, X_eps) and (b=0, X_eps P) to strictly positive b > 0 in 64-digit Decimal,
    then validate directly through full M(H)^0..M(H)^6 boundary moments."""
    with localcontext() as ctx:
        ctx.prec = WORK_PREC
        n = u + 1
        eps = Decimal(eps_str)
        b_scale = Decimal(b_scale_str)
        h1 = [Decimal(1 + (i % 3)) for i in range(u)]
        h2 = [Decimal(1 + ((i + 1) % 3)) for i in range(u)]
        b = [b_scale * (Decimal(10 + (i % 3)) / Decimal(10)) for i in range(u)]

        X1 = [[(Decimal(1) if i == j else Decimal(0)) + eps for j in range(n)] for i in range(u)]
        X2 = [row[::-1] for row in X1]

        # Fix H1 = [h1, h2, b | X1] (strictly positive!), solve G_b(X2) = G_b(X1) near X_eps P
        target = eval_Gb_dec(b, X1)
        newton_iters = 0
        min_piv2 = Decimal(0)
        max_piv2 = Decimal(0)
        for it in range(1, 15):
            newton_iters = it
            cur = eval_Gb_dec(b, X2)
            res = [cur[idx] - target[idx] for idx in range(len(target))]
            res_inf = max(abs(v) for v in res)
            J2 = build_DGb_dec(b, X2)
            step, min_piv2, max_piv2 = solve_linear_dec(J2, res)
            for i in range(u):
                for j in range(n):
                    X2[i][j] -= step[i * n + j]
            if res_inf < TARGET_TOL and max(abs(v) for v in step) < TARGET_TOL:
                break

        # Evaluate Jacobian conditioning at H1 too (dummy rhs = e_0)
        J1 = build_DGb_dec(b, X1)
        _, min_piv1, max_piv1 = solve_linear_dec(J1, [Decimal(1)] + [Decimal(0)] * (u * n - 1))

        if tamper_H2_delta is not None:
            X2[0][0] += tamper_H2_delta

        H1 = [[h1[i], h2[i], b[i]] + X1[i] for i in range(u)]
        H2 = [[h1[i], h2[i], b[i]] + X2[i] for i in range(u)]

        min_H1 = min(v for row in H1 for v in row)
        min_H2 = min(v for row in H2 for v in row)
        min_tail_H2 = min(v for row in X2 for v in row)
        require(min_H1 > 0, f"u={u}: H1 not strictly positive (min={min_H1})")
        require(min_H2 > 0, f"u={u}: H2 not strictly positive (min={min_H2})")
        require(min_tail_H2 > 0, f"u={u}: X2 tail not strictly positive (min={min_tail_H2})")

        diff_inf = max(abs(H1[i][j] - H2[i][j]) for i in range(u) for j in range(u + 4))
        diff_fro_sq = sum((H1[i][j] - H2[i][j]) ** 2 for i in range(u) for j in range(u + 4))
        diff_fro = diff_fro_sq.sqrt()
        require(diff_inf > Decimal("0.5"), f"u={u}: H1 and H2 collapsed (diff_inf={diff_inf})")

        # Full direct M(H)^0..M(H)^6 moment validation!
        R1 = observe_dec(H1, 6)
        R2 = observe_dec(H2, 6)

        max_abs_R05 = Decimal(0)
        max_rel_R05 = Decimal(0)
        for k in range(6):
            blk_diff = max(abs(R1[k][r][c] - R2[k][r][c]) for r in range(u + 1) for c in range(u + 1))
            blk_norm = max(abs(R1[k][r][c]) for r in range(u + 1) for c in range(u + 1))
            if blk_diff > max_abs_R05:
                max_abs_R05 = blk_diff
            rel = blk_diff / blk_norm if blk_norm > 0 else blk_diff
            if rel > max_rel_R05:
                max_rel_R05 = rel

        require(max_abs_R05 < Decimal("1e-45"), f"u={u}: R_0..R_5 residual too large ({max_abs_R05})")
        require(max_rel_R05 < Decimal("1e-47"), f"u={u}: relative R_0..R_5 residual too large ({max_rel_R05})")

        m6_diff_inf = max(abs(R1[6][i][u] - R2[6][i][u]) for i in range(u))
        R6_diff_inf = max(abs(R1[6][r][c] - R2[6][r][c]) for r in range(u + 1) for c in range(u + 1))
        require(m6_diff_inf > Decimal("0.5"), f"u={u}: m_6 failed to separate ({m6_diff_inf})")

        return {
            "u": u,
            "L": u + 4,
            "ambient_dim": 3 * u + 5,
            "working_decimal_digits": WORK_PREC,
            "eps": eps_str,
            "b_scale": b_scale_str,
            "newton_iters": newton_iters,
            "strictly_positive_both": True,
            "min_entry_H1": f"{min_H1:.6e}",
            "min_entry_H2": f"{min_H2:.6e}",
            "min_tail_entry_H2": f"{min_tail_H2:.6e}",
            "H_diff_inf": f"{diff_inf:.12e}",
            "H_diff_fro": f"{diff_fro:.12e}",
            "max_abs_R0_to_R5_residual": f"{max_abs_R05:.4e}",
            "max_rel_R0_to_R5_residual": f"{max_rel_R05:.4e}",
            "m6_separation_inf": f"{m6_diff_inf:.12e}",
            "R6_separation_inf": f"{R6_diff_inf:.12e}",
            "DGb_H1_pivot_ratio": f"{(max_piv1 / min_piv1):.6e}",
            "DGb_H2_pivot_ratio": f"{(max_piv2 / min_piv2):.6e}",
            "DGb_H1_min_pivot": f"{min_piv1:.6e}",
            "DGb_H2_min_pivot": f"{min_piv2:.6e}",
        }


# =============================================================================
# 4. Live Tamper Tests & Self-Hygiene AST Check (Cannot Be Stripped by `-O`)
# =============================================================================


def run_tamper_tests() -> Dict[str, Any]:
    """Confirm that forged witnesses are unconditionally rejected even under `python3 -O`."""
    # AST hygiene check: verify zero `assert` statements and zero `float` calls in this script
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    require(len(assert_nodes) == 0, f"Found {len(assert_nodes)} assert statements in verifier")
    float_calls = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    ]
    require(len(float_calls) == 0, f"Found {len(float_calls)} float() calls in exact verifier")

    def expect_reject(label: str, fn: Any) -> None:
        try:
            fn()
        except RuntimeError:
            return
        raise RuntimeError(f"TAMPER TEST FAILED: '{label}' was NOT rejected!")

    # T1: Perturb an entry of H2 in exact integer reversal collision
    H1, H2 = make_reversal_collision_pair_int(4)
    H2_bad = [row[:] for row in H2]
    H2_bad[0][3] += 1
    expect_reject("perturbed_reversal_H2", lambda: verify_reversal_pair_int(4, H1, H2_bad))

    # T2: Identical pair H1 == H2 must be rejected
    expect_reject("identical_pair_H1_H1", lambda: verify_reversal_pair_int(4, H1, H1))

    # T3: Forged Bareiss determinant expectation must be rejected
    expect_reject("forged_bareiss_det", lambda: verify_jacobian_det_int(3, expected_abs_override=65))

    # T4: Perturbed Decimal continuation witness must fail R_0..R_5 check
    expect_reject(
        "perturbed_continuation_witness",
        lambda: verify_positive_continuation_dec(7, tamper_H2_delta=Decimal("1e-20")),
    )

    # T5: Non-positive entry in continuation witness must fail positivity check
    expect_reject(
        "nonpositive_continuation_witness",
        lambda: verify_positive_continuation_dec(7, tamper_H2_delta=Decimal("-10")),
    )

    return {
        "zero_assert_ast_verified": True,
        "zero_float_calls_ast_verified": True,
        "tamper_tests_rejected": 5,
        "optimization_level_active": sys.flags.optimize,
        "isolated_mode_active": sys.flags.isolated,
    }


def main() -> None:
    write_json = "--write-certificate" in sys.argv

    reversal_us = [2, 3, 4, 5, 6, 7, 8, 10, 12, 16]
    reversal_results = []
    for u in reversal_us:
        H1, H2 = make_reversal_collision_pair_int(u)
        reversal_results.append(verify_reversal_pair_int(u, H1, H2))

    bareiss_us = [1, 2, 3, 4, 5, 6, 7, 8]
    bareiss_results = [verify_jacobian_det_int(u) for u in bareiss_us]

    cont_us = [7, 8, 10, 12]
    cont_results = [verify_positive_continuation_dec(u) for u in cont_us]

    tamper_summary = run_tamper_tests()

    payload = {
        "schema": "shared_axis_all_u_k5_verification_v3",
        "exact_arithmetic_mode": "pure_python_stdlib_int_and_64digit_Decimal_zero_float_zero_assert",
        "reversal_b0_full_M_power_checks": reversal_results,
        "exact_bareiss_DG0_determinants": bareiss_results,
        "positive_cone_b_gt_0_continuations": cont_results,
        "tamper_and_hygiene_audit": {
            "zero_assert_ast_verified": tamper_summary["zero_assert_ast_verified"],
            "zero_float_calls_ast_verified": tamper_summary["zero_float_calls_ast_verified"],
            "tamper_tests_rejected": tamper_summary["tamper_tests_rejected"],
        },
    }

    out_path = Path(__file__).resolve().parents[1] / "data" / "all_u_k5_verification_v3.json"
    serialized = json.dumps(payload, indent=2) + "\n"
    if write_json:
        out_path.write_text(serialized, encoding="utf-8")
    elif out_path.is_file():
        saved = out_path.read_text(encoding="utf-8")
        require(saved == serialized, f"Certificate mismatch against bundled {out_path.name}")

    print("[PASS] 1. Exact M(H)^0..M(H)^6 reversal collisions verified for u in " + str(reversal_us))
    print("[PASS] 2. Exact Bareiss |det DG_0(X_0)| = |det DG_0(X_0 P)| = 2^(2u) verified for u in " + str(bareiss_us))
    for row in bareiss_results:
        print(f"       u={row['u']} ({row['tail_dim']}x{row['tail_dim']}): det(X0)={row['det_DG0_X0']} | det(X0P)={row['det_DG0_X0P']}")
    print("[PASS] 3. 64-digit Decimal strictly-positive continuations (b > 0) verified via full M(H)^0..M(H)^6:")
    for row in cont_results:
        print(
            f"       u={row['u']} (d={row['ambient_dim']}): iters={row['newton_iters']} "
            f"min(H1,H2)=({row['min_entry_H1']},{row['min_entry_H2']}) "
            f"max_R0..5_err={row['max_abs_R0_to_R5_residual']} "
            f"m6_sep={row['m6_separation_inf']} "
            f"piv_ratio(H1,H2)=({row['DGb_H1_pivot_ratio']},{row['DGb_H2_pivot_ratio']})"
        )
    print(
        f"[PASS] 4. All {tamper_summary['tamper_tests_rejected']} live tamper tests rejected "
        f"(zero assert, zero float, -O tamper-resistant)"
    )
    print("ALL ALL-U K=5 VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
