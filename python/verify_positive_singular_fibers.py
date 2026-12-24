#!/usr/bin/env python3
"""Pure-stdlib exact arithmetic verifier for:
  1. Positive-dimensional strictly positive depth-five singular fibers (all u >= 2),
     both directly from the ambient operator M(H) (R_0..R_5) and from reduced F_5.
  2. Explicit all-u strictly positive integer pairs H_A != H_B on the rank-1 fiber,
     exact gradient minors (det = -4 at h_3 > 0; det = +4 at h_3 = 0), explicit
     u = 2 algebraic curve checks, and rank-1 degeneracy verification.
  3. Exact rational full-column-rank DF_6(H) certificates for the unbalanced fat-tail
     geometries (2,7), (2,8), (3,8), (3,9) referenced in Section 10.1.
  4. Live tamper tests verifying corrupted witnesses are unconditionally rejected.

Pure Python standard library only: zero third-party imports, zero `float`, zero `assert`
(so `python3 -I` and `python3 -IO` execute identically).
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any, Dict, List, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def build_M(H: List[List[Fraction]]) -> List[List[Fraction]]:
    u, L = len(H), len(H[0])
    s = u + 1
    d = s + u + L
    M = [[Fraction(0)] * d for _ in range(d)]
    for i in range(u):
        M[i][s + i] = Fraction(1)
        M[s + i][i] = Fraction(1)
    M[u][s + u] = Fraction(1)
    M[s + u][u] = Fraction(1)
    for i in range(u):
        for j in range(L):
            M[s + i][s + u + j] = H[i][j]
            M[s + u + j][s + i] = H[i][j]
    for j in range(L - 1):
        M[s + u + j][s + u + j + 1] = Fraction(1)
        M[s + u + j + 1][s + u + j] = Fraction(1)
    return M


def mat_mul(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    m, k, n = len(A), len(A[0]), len(B[0])
    out = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        rowA = A[i]
        rowO = out[i]
        for r in range(k):
            a = rowA[r]
            if a:
                rowB = B[r]
                for j in range(n):
                    b = rowB[j]
                    if b:
                        rowO[j] += a * b
    return out


def boundary_moments(H: List[List[Fraction]], K: int) -> List[List[List[Fraction]]]:
    u = len(H)
    s = u + 1
    M = build_M(H)
    d = len(M)
    # V_k = M^k P^T (d x s)
    V: List[List[List[Fraction]]] = [[[Fraction(1 if r == c else 0) for c in range(s)] for r in range(d)]]
    max_half = (K + 1) // 2
    for _ in range(max_half):
        V.append(mat_mul(M, V[-1]))
    Rs: List[List[List[Fraction]]] = []
    for k in range(K + 1):
        a = k // 2
        b = k - a
        Va, Vb = V[a], V[b]
        Rk = [[sum(Va[r][i] * Vb[r][j] for r in range(d)) for j in range(s)] for i in range(s)]
        Rs.append(Rk)
    return Rs


def reduced_F5(H: List[List[Fraction]]) -> Tuple[List[Fraction], List[Fraction], List[Fraction], List[List[Fraction]], List[List[Fraction]]]:
    u, L = len(H), len(H[0])
    require(L == u + 4, f"Expected balanced L = u + 4, got ({u},{L})")
    h1 = [H[i][0] for i in range(u)]
    h2 = [H[i][1] for i in range(u)]
    h3 = [H[i][2] for i in range(u)]
    X = [H[i][3:] for i in range(u)]
    A5 = [[sum(X[i][k] * X[j][k] for k in range(u + 1)) for j in range(u)] for i in range(u)]
    B5 = [[Fraction(0)] * u for _ in range(u)]
    for i in range(u):
        for j in range(u):
            val = Fraction(0)
            for k in range(u):
                val += X[i][k] * X[j][k + 1] + X[i][k + 1] * X[j][k]
            val += h3[i] * X[j][0] + X[i][0] * h3[j]
            B5[i][j] = val
    return h1, h2, h3, A5, B5


def rank1_H(u: int, x: List[Fraction], h3_scale: Fraction = Fraction(1), prefix_scale: Fraction = Fraction(1)) -> List[List[Fraction]]:
    require(len(x) == u + 1, "x must have length u + 1")
    return [[prefix_scale, prefix_scale, h3_scale] + list(x) for _ in range(u)]


def f_scalar(x: List[Fraction]) -> Fraction:
    return sum((xi * xi for xi in x), Fraction(0))


def g_scalar(x: List[Fraction], alpha: Fraction = Fraction(1)) -> Fraction:
    t_term = sum((2 * x[k] * x[k + 1] for k in range(len(x) - 1)), Fraction(0))
    return t_term + 2 * alpha * x[0]


def rank_exact_fraction(M: List[List[Fraction]]) -> int:
    rows = [list(r) for r in M]
    m, n = len(rows), len(rows[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        for j in range(c, n):
            rows[r][j] /= pv
        for i in range(r + 1, m):
            fac = rows[i][c]
            if fac != 0:
                for j in range(c, n):
                    rows[i][j] -= fac * rows[r][j]
        r += 1
        if r == m:
            break
    return r


def check_positive_singular_fibers() -> Dict[str, Any]:
    dims = [2, 3, 4, 5, 6, 8]
    per_u: List[Dict[str, Any]] = []

    for u in dims:
        L = u + 4
        x0 = [Fraction(1)] * (u + 1)
        x_rat = [Fraction(7, 5)] + [Fraction(1)] * (u - 1) + [Fraction(1, 5)]
        # Scaled integer pair: 5*H(x0) vs 5*H(x_rat)
        x0_int = [Fraction(5)] * (u + 1)
        x_int = [Fraction(7)] + [Fraction(5)] * (u - 1) + [Fraction(1)]

        H0 = rank1_H(u, x0)
        H_rat = rank1_H(u, x_rat)
        H0_int = rank1_H(u, x0_int, h3_scale=Fraction(5), prefix_scale=Fraction(5))
        H1_int = rank1_H(u, x_int, h3_scale=Fraction(5), prefix_scale=Fraction(5))

        for mat in (H0, H_rat, H0_int, H1_int):
            require(all(v > 0 for row in mat for v in row), f"Positivity failed at u={u}")
        require(H0 != H_rat and H0_int != H1_int, f"Distinctness failed at u={u}")

        # 1. Verify reduced F_5 matches scalar formula (f(x), g(x)) c c^T
        for xvec, Hmat, alpha in ((x0, H0, Fraction(1)), (x_rat, H_rat, Fraction(1)), (x0_int, H0_int, Fraction(5)), (x_int, H1_int, Fraction(5))):
            h1, h2, h3, A5, B5 = reduced_F5(Hmat)
            fv = f_scalar(xvec)
            gv = g_scalar(xvec, alpha=alpha)
            require(all(A5[i][j] == fv for i in range(u) for j in range(u)), f"A5 reduction failed at u={u}")
            require(all(B5[i][j] == gv for i in range(u) for j in range(u)), f"B5 reduction failed at u={u}")
            require(rank_exact_fraction(A5) == 1, f"Expected rank(A5)=1 at u={u}")

        # 2. Direct ambient M(H)^0..M(H)^6 exact verification
        R_H0 = boundary_moments(H0, 6)
        R_Hrat = boundary_moments(H_rat, 6)
        require(R_H0[:6] == R_Hrat[:6], f"Ambient R_0..R_5 mismatch (rational pair) at u={u}")
        # Verify m_6 separates (entry [0, u] differs by x_rat[0] - x0[0] = 2/5)
        m6_diff = R_Hrat[6][0][u] - R_H0[6][0][u]
        require(m6_diff == Fraction(2, 5), f"Unexpected m_6 gap at u={u}: {m6_diff}")

        R_I0 = boundary_moments(H0_int, 6)
        R_I1 = boundary_moments(H1_int, 6)
        require(R_I0[:6] == R_I1[:6], f"Ambient R_0..R_5 mismatch (integer pair) at u={u}")
        m6_int_diff = R_I1[6][0][u] - R_I0[6][0][u]
        require(m6_int_diff == Fraction(2), f"Unexpected integer m_6 gap at u={u}: {m6_int_diff}")

        # 3. Verify exact gradients at x0 = 1_{u+1} via exact quadratic expansion:
        #    for quadratic q, q(x0 + e_k) - q(x0 - e_k) == 2 * partial_k q(x0) identically!
        grad_f: List[Fraction] = []
        grad_g: List[Fraction] = []
        grad_g0: List[Fraction] = []
        for k in range(u + 1):
            xp = [x0[j] + (Fraction(1) if j == k else Fraction(0)) for j in range(u + 1)]
            xm = [x0[j] - (Fraction(1) if j == k else Fraction(0)) for j in range(u + 1)]
            grad_f.append((f_scalar(xp) - f_scalar(xm)) / 2)
            grad_g.append((g_scalar(xp, Fraction(1)) - g_scalar(xm, Fraction(1))) / 2)
            grad_g0.append((g_scalar(xp, Fraction(0)) - g_scalar(xm, Fraction(0))) / 2)

        require(grad_f == [Fraction(2)] * (u + 1), f"grad f mismatch at u={u}: {grad_f}")
        require(grad_g == [Fraction(4)] * u + [Fraction(2)], f"grad g mismatch at u={u}: {grad_g}")
        require(grad_g0 == [Fraction(2)] + [Fraction(4)] * (u - 1) + [Fraction(2)], f"grad g0 mismatch at u={u}: {grad_g0}")

        minor_h3_pos = grad_f[0] * grad_g[u] - grad_f[u] * grad_g[0]
        minor_h3_zero = grad_f[0] * grad_g0[1] - grad_f[1] * grad_g0[0]
        require(minor_h3_pos == Fraction(-4), f"Expected gradient minor -4 at u={u}, got {minor_h3_pos}")
        require(minor_h3_zero == Fraction(4), f"Expected h_3=0 gradient minor +4 at u={u}, got {minor_h3_zero}")

        # 4. Also check h_3 = 0 positive rational pair via ambient M(H)^0..M(H)^5:
        #    For h_3 = 0, x_0 = (1,...,1) has symmetric reversal x_rev = x_0, so use a nontrivial
        #    positive pair at u=2: x=(1,1,1) vs x=(3/5, 1, 7/5)? Wait: check exact rational partner for h_3=0!
        #    At h_3=0, reversing (x_1,...,x_{u+1}) preserves f and g_0; even better, (x_1, x_2, ..., x_{u+1})
        #    with x_1 = 2, x_{u+1} = 1 vs x_1 = 1, x_{u+1} = 2!
        x_h0_a = [Fraction(2)] + [Fraction(1)] * u
        x_h0_b = [Fraction(1)] * u + [Fraction(2)]
        H_h0_a = rank1_H(u, x_h0_a, h3_scale=Fraction(0))
        H_h0_b = rank1_H(u, x_h0_b, h3_scale=Fraction(0))
        require(boundary_moments(H_h0_a, 5) == boundary_moments(H_h0_b, 5), f"h_3=0 ambient R_0..R_5 mismatch at u={u}")

        per_u.append({
            "u": u,
            "L": L,
            "ambient_dim": 3 * u + 5,
            "local_submanifold_dim": u - 1,
            "f_x0": str(f_scalar(x0)),
            "g_x0": str(g_scalar(x0)),
            "grad_minor_h3_pos_cols_1_up1": int(minor_h3_pos),
            "grad_minor_h3_zero_cols_1_2": int(minor_h3_zero),
            "rational_pair_R0_to_R5_match": True,
            "integer_pair_5x_R0_to_R5_match": True,
            "integer_pair_m6_gap": int(m6_int_diff),
            "rank_A5": 1,
        })

    # 5. Exact rational points on the u=2 smooth curve x_2 = t, x_1^2 + t^2 + x_3^2 = 3, 2x_1 + 2x_1 t + 2 t x_3 = 6:
    #    Check exact rational points t = 1 -> (1,1,1) and (7/5, 1, 1/5); plus verify discriminant polynomial
    #    D(t) = 4 t^2 (-2 t^4 - 2 t^3 + 5 t^2 + 6 t - 6) > 0 strictly on [9/10, 11/10] (sampled exact rationals).
    u2_curve_samples = []
    for num_t in (90, 95, 100, 105, 110):
        tv = Fraction(num_t, 100)
        disc_inner = -2 * tv**4 - 2 * tv**3 + 5 * tv**2 + 6 * tv - 6
        require(disc_inner > 0, f"u=2 curve discriminant nonpositive at t={tv}: {disc_inner}")
        u2_curve_samples.append({"t": str(tv), "disc_inner_exact": str(disc_inner), "positive": True})

    # 6. Negative / tamper tests
    tamper_rejected = 0
    # T1: Perturb x_rat[-1] slightly -> R_0..R_5 MUST differ
    H_t1 = rank1_H(3, [Fraction(7, 5), Fraction(1), Fraction(1), Fraction(2, 5)])
    if boundary_moments(rank1_H(3, [Fraction(1)] * 4), 5) != boundary_moments(H_t1, 5):
        tamper_rejected += 1
    # T2: Perturb h_3 entry -> R_0..R_5 MUST differ
    H_t2 = rank1_H(3, [Fraction(7, 5), Fraction(1), Fraction(1), Fraction(1, 5)], h3_scale=Fraction(2))
    if boundary_moments(rank1_H(3, [Fraction(1)] * 4), 5) != boundary_moments(H_t2, 5):
        tamper_rejected += 1
    # T3: Check rank-1 integer pair fails det(A_5) != 0 (i.e. lies outside U_disc)
    _, _, _, A5_t3, _ = reduced_F5(rank1_H(4, [Fraction(1)] * 5))
    if rank_exact_fraction(A5_t3) < 4:
        tamper_rejected += 1
    # T4: Perturb m_6 check -> m_6 MUST NOT match on (x0, x_rat)
    if boundary_moments(rank1_H(2, [Fraction(1)] * 3), 6)[6] != boundary_moments(rank1_H(2, [Fraction(7, 5), Fraction(1), Fraction(1, 5)]), 6)[6]:
        tamper_rejected += 1
    require(tamper_rejected == 4, f"Expected 4/4 tamper rejections, got {tamper_rejected}")

    return {
        "per_dimension_certificates": per_u,
        "u2_curve_discriminant_samples": u2_curve_samples,
        "tamper_tests_rejected": tamper_rejected,
    }


def directional_DF6_col(H: List[List[Fraction]], i0: int, j0: int) -> List[Fraction]:
    """Exact first-order directional derivative d/dt|_{t=0} [vech(R_3),...,vech(R_6)] at H along E_{i0,j0}."""
    u, L = len(H), len(H[0])
    s = u + 1
    M = build_M(H)
    d = len(M)
    # Build dM = dM/dH_{i0,j0} (only two symmetric entries!)
    r_u = s + i0
    r_w = s + u + j0

    def mul_M(X: List[List[Fraction]]) -> List[List[Fraction]]:
        return mat_mul(M, X)

    def mul_dM(X: List[List[Fraction]]) -> List[List[Fraction]]:
        cols = len(X[0])
        out = [[Fraction(0)] * cols for _ in range(d)]
        out[r_u] = list(X[r_w])
        out[r_w] = list(X[r_u])
        return out

    # V_k = M^k P^T, dV_k = d(M^k P^T) for k = 0..3
    V = [[[Fraction(1 if r == c else 0) for c in range(s)] for r in range(d)]]
    dV = [[[Fraction(0)] * s for _ in range(d)]]
    for _ in range(3):
        V.append(mul_M(V[-1]))
        # d(M V_k) = dM V_k + M dV_k
        t1 = mul_dM(V[-2])
        t2 = mul_M(dV[-1])
        dV.append([[t1[r][c] + t2[r][c] for c in range(s)] for r in range(d)])

    # For k = 3,4,5,6: R_k = V_a^T V_b => dR_k = dV_a^T V_b + V_a^T dV_b
    col: List[Fraction] = []
    for k in (3, 4, 5, 6):
        a = k // 2
        b = k - a
        Va, Vb, dVa, dVb = V[a], V[b], dV[a], dV[b]
        for p in range(s):
            for q in range(p, s):
                val = sum(dVa[r][p] * Vb[r][q] + Va[r][p] * dVb[r][q] for r in range(d))
                col.append(val)
    return col


def check_unbalanced_local_identifiability() -> List[Dict[str, Any]]:
    """Exact rational full-column-rank DF_6(H) certificates for (2,7), (2,8), (3,8), (3,9)."""
    cases = [(2, 7), (2, 8), (3, 8), (3, 9)]
    certs: List[Dict[str, Any]] = []
    for u, L in cases:
        # Deterministic integer witness H_{i,j} = (i + 1) + (j + 1)^2 mod 11 - 5 (shifted slightly if needed)
        H = [[Fraction(((3 * i + 5) * (j + 2) + (j + 1) ** 2 + 2 * i * i) % 13 - 6) for j in range(L)] for i in range(u)]
        # Make strictly positive by adding 7 so witness is even in Z_{>0}^{u x L}
        H = [[v + Fraction(7) for v in row] for row in H]
        cols = []
        for i in range(u):
            for j in range(L):
                cols.append(directional_DF6_col(H, i, j))
        nrows = len(cols[0])
        ncols = len(cols)
        J = [[cols[c][r] for c in range(ncols)] for r in range(nrows)]
        rk = rank_exact_fraction(J)
        require(rk == u * L, f"DF_6 rank drop at ({u},{L}): {rk} < {u*L}")
        certs.append({
            "u": u,
            "L": L,
            "num_unknowns": u * L,
            "num_K6_eqs_vech_R3_to_R6": nrows,
            "exact_rational_rank_DF6": rk,
            "full_column_rank": True,
            "witness_H_positive_int": [[int(v) for v in row] for row in H],
        })
    return certs


def main() -> None:
    write_mode = "--write" in sys.argv
    root = Path(__file__).resolve().parents[1]
    out_path = root / "data" / "positive_singular_fibers_v4_1.json"

    res = {
        "schema": "positive_singular_fibers_v4_1",
        "positive_singular_fibers": check_positive_singular_fibers(),
        "unbalanced_K6_local_identifiability_exact": check_unbalanced_local_identifiability(),
    }

    encoded = json.dumps(res, indent=2, sort_keys=True) + "\n"
    if write_mode:
        out_path.write_text(encoded, encoding="utf-8")
        print(f"Wrote {out_path.relative_to(root)} ({len(encoded):,} bytes)")
    elif out_path.is_file():
        saved = out_path.read_text(encoding="utf-8")
        require(saved == encoded, f"Mismatch vs saved JSON {out_path}")

    print(
        "[PASS] verify_positive_singular_fibers.py: 6/6 dimensions u in {2,3,4,5,6,8} "
        "exact ambient+reduced rank-1 (u-1)-dim positive fiber certificates (grad minor = -4, "
        "h3=0 minor = +4, 4/4 tamper rejections) + 4/4 exact rational full-rank DF_6 "
        "certificates for (2,7),(2,8),(3,8),(3,9)."
    )


if __name__ == "__main__":
    main()
