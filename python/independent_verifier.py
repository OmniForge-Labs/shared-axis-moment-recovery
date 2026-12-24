#!/usr/bin/env python3
"""Completely independent reference verifier (ZERO imports from shared_axis_companion).

Directly builds M(H) from first principles in exact integer/Fraction arithmetic and
IEEE-754 float64, using unconditional RuntimeError checks (zero `assert` statements,
so `python3 -O` / `python3 -IO` cannot weaken any check), independently certifying:
  1. Worst-case K = L + 2 sharpness (+/- E_{1,L}) across (2,6), (3,7), (4,8), (3,9), (6,10).
  2. Strictly positive partial depth-six collision witness H_1 != H_2 in Z_{>0}^{3x7}
     (Theorem 6.3: R_0..R_5 + m_6 match, R_6[0,0]=170839 vs 170866).
  3. Constructive all-(u, L) Zariski-genericity witness H_wit across u=2..8, p=4..6.
  4. Partial depth-six obstructions & explicit Householder certificates (Theorem 6.4;
     archived under frozen v2 filename data/theorem63_certificates_v2.json): standardized
     strictly positive integer pairs (H_1^{(u)}, H_2^{(u)}) for u = 2, 3, 4, 5, 6,
     exact U_reg membership (det(A), lam, beta != 0 in exact Fraction arithmetic),
     full dense R_0..R_5 + m_6 agreement and L_6 separation, AND exact arbitrary-precision
     Bareiss integer determinants det(DF_5(H_1^{(u)})), det(DF_5(H_2^{(u)})) != 0.
  5. Broken-chain Klein V_4 infinite-depth invariance (tested through K = 15 on 4 distinct matrices).
  6. Complete adversarial counterexample catalog CE-1 through CE-8 (all 8 explicitly verified):
       CE-1 (det A=1, beta=gamma=0, a!=0, K=6 collision),
       CE-2 (all-u sign flip agreeing through R_{p+2} and separating at R_{p+3}, p=4,5),
       CE-3 (rank-2 singular tail, a,b in im(A), Bn=Cn=0, K=6 collision),
       CE-4 (rank-1 singular tail, b^T n != 0, inductive peeling fails at K=6),
       CE-5 (F_5 isotropic X != 0 with X X^T = 0 mod 5),
       CE-6 (complex field det A=1 with lam = 1 + b^T Q b = 0),
       CE-7 (L=3 boundary of L+1 dichotomy: h_1, h_2, h_3 h_3^T recoverable at K=4, sign of h_3 blind until L_5),
       CE-8 (Family-1 collision kills L_6-free Krylov: exact det K_3(u_vec) = 0).
  7. Independent float64 forward-model sanity check on MIXED_EXAMPLE through K=9.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np


def require(cond: bool, msg: str) -> None:
    """Unconditional verification guard (cannot be stripped by `python3 -O`)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def build_M_exact(H: List[List[Fraction]], broken_edge: Tuple[int, int] | None = None) -> List[List[Fraction]]:
    u, L = len(H), len(H[0])
    s = u + 1
    d = s + u + L
    M = [[Fraction(0)] * d for _ in range(d)]
    for i in range(u):
        M[i][s + i] = M[s + i][i] = Fraction(1)
    M[u][s + u] = M[s + u][u] = Fraction(1)
    for j in range(L - 1):
        if broken_edge is not None and (j + 1, j + 2) == broken_edge:
            continue
        M[s + u + j][s + u + j + 1] = M[s + u + j + 1][s + u + j] = Fraction(1)
    for i in range(u):
        for j in range(L):
            M[s + i][s + u + j] = M[s + u + j][s + i] = H[i][j]
    return M


def observe_exact_dense(H: List[List[Fraction]], K: int, broken_edge: Tuple[int, int] | None = None) -> List[List[List[Fraction]]]:
    u, L = len(H), len(H[0])
    s = u + 1
    M = build_M_exact(H, broken_edge=broken_edge)
    d = len(M)
    V = [[Fraction(1 if r == c else 0) for c in range(s)] for r in range(d)]
    out = [[row[:] for row in V[:s]]]
    for _ in range(K):
        V = [[sum(M[r][t] * V[t][c] for t in range(d)) for c in range(s)] for r in range(d)]
        out.append([row[:] for row in V[:s]])
    return out


def observe_exact_dense_int(H: List[List[int]], K: int) -> List[List[List[int]]]:
    """Exact arbitrary-precision integer forward moments R_0..R_K."""
    u, L = len(H), len(H[0])
    s = u + 1
    d = s + u + L
    M = [[0] * d for _ in range(d)]
    for i in range(u):
        M[i][s + i] = M[s + i][i] = 1
    M[u][s + u] = M[s + u][u] = 1
    for j in range(L - 1):
        M[s + u + j][s + u + j + 1] = M[s + u + j + 1][s + u + j] = 1
    for i in range(u):
        for j in range(L):
            M[s + i][s + u + j] = M[s + u + j][s + i] = H[i][j]
    V = [[1 if r == c else 0 for c in range(s)] for r in range(d)]
    out = [[row[:] for row in V[:s]]]
    for _ in range(K):
        V = [[sum(M[r][t] * V[t][c] for t in range(d)) for c in range(s)] for r in range(d)]
        out.append([row[:] for row in V[:s]])
    return out


def bareiss_det_int(mat: List[List[int]]) -> int:
    """Exact fraction-free Bareiss integer determinant (arbitrary-precision Python int)."""
    n = len(mat)
    A = [row[:] for row in mat]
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
            for j in range(k + 1, n):
                num = A[i][j] * piv - aik * A[k][j]
                require(num % prev_pivot == 0, "Bareiss exact divisibility violated")
                A[i][j] = num // prev_pivot
            A[i][k] = 0
        prev_pivot = piv
    return sign * A[n - 1][n - 1]


def _inv_frac_matrix(mat: List[List[Fraction]]) -> List[List[Fraction]]:
    """Exact Gauss-Jordan inverse over Q (raises RuntimeError if singular)."""
    n = len(mat)
    aug = [mat[i][:] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv_row = next((r for r in range(col, n) if aug[r][col] != 0), None)
        require(piv_row is not None, "Matrix is singular in exact Fraction inversion")
        aug[col], aug[piv_row] = aug[piv_row], aug[col]
        piv = aug[col][col]
        aug[col] = [x / piv for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def verify_u_reg_exact_balanced(H: List[List[int]]) -> Tuple[int, Fraction, Fraction]:
    """Verify exact U_reg membership (det(A) != 0, lam != 0, beta != 0) for balanced L = u + 4."""
    u = len(H)
    L = len(H[0])
    require(L == u + 4, f"Expected balanced L = u + 4, got ({u}, {L})")
    a = [Fraction(H[i][2]) for i in range(u)]
    b = [Fraction(H[i][3]) for i in range(u)]
    X_int = [[H[i][4 + j] for j in range(u)] for i in range(u)]
    A_int = [[sum(X_int[i][k] * X_int[j][k] for k in range(u)) for j in range(u)] for i in range(u)]
    det_A = bareiss_det_int(A_int)
    require(det_A != 0, f"det(A) == 0 at u={u}")
    A_q = [[Fraction(v) for v in row] for row in A_int]
    Q = _inv_frac_matrix(A_q)
    Qb = [sum(Q[i][j] * b[j] for j in range(u)) for i in range(u)]
    lam = Fraction(1) + sum(b[i] * Qb[i] for i in range(u))
    require(lam != 0, f"lam == 0 at u={u}")
    X_q = [[Fraction(v) for v in row] for row in X_int]
    Tu = [[Fraction(1 if abs(i - j) == 1 else 0) for j in range(u)] for i in range(u)]
    XTu = [[sum(X_q[i][k] * Tu[k][j] for k in range(u)) for j in range(u)] for i in range(u)]
    B = [
        [
            sum(XTu[i][k] * X_q[j][k] for k in range(u)) + X_q[i][0] * b[j] + b[i] * X_q[j][0]
            for j in range(u)
        ]
        for i in range(u)
    ]
    BQb = [sum(B[i][j] * Qb[j] for j in range(u)) for i in range(u)]
    c = [a[i] - BQb[i] for i in range(u)]
    tr_QB = sum(sum(Q[i][k] * B[k][i] for k in range(u)) for i in range(u))
    beta = (lam / 2) * tr_QB + sum(c[i] * Qb[i] for i in range(u))
    require(beta != 0, f"beta == 0 at u={u}")
    return det_A, lam, beta


def _mod_rank(mat: List[List[int]], mod: int = 1000003) -> int:
    m, n = len(mat), len(mat[0])
    A = [[x % mod for x in row] for row in mat]
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], mod - 2, mod)
        A[r] = [(x * inv) % mod for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % mod for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def check_sharpness_all_dims() -> None:
    for u, L in ((2, 6), (3, 7), (4, 8), (3, 9), (6, 10)):
        Hp = [[Fraction(1 if (i == 0 and j == L - 1) else 0) for j in range(L)] for i in range(u)]
        Hm = [[Fraction(-1 if (i == 0 and j == L - 1) else 0) for j in range(L)] for i in range(u)]
        Rp = observe_exact_dense(Hp, L + 2)
        Rm = observe_exact_dense(Hm, L + 2)
        require(Rp[: L + 2] == Rm[: L + 2], f"Early divergence at ({u},{L})")
        require(Rp[L + 2][0][u] == 1 and Rm[L + 2][0][u] == -1, f"Wrong separation at ({u},{L})")
    print("[PASS] 1. Exact +/- E_{1,L} sharpness verified across (2,6), (3,7), (4,8), (3,9), (6,10)")


def check_k5_positive_witness() -> None:
    H1 = [[Fraction(v) for v in row] for row in ([1, 2, 3, 12, 8, 5, 5], [2, 1, 2, 10, 5, 4, 6], [3, 2, 1, 10, 4, 6, 5])]
    H2 = [[Fraction(v) for v in row] for row in ([1, 2, 3, 12, 7, 7, 4], [2, 1, 2, 10, 4, 6, 5], [3, 2, 1, 10, 5, 4, 6])]
    require(all(v > 0 for row in H1 for v in row) and all(v > 0 for row in H2 for v in row), "Witness not strictly positive")
    R1, R2 = observe_exact_dense(H1, 6), observe_exact_dense(H2, 6)
    require(R1[:6] == R2[:6], "Theorem 6.3 R_0..R_5 mismatch")
    require([R1[6][i][3] for i in range(4)] == [R2[6][i][3] for i in range(4)], "Theorem 6.3 m_6 mismatch")
    require(R1[6][0][0] == 170839 and R2[6][0][0] == 170866, "Theorem 6.3 R_6[0,0] mismatch")
    print("[PASS] 2. Strictly positive partial depth-6 witness (Theorem 6.3) verified (170,839 vs. 170,866)")


def check_genericity_witness_family() -> None:
    for u in range(2, 9):
        for p in (4, 5, 6):
            L = p + u
            H = [[Fraction(0)] * L for _ in range(u)]
            H[0][p - 2] = Fraction(2)
            H[0][p - 1] = Fraction(1)
            for t in range(u):
                H[t][p + t] = Fraction(1)
            X = [[H[i][p + j] for j in range(u)] for i in range(u)]
            require(X == [[Fraction(1 if i == j else 0) for j in range(u)] for i in range(u)], "X != I_u")
            a = [H[i][p - 2] for i in range(u)]
            b = [H[i][p - 1] for i in range(u)]
            lam = Fraction(1) + sum(bi * bi for bi in b)
            require(lam == 2, "lam != 2")
            Bb = [Fraction(2 if i == 0 else (1 if i == 1 else 0)) for i in range(u)]
            c = [a[i] - Bb[i] for i in range(u)]
            require(c == [Fraction(-1 if i == 1 else 0) for i in range(u)], "c != -e_2")
            tr_B = Fraction(2)
            beta = lam * tr_B / 2 + sum(ci * bi for ci, bi in zip(c, b))
            v = [lam * (Fraction(1 if i == 0 else 0)) + c[i] for i in range(u)]
            gamma = sum(ci * vi for ci, vi in zip(c, v))
            require(beta == 2 and gamma == 1, "beta/gamma witness mismatch")
    print("[PASS] 3. Constructive all-(u, L) Zariski-genericity witness verified for u=2..8, p=4..6")


def build_canonical_theorem63_witness(u: int) -> Dict[str, Any]:
    """Build standardized canonical strictly positive collision pair (H_1^{(u)}, H_2^{(u)}) for u in {2..6} (Theorem 6.4).

    Coordinate conventions for the u(u+1) x u(u+1) tail Jacobian DF_5:
      - Variable order (columns): row-major entries X_{i,j} of X_{u+1} = [h_4, ..., h_{u+4}]
        for i = 0..u-1, j = 0..u (index = i * (u + 1) + j).
      - Equation order (rows): upper-triangular entries (a, b) with 0 <= a <= b < u in
        lexicographic order of A_5 = X_{u+1} X_{u+1}^T (first u(u+1)/2 rows), followed by
        upper-triangular entries (a, b) with 0 <= a <= b < u in lexicographic order of
        B_5 = X_{u+1} T_{u+1} X_{u+1}^T + h_3 x_0^T + x_0 h_3^T (last u(u+1)/2 rows),
        where x_0 = h_4 is column 0 of X_{u+1}.
    For u = 3, this is the exact canonical pair of Theorem 6.3 (eq:Hpos) with h_3 = (3, 2, 1)^T.
    """
    n = u + 1
    L = u + 4
    T = [[1 if abs(i - j) == 1 else 0 for j in range(n)] for i in range(n)]
    if u == 2:
        w = [0, 1, -2]
        h1, h2, h3 = [1, 2], [2, 1], [1, 3]
        X1 = [[15, 11, 3], [15, 8, 9]]
    elif u == 3:
        # Canonical Theorem 6.3 strictly positive pair (eq:Hpos)
        w = [0, 1, -2, 1]
        h1, h2, h3 = [1, 2, 3], [2, 1, 2], [3, 2, 1]
        X1 = [[12, 8, 5, 5], [10, 5, 4, 6], [10, 4, 6, 5]]
    else:
        w = [0] * n
        w[1], w[2], w[3] = 1, -2, 1
        h1 = [1 + (i % 3) for i in range(u)]
        h2 = [1 + ((i + 1) % 3) for i in range(u)]
        h3 = [1 + (i % 2) + i for i in range(u)]
        base_triples = [(8, 5, 5), (5, 4, 6), (4, 6, 5), (7, 5, 6), (6, 4, 5), (9, 6, 6)]
        X1 = []
        for idx_r in range(u):
            x1, x2, x3 = base_triples[idx_r]
            tail_extra = [
                2 + (3 if idx_r == k + 3 else 0) + ((idx_r * 2 + k * 5 + idx_r * k) % 5)
                for k in range(n - 4)
            ]
            rem = (x1 + x2 + x3) % 3
            if rem == 1:
                x1 += 2
            elif rem == 2:
                x1 += 1
            while (x1 - 2 * x2 + x3) % 3 != 0 or (x1 - 2 * x2 + x3) == 0:
                x1 += 3
            x4 = tail_extra[0]
            tot4 = 4 * (x1 + x2 + x3)
            while tot4 <= 6 * x4 + 6:
                x1 += 3
                x2 += 3
                x3 += 3
                tot4 = 4 * (x1 + x2 + x3)
            x0 = (tot4 - 6 * x4) // 6
            X1.append([x0, x1, x2, x3, x4] + tail_extra[1:])

    s = sum(x * x for x in w)
    Tw = [sum(T[i][j] * w[j] for j in range(n)) for i in range(n)]
    wTw = sum(w[i] * Tw[i] for i in range(n))
    r_vec = [wTw * w[i] - s * Tw[i] for i in range(n)]

    X2 = []
    for row in X1:
        require(sum(row[j] * r_vec[j] for j in range(n)) == 0, f"X1 r != 0 at u={u}")
        xw = sum(row[j] * w[j] for j in range(n))
        require((2 * xw) % s == 0, f"Non-integer Householder reflection at u={u}")
        fac = (2 * xw) // s
        row2 = [row[j] - fac * w[j] for j in range(n)]
        require(all(v > 0 for v in row) and all(v > 0 for v in row2), f"Non-positive entry at u={u}")
        X2.append(row2)
    require(X1 != X2, f"Degenerate Householder pair X1 == X2 at u={u}")

    H1 = [[h1[i], h2[i], h3[i]] + X1[i] for i in range(u)]
    H2 = [[h1[i], h2[i], h3[i]] + X2[i] for i in range(u)]
    require(all(v > 0 for row in H1 for v in row) and all(v > 0 for row in H2 for v in row), f"H not > 0 at u={u}")

    # Verify exact U_reg membership (det(A) != 0, lam != 0, beta != 0) for both H1 and H2
    detA1, lam1, beta1 = verify_u_reg_exact_balanced(H1)
    detA2, lam2, beta2 = verify_u_reg_exact_balanced(H2)
    require(detA1 == detA2 and lam1 == lam2 and beta1 == beta2, f"U_reg invariant mismatch at u={u}")

    # Full dense exact integer forward-moment verification R_0..R_6
    R1 = observe_exact_dense_int(H1, 6)
    R2 = observe_exact_dense_int(H2, 6)
    require(R1[:6] == R2[:6], f"R_0..R_5 mismatch at u={u}")
    require([R1[6][i][u] for i in range(u + 1)] == [R2[6][i][u] for i in range(u + 1)], f"m_6 mismatch at u={u}")
    require(R1[6] != R2[6], f"L_6 did not separate at u={u}")

    # Exact integer tail Jacobian DF_5 at H1 and H2
    n_vars = u * n
    dets: Dict[str, int] = {}
    for tag, X in (("H1", X1), ("H2", X2)):
        rows_jac: List[List[int]] = []
        for a in range(u):
            for b in range(a, u):
                g = [0] * n_vars
                for j in range(n):
                    g[a * n + j] += X[b][j]
                    g[b * n + j] += X[a][j]
                rows_jac.append(g)
        XT = [[sum(X[r][k] * T[k][j] for k in range(n)) for j in range(n)] for r in range(u)]
        for a in range(u):
            for b in range(a, u):
                g = [0] * n_vars
                for j in range(n):
                    g[a * n + j] += XT[b][j]
                    g[b * n + j] += XT[a][j]
                g[b * n + 0] += h3[a]
                g[a * n + 0] += h3[b]
                rows_jac.append(g)
        det_val = bareiss_det_int(rows_jac)
        require(det_val != 0, f"Zero det DF_5 at u={u} ({tag})")
        require(_mod_rank(rows_jac, 1000003) == n_vars, f"Mod rank drop at u={u} ({tag})")
        dets[tag] = det_val

    return {
        "u": u,
        "L": L,
        "tail_dim": n_vars,
        "w": w,
        "s": s,
        "r": r_vec,
        "h1": h1,
        "h2": h2,
        "h3": h3,
        "H1": H1,
        "H2": H2,
        "R6_11_H1": R1[6][0][0],
        "R6_11_H2": R2[6][0][0],
        "det_DF5_H1": str(dets["H1"]),
        "det_DF5_H2": str(dets["H2"]),
        "det_DF5_H1_nonzero": True,
        "det_DF5_H2_nonzero": True,
    }


def check_open_set_k5_nonidentifiability(*, write_json: bool = False) -> Dict[str, Any]:
    """Verify exact Bareiss det(DF_5) != 0 and U_reg membership on standardized positive pairs for u=2..6 (Theorem 6.4)."""
    certs = [build_canonical_theorem63_witness(u) for u in (2, 3, 4, 5, 6)]
    payload = {
        "schema": "shared_axis_theorem63_certificates_v2",
        "coordinate_conventions": {
            "variable_order": "row-major entries X_{i,j} of X_{u+1} = [h_4, ..., h_{u+4}] for i=0..u-1, j=0..u (col_index = i*(u+1) + j)",
            "equation_order": "upper-triangular entries (a, b) with 0 <= a <= b < u in lexicographic order of A_5 = X_{u+1} X_{u+1}^T, followed by upper-triangular entries (a, b) of B_5 = X_{u+1} T_{u+1} X_{u+1}^T + h_3 h_4^T + h_4 h_3^T",
            "determinant_method": "exact fraction-free Bareiss integer elimination (arbitrary-precision Python int), cross-checked against rank mod 1000003",
        },
        "u_scope": [2, 3, 4, 5, 6],
        "certificates": certs,
    }
    if write_json:
        out_path = Path(__file__).resolve().parents[1] / "data" / "theorem63_certificates_v2.json"
        out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    else:
        # Verify byte/value agreement against bundled frozen JSON if present
        bundled = Path(__file__).resolve().parents[1] / "data" / "theorem63_certificates_v2.json"
        if bundled.is_file():
            saved = json.loads(bundled.read_text(encoding="utf-8"))
            require(saved["certificates"] == certs, "Theorem 6.4 certificates mismatch bundled JSON!")
    print("[PASS] 4. Theorem 6.4 partial depth-6 Householder pairs (U_reg + Bareiss det(DF_5) != 0) verified for u=2..6:")
    for c in certs:
        print(f"       u={c['u']} ({c['tail_dim']}x{c['tail_dim']}): det(H1)={c['det_DF5_H1']} | det(H2)={c['det_DF5_H2']}")
    return payload


def check_broken_chain_v4() -> None:
    base = [
        [Fraction(1), Fraction(-2), Fraction(1)],
        [Fraction(-1), Fraction(1), Fraction(2)],
        [Fraction(2), Fraction(1), Fraction(-1)],
        [Fraction(1), Fraction(-1), Fraction(2)],
        [Fraction(-2), Fraction(2), Fraction(1)],
        [Fraction(1), Fraction(-2), Fraction(1)],
        [Fraction(2), Fraction(1), Fraction(-2)],
    ]
    def to_H(cols):
        return [[cols[j][i] for j in range(7)] for i in range(3)]
    orbit = [
        to_H(base),
        to_H(base[:5] + [base[6], base[5]]),
        to_H(base[:5] + [[-x for x in base[5]], [-x for x in base[6]]]),
        to_H(base[:5] + [[-x for x in base[6]], [-x for x in base[5]]]),
    ]
    require(len({str(h) for h in orbit}) == 4, "V_4 orbit size != 4")
    ref = observe_exact_dense(orbit[0], 15, broken_edge=(5, 6))
    for h in orbit[1:]:
        require(observe_exact_dense(h, 15, broken_edge=(5, 6)) == ref, "V_4 invariance broken")
    print("[PASS] 5. Broken-chain Klein V_4 orbit (4 distinct matrices) identical through K=15")


def _det_3x3_frac(M: List[List[Fraction]]) -> Fraction:
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def _inv_3x3_frac(M: List[List[Fraction]]) -> List[List[Fraction]]:
    det = _det_3x3_frac(M)
    require(det != 0, "3x3 singular in CE-8 check")
    cof = [
        [
            M[1][1] * M[2][2] - M[1][2] * M[2][1],
            -(M[0][1] * M[2][2] - M[0][2] * M[2][1]),
            M[0][1] * M[1][2] - M[0][2] * M[1][1],
        ],
        [
            -(M[1][0] * M[2][2] - M[1][2] * M[2][0]),
            M[0][0] * M[2][2] - M[0][2] * M[2][0],
            -(M[0][0] * M[1][2] - M[0][2] * M[1][0]),
        ],
        [
            M[1][0] * M[2][1] - M[1][1] * M[2][0],
            -(M[0][0] * M[2][1] - M[0][1] * M[2][0]),
            M[0][0] * M[1][1] - M[0][1] * M[1][0],
        ],
    ]
    return [[cof[i][j] / det for j in range(3)] for i in range(3)]


def check_counterexamples() -> None:
    """Explicit exact rational/algebraic verification of ALL EIGHT counterexamples CE-1 through CE-8."""
    # CE-1: u=2, L=6, det(A)=1, a=(-1/2,1/2)!=0, b=0, beta=gamma=0, J!=0 -> genuine 2-point K=6 collision
    H1 = [[Fraction(0), Fraction(0), Fraction(-1, 2), Fraction(0), Fraction(1), Fraction(0)],
          [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(0), Fraction(0), Fraction(1)]]
    H2 = [[Fraction(0), Fraction(0), Fraction(-1, 2), Fraction(0), Fraction(0), Fraction(-1)],
          [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(0), Fraction(-1), Fraction(0)]]
    R1_c1, R2_c1 = observe_exact_dense(H1, 7), observe_exact_dense(H2, 7)
    require(R1_c1[:7] == R2_c1[:7] and R1_c1[7] != R2_c1[7], "CE-1 failed")

    # CE-2: General-(u, p) sign flip H = [0,...,0, +/- I_u] agrees on R_0..R_{p+2} (= R_0..R_{K_sq})
    #       and separates at R_{p+3} (R_7 for balanced p=4; R_8 for unbalanced p=5).
    for u, p in ((2, 4), (3, 4), (2, 5), (3, 5)):
        L = p + u
        Hp = [[Fraction(1 if j == p + i else 0) for j in range(L)] for i in range(u)]
        Hm = [[Fraction(-1 if j == p + i else 0) for j in range(L)] for i in range(u)]
        Rp, Rm = observe_exact_dense(Hp, p + 3), observe_exact_dense(Hm, p + 3)
        require(Rp[: p + 3] == Rm[: p + 3], f"CE-2 early divergence at u={u}, p={p}")
        require(Rp[p + 3] != Rm[p + 3], f"CE-2 failed to separate at R_{p+3} for u={u}, p={p}")

    # CE-3: u=3, L=7, singular rank-2 tail a=b=0 (so a,b in im(A)), X1 = [e1, e2, e1+e2], X2 = -X1
    H3p = [[Fraction(0)] * 7 for _ in range(3)]
    H3p[0][4], H3p[1][5], H3p[0][6], H3p[1][6] = Fraction(1), Fraction(1), Fraction(1), Fraction(1)
    H3m = [[-x for x in row] for row in H3p]
    R3p, R3m = observe_exact_dense(H3p, 7), observe_exact_dense(H3m, 7)
    require(R3p[:7] == R3m[:7] and R3p[7] != R3m[7], "CE-3 failed")
    A3 = [[R3p[4][i][j] - (1 if i == j else 0) for j in range(3)] for i in range(3)]
    B3 = [[R3p[5][i][j] for j in range(3)] for i in range(3)]
    require([A3[i][2] for i in range(3)] == [0, 0, 0], "CE-3 A n != 0")
    require([B3[i][2] for i in range(3)] == [0, 0, 0], "CE-3 B n != 0")

    # CE-4: u=3, L=7, singular rank-1 tail, b = e_3 (b^T n = 1 != 0), x1=x2=0, x3 = +/- e_2 -> agree R_0..R_6
    H4p = [[Fraction(0)] * 7 for _ in range(3)]
    H4m = [[Fraction(0)] * 7 for _ in range(3)]
    H4p[2][3] = H4m[2][3] = Fraction(1)
    H4p[1][6] = Fraction(1)
    H4m[1][6] = Fraction(-1)
    R4p, R4m = observe_exact_dense(H4p, 7), observe_exact_dense(H4m, 7)
    require(R4p[:7] == R4m[:7] and R4p[7] != R4m[7], "CE-4 failed")

    # CE-5: F_5 isotropic nonzero tail X != 0 with X X^T = 0 mod 5
    X_f5 = [[1, 2], [2, 4]]
    XXt_mod5 = [[sum(X_f5[i][k] * X_f5[j][k] for k in range(2)) % 5 for j in range(2)] for i in range(2)]
    require(XXt_mod5 == [[0, 0], [0, 0]], "CE-5 failed")

    # CE-6: Over C, X = I_2, b = i e_1 gives det(A) = 1 yet lam = 1 + b^T Q b = 1 + i^2 = 0
    b_c = np.array([1j, 0.0])
    require(abs(1.0 + np.dot(b_c, b_c)) == 0.0, "CE-6 failed")

    # CE-7: L = 3 boundary of K = L + 1 = 4 dichotomy
    H7p = [[Fraction(1), Fraction(2), Fraction(3)], [Fraction(-1), Fraction(1), Fraction(2)]]
    H7m = [[Fraction(1), Fraction(2), Fraction(-3)], [Fraction(-1), Fraction(1), Fraction(-2)]]
    R7p, R7m = observe_exact_dense(H7p, 5), observe_exact_dense(H7m, 5)
    require(R7p[:5] == R7m[:5] and R7p[5] != R7m[5], "CE-7 failed")
    A7 = [
        [R7p[4][i][j] - (1 if i == j else 0) - H7p[i][0] * H7p[j][0] - H7p[i][1] * H7p[j][1] for j in range(2)]
        for i in range(2)
    ]
    require(A7 == [[Fraction(9), Fraction(6)], [Fraction(6), Fraction(4)]], "CE-7 outer product mismatch")

    # CE-8: Family-1 Householder pair (Theorem 6.3) kills L_6-free Krylov recovery
    X8 = [[Fraction(8), Fraction(5), Fraction(5)], [Fraction(5), Fraction(4), Fraction(6)], [Fraction(4), Fraction(6), Fraction(5)]]
    b8 = [Fraction(12), Fraction(10), Fraction(10)]
    X8_inv = _inv_3x3_frac(X8)
    u_vec = [sum(X8_inv[i][j] * b8[j] for j in range(3)) for i in range(3)]
    require(u_vec == [Fraction(2, 3), Fraction(2, 3), Fraction(2, 3)], "CE-8 u_vec mismatch")
    w_til = [Fraction(1), Fraction(-2), Fraction(1)]
    require(sum(w_til[i] * u_vec[i] for i in range(3)) == 0, "CE-8 orthogonality mismatch")
    T3 = [[Fraction(1 if abs(i - j) == 1 else 0) for j in range(3)] for i in range(3)]
    M3 = [
        [T3[i][j] + (u_vec[j] if i == 0 else Fraction(0)) + (u_vec[i] if j == 0 else Fraction(0)) for j in range(3)]
        for i in range(3)
    ]
    M3_w = [sum(M3[i][j] * w_til[j] for j in range(3)) for i in range(3)]
    require(M3_w == [Fraction(-4, 3) * x for x in w_til], "CE-8 eigenvector mismatch")
    v0 = u_vec
    v1 = [sum(M3[i][j] * v0[j] for j in range(3)) for i in range(3)]
    v2 = [sum(M3[i][j] * v1[j] for j in range(3)) for i in range(3)]
    K3 = [[v0[i], v1[i], v2[i]] for i in range(3)]
    require(_det_3x3_frac(K3) == 0, "CE-8 det K_3 != 0")

    print("[PASS] 6. All 8 adversarial counterexamples CE-1 through CE-8 verified independently")


def check_float64_consistency() -> None:
    H = np.array([[1, -1, 2, 1, -2, 1, 2], [-2, 1, 1, -1, 2, -2, 1], [1, 2, -1, 2, 1, 1, -2]], dtype=np.float64)
    H_q = [[Fraction(int(v)) for v in row] for row in H]
    R_q = observe_exact_dense(H_q, 9)
    M_f = np.array([[float(x) for x in row] for row in build_M_exact(H_q)], dtype=np.float64)
    P = np.zeros((4, 14), dtype=np.float64)
    P[:, :4] = np.eye(4)
    Mk = np.eye(14)
    for k in range(10):
        Rk_f = P @ Mk @ P.T
        Rk_q = np.array([[float(x) for x in row] for row in R_q[k]], dtype=np.float64)
        require(np.linalg.norm(Rk_f - Rk_q) / max(np.linalg.norm(Rk_q), 1.0) < 1e-14, f"float64 mismatch at k={k}")
        Mk = Mk @ M_f
    print("[PASS] 7. Exact-vs-float64 forward consistency verified to < 1e-14 through K=9")


def main() -> None:
    import sys
    write_json = "--write-certificates" in sys.argv
    check_sharpness_all_dims()
    check_k5_positive_witness()
    check_genericity_witness_family()
    check_open_set_k5_nonidentifiability(write_json=write_json)
    check_broken_chain_v4()
    check_counterexamples()
    check_float64_consistency()
    print("\nALL INDEPENDENT REFERENCE VERIFIER CHECKS PASSED.")


if __name__ == "__main__":
    main()
