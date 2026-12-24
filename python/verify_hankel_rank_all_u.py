#!/usr/bin/env python3
"""Pure-stdlib exact arithmetic verifier for:
  1. Constructive all-u unimodular proof of generic full McMillan rank d = 3u + 5
     of the unshifted block-Hankel matrix H_0 = [R_{i+j}]_{0<=i,j<=3} (Remark 7.1),
     directly from the ambient operator M(H) at H = [0, 0, 0 | I_u | 0].
  2. Exact fraction-free Bareiss integer determinants det(D_u) = -1 and principal
     Hankel minor det((H_0)_{J_u, J_u}) = det(D_u^T D_u) = +1 across u = 2..16.
  3. Exact full-rank regression checks over finite fields F_p (p in {2, 3, 5, 101})
     across u = 2..12, confirming field- and characteristic-independent generic rank.
  4. Exact rational verification of block-Lanczos invisibility of the trailing 2x2
     symmetric block A_3 = Q_3^T M Q_3 through R_6 and first appearance at R_7
     (u = 2, 3, 4).
  5. Exact rational verification of Remark 5.2 (||X_- X_-^T - I_u||_F >= 8 for u = 2..10).
  6. Live tamper tests proving corrupted column selections or witnesses are rejected.

Pure Python standard library only: zero third-party imports, zero `float`, zero `assert`
(so `python3 -I` and `python3 -IO` execute identically).
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any, Dict, List


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def build_M_int(H: List[List[int]]) -> List[List[int]]:
    u, L = len(H), len(H[0])
    s = u + 1
    d = s + u + L
    M = [[0] * d for _ in range(d)]
    for i in range(u):
        M[i][s + i] = 1
        M[s + i][i] = 1
    M[u][s + u] = 1
    M[s + u][u] = 1
    for i in range(u):
        for j in range(L):
            v = H[i][j]
            if v:
                M[s + i][s + u + j] = v
                M[s + u + j][s + i] = v
    for j in range(L - 1):
        M[s + u + j][s + u + j + 1] = 1
        M[s + u + j + 1][s + u + j] = 1
    return M


def mat_mul_int(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    m, k, n = len(A), len(A[0]), len(B[0])
    out = [[0] * n for _ in range(m)]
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


def mat_mul_frac(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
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


def bareiss_det_int(M: List[List[int]]) -> int:
    n = len(M)
    A = [list(row) for row in M]
    sign = 1
    prev = 1
    for k in range(n):
        if A[k][k] == 0:
            piv = None
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    piv = r
                    break
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * A[k][k] - A[i][k] * A[k][j]
                require(num % prev == 0, "Bareiss exact division violated")
                A[i][j] = num // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def rank_mod_p(M: List[List[int]], p: int) -> int:
    rows = [[v % p for v in r] for r in M]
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
        inv = pow(rows[r][c], p - 2, p)
        for j in range(c, n):
            rows[r][j] = (rows[r][j] * inv) % p
        for i in range(r + 1, m):
            fac = rows[i][c]
            if fac != 0:
                for j in range(c, n):
                    rows[i][j] = (rows[i][j] - fac * rows[r][j]) % p
        r += 1
        if r == m:
            break
    return r


def sparse_witness_H(u: int) -> List[List[int]]:
    L = u + 4
    return [[1 if j == i + 3 else 0 for j in range(L)] for i in range(u)]


def check_hankel_all_u() -> Dict[str, Any]:
    certs: List[Dict[str, Any]] = []
    primes = [2, 3, 5, 101]

    for u in range(2, 17):
        L = u + 4
        s = u + 1
        d = 3 * u + 5
        H = sparse_witness_H(u)
        M = build_M_int(H)

        V0 = [[1 if r == c else 0 for c in range(s)] for r in range(d)]
        V1 = mat_mul_int(M, V0)
        V2 = mat_mul_int(M, V1)
        V3 = mat_mul_int(M, V2)

        # Verify exact analytic entries of V0, V1, V2, and selected columns of V3
        for c in range(u):
            require(V1[s + c][c] == 1 and sum(abs(V1[r][c]) for r in range(d)) == 1, f"V1 col {c} mismatch at u={u}")
            require(V2[c][c] == 1 and V2[s + u + 3 + c][c] == 1 and sum(abs(V2[r][c]) for r in range(d)) == 2, f"V2 col {c} mismatch at u={u}")
        require(V1[s + u][u] == 1 and sum(abs(V1[r][u]) for r in range(d)) == 1, f"V1 col u mismatch at u={u}")
        require(V2[u][u] == 1 and V2[s + u + 1][u] == 1 and sum(abs(V2[r][u]) for r in range(d)) == 2, f"V2 col u mismatch at u={u}")
        # V3[:, u-1] = 2 e_{U_u} + e_{W_{u+2}} + e_{W_{u+4}}
        require(
            V3[s + u - 1][u - 1] == 2
            and V3[s + u + (u + 1)][u - 1] == 1
            and V3[s + u + (u + 3)][u - 1] == 1
            and sum(abs(V3[r][u - 1]) for r in range(d)) == 4,
            f"V3 col u-1 mismatch at u={u}",
        )
        # V3[:, u] = 2 e_{W_1} + e_{W_3}
        require(
            V3[s + u][u] == 2
            and V3[s + u + 2][u] == 1
            and sum(abs(V3[r][u]) for r in range(d)) == 3,
            f"V3 col u mismatch at u={u}",
        )

        # Full Krylov K = [V0, V1, V2, V3] (d x 4s) and H_0 = [R_{i+j}]_{0<=i,j<=3}
        K = [V0[r] + V1[r] + V2[r] + V3[r] for r in range(d)]
        # Compute R_0..R_6 directly from M^k and assemble H_0 independently
        Mpow = [[1 if r == c else 0 for c in range(d)] for r in range(d)]
        Rs = []
        for _ in range(7):
            Rs.append([[Mpow[r][c] for c in range(s)] for r in range(s)])
            Mpow = mat_mul_int(Mpow, M)
        H0 = [[0] * (4 * s) for _ in range(4 * s)]
        for bi in range(4):
            for bj in range(4):
                Rk = Rs[bi + bj]
                for ii in range(s):
                    for jj in range(s):
                        H0[bi * s + ii][bj * s + jj] = Rk[ii][jj]

        # Confirm H_0 == K^T K identically
        KTK = [[sum(K[r][i] * K[r][j] for r in range(d)) for j in range(4 * s)] for i in range(4 * s)]
        require(H0 == KTK, f"H_0 != K^T K at u={u}")

        # Column selection J_u = [0..3s-1, 3s+(u-1), 3s+u]
        J_u = list(range(3 * s)) + [3 * s + u - 1, 3 * s + u]
        Du = [[K[r][c] for c in J_u] for r in range(d)]
        H0_sub = [[H0[r][c] for c in J_u] for r in J_u]

        det_Du = bareiss_det_int(Du)
        det_H0_sub = bareiss_det_int(H0_sub)
        require(det_Du == -1, f"Expected det(D_u) = -1 at u={u}, got {det_Du}")
        require(det_H0_sub == 1, f"Expected det((H_0)_{{J_u,J_u}}) = +1 at u={u}, got {det_H0_sub}")

        # Verify K_3 = [V0, V1, V2] has exact rank 3s = d - 2
        K3 = [V0[r] + V1[r] + V2[r] for r in range(d)]
        rk_K3_p = rank_mod_p(K3, 101)
        require(rk_K3_p == d - 2, f"Expected rank(K_3) = d - 2 at u={u}, got {rk_K3_p}")

        fp_checks: Dict[str, bool] = {}
        if u <= 12:
            for p in primes:
                rk_Du = rank_mod_p(Du, p)
                rk_H0 = rank_mod_p(H0, p)
                require(rk_Du == d and rk_H0 == d, f"F_{p} rank mismatch at u={u}: {rk_Du}, {rk_H0}")
                fp_checks[f"F_{p}"] = True

        certs.append({
            "u": u,
            "L": L,
            "d": d,
            "rank_K3": d - 2,
            "det_Du": det_Du,
            "det_H0_principal_minor": det_H0_sub,
            "finite_field_full_rank": fp_checks,
        })

    # Exact rational verification of trailing 2x2 block-Lanczos invisibility through R_6, visibility at R_7 (u=2,3,4)
    lanczos_checks: List[Dict[str, Any]] = []
    for u in (2, 3, 4):
        s = u + 1
        d = 3 * u + 5
        H = sparse_witness_H(u)
        M = [[Fraction(v) for v in row] for row in build_M_int(H)]
        # For sparse witness H, col([V0,V1,V2]) is spanned by all basis vectors EXCEPT W_3 (idx s+u+2) and W_{u+4} (idx d-1)!
        # So Q_3 = [e_{W_3}, e_{W_{u+4}}] is EXACTLY orthonormal and orthogonal to K_3!
        i1 = s + u + 2
        i2 = d - 1
        # Perturb M by arbitrary symmetric 2x2 matrix Delta = [[a, b], [b, c]] on {i1, i2}
        M_pert = [list(row) for row in M]
        M_pert[i1][i1] += Fraction(3)
        M_pert[i1][i2] += Fraction(5)
        M_pert[i2][i1] += Fraction(5)
        M_pert[i2][i2] += Fraction(-7)

        def moments_7(Mat: List[List[Fraction]]) -> List[List[List[Fraction]]]:
            Ppow = [[Fraction(1 if r == c else 0) for c in range(d)] for r in range(d)]
            out = []
            for _ in range(8):
                out.append([[Ppow[r][c] for c in range(s)] for r in range(s)])
                Ppow = mat_mul_frac(Ppow, Mat)
            return out

        R_orig = moments_7(M)
        R_pert = moments_7(M_pert)
        require(R_orig[:7] == R_pert[:7], f"Trailing 2x2 block leaked before R_7 at u={u}")
        require(R_orig[7] != R_pert[7], f"Trailing 2x2 block failed to appear at R_7 at u={u}")
        # Check exact R_7 difference entries on (u-1, u-1), (u-1, u), (u, u) match Delta = [[3,5],[5,-7]]
        dR7_uu = R_pert[7][u][u] - R_orig[7][u][u]          # W_3 -> a = 3
        dR7_u_um1 = R_pert[7][u][u - 1] - R_orig[7][u][u - 1]  # W_3 <-> W_{u+4} -> b = 5
        dR7_um1_um1 = R_pert[7][u - 1][u - 1] - R_orig[7][u - 1][u - 1]  # W_{u+4} -> c = -7
        require(dR7_uu == 3 and dR7_u_um1 == 5 and dR7_um1_um1 == -7, f"Unexpected R_7 block diff at u={u}")
        lanczos_checks.append({
            "u": u,
            "d": d,
            "R0_to_R6_invariant": True,
            "R7_delta_entries_exact": [int(dR7_uu), int(dR7_u_um1), int(dR7_um1_um1)],
        })

    # Exact rational verification of Remark 5.2 (||X_- X_-^T - I_u||_F >= 8 for u = 2..10)
    rem52_checks: List[Dict[str, Any]] = []
    for u in range(2, 11):
        B = [[Fraction(0)] * u for _ in range(u)]
        for i in range(u - 1):
            B[i][i + 1] = Fraction(1)
            B[i + 1][i] = Fraction(1)
        B[0][u - 1] += Fraction(1)
        B[u - 1][0] += Fraction(1)
        b = [Fraction(1 if i == u - 1 else 0) for i in range(u)]
        xs = [[Fraction(-1 if i == 0 else 0) for i in range(u)]]
        # K_op = B - x_{1,-} b^T
        Kop = [[B[i][j] - xs[0][i] * b[j] for j in range(u)] for i in range(u)]
        x2 = [sum(Kop[i][j] * xs[0][j] for j in range(u)) - b[i] for i in range(u)]
        xs.append(x2)
        for _ in range(u - 2):
            xk = [sum(Kop[i][j] * xs[-1][j] for j in range(u)) - xs[-2][i] for i in range(u)]
            xs.append(xk)
        G = [[sum(xs[c][i] * xs[c][j] for c in range(u)) - (1 if i == j else 0) for j in range(u)] for i in range(u)]
        frob_sq = sum(G[i][j] ** 2 for i in range(u) for j in range(u))
        require(frob_sq >= 64, f"Remark 5.2 bound failed at u={u}: frob_sq={frob_sq}")
        if u == 2:
            require(frob_sq == 64, "u=2 should give exact norm^2 = 64")
        else:
            require(xs[2][0] == Fraction(-4) and G[0][0] >= 16, f"u={u} expected (x_{{3,-}})_1 = -4 and G_11 >= 16")
        rem52_checks.append({
            "u": u,
            "G_11": int(G[0][0]),
            "frob_norm_sq": int(frob_sq),
            "bound_ge_8_holds": True,
        })

    # Live tamper tests
    tamper_rejected = 0
    # T1: Zero witness H = 0 -> D_u MUST be singular (det = 0)
    M_zero = build_M_int([[0] * 6 for _ in range(2)])
    V0 = [[1 if r == c else 0 for c in range(3)] for r in range(11)]
    V1 = mat_mul_int(M_zero, V0)
    V2 = mat_mul_int(M_zero, V1)
    V3 = mat_mul_int(M_zero, V2)
    K_z = [V0[r] + V1[r] + V2[r] + V3[r] for r in range(11)]
    Du_z = [[K_z[r][c] for c in [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11]] for r in range(11)]
    if bareiss_det_int(Du_z) == 0:
        tamper_rejected += 1
    # T2: Wrong V3 column selection (cols 0, 2 instead of u-1, u at u=3) -> singular!
    M3 = build_M_int(sparse_witness_H(3))
    V0_3 = [[1 if r == c else 0 for c in range(4)] for r in range(14)]
    V1_3 = mat_mul_int(M3, V0_3)
    V2_3 = mat_mul_int(M3, V1_3)
    V3_3 = mat_mul_int(M3, V2_3)
    K_3 = [V0_3[r] + V1_3[r] + V2_3[r] + V3_3[r] for r in range(14)]
    Du_bad = [[K_3[r][c] for c in list(range(12)) + [12, 15]] for r in range(14)]
    if bareiss_det_int(Du_bad) == 0:
        tamper_rejected += 1
    # T3: Zeroing h_{u+3} = h_6 at u=3 -> singular!
    H3_bad = sparse_witness_H(3)
    H3_bad[2][5] = 0
    M3b = build_M_int(H3_bad)
    V1_b = mat_mul_int(M3b, V0_3)
    V2_b = mat_mul_int(M3b, V1_b)
    V3_b = mat_mul_int(M3b, V2_b)
    K_3b = [V0_3[r] + V1_b[r] + V2_b[r] + V3_b[r] for r in range(14)]
    Du_3b = [[K_3b[r][c] for c in list(range(12)) + [14, 15]] for r in range(14)]
    if bareiss_det_int(Du_3b) == 0:
        tamper_rejected += 1
    # T4: Perturbing W_2 (inside K_3) MUST leak into R_6!
    M2f = [[Fraction(v) for v in row] for row in build_M_int(sparse_witness_H(2))]
    M2f_bad = [list(row) for row in M2f]
    M2f_bad[6][6] += Fraction(1)  # W_2 index at u=2 (s=3, u=2 => W_1=5, W_2=6)
    def r6_only(Mat):
        Ppow = [[Fraction(1 if r == c else 0) for c in range(11)] for r in range(11)]
        for _ in range(6):
            Ppow = mat_mul_frac(Ppow, Mat)
        return [[Ppow[r][c] for c in range(3)] for r in range(3)]
    if r6_only(M2f) != r6_only(M2f_bad):
        tamper_rejected += 1
    require(tamper_rejected == 4, f"Expected 4/4 tamper rejections, got {tamper_rejected}")

    return {
        "all_u_unimodular_certificates": certs,
        "block_lanczos_trailing_2x2_checks": lanczos_checks,
        "remark52_spurious_sign_checks": rem52_checks,
        "tamper_tests_rejected": tamper_rejected,
    }


def main() -> None:
    write_mode = "--write" in sys.argv
    root = Path(__file__).resolve().parents[1]
    out_path = root / "data" / "hankel_rank_all_u_v4_1.json"

    res = {
        "schema": "hankel_rank_all_u_v4_1",
        **check_hankel_all_u(),
    }

    encoded = json.dumps(res, indent=2, sort_keys=True) + "\n"
    if write_mode:
        out_path.write_text(encoded, encoding="utf-8")
        print(f"Wrote {out_path.relative_to(root)} ({len(encoded):,} bytes)")
    elif out_path.is_file():
        saved = out_path.read_text(encoding="utf-8")
        require(saved == encoded, f"Mismatch vs saved JSON {out_path}")

    print(
        "[PASS] verify_hankel_rank_all_u.py: 15/15 exact Bareiss certificates u=2..16 "
        "(det(D_u)=-1, det((H_0)_{J_u,J_u})=+1), F_p full-rank checks p in {2,3,5,101} "
        "(u=2..12), 3/3 exact trailing 2x2 R_0..R_6 invisibility / R_7 visibility checks, "
        "9/9 Remark 5.2 checks (u=2..10), and 4/4 tamper rejections."
    )


if __name__ == "__main__":
    main()
