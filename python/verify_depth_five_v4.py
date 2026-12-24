#!/usr/bin/env python3
"""Independent pure-stdlib exact verifier for v4.0.0 depth-five & partial depth-six theorems.

Strictly standalone (ZERO third-party imports, ZERO imports from shared_axis_companion,
ZERO `assert` statements so `python3 -O` cannot weaken any check, ZERO `float` in exact
arithmetic; passes byte-identical under `python3 -I` and `python3 -IO`):

  1. Exact ambient M(H)^0..M(H)^6 replay directly from eq. (2.1) over int, Fraction, and Q(i).
  2. Claim C (L_6-free, alpha_6-free rational decoder taking ONLY (R_0..R_5, m_6)):
     - Reproduces 27/27 positive integer matrices (u = 2..10, seed 25558672),
     - 27/27 signed integer matrices (u = 2..10, fresh seed 20261223),
     - 9/9 sparse/unit-triangular witnesses (u = 2..10),
     - 10/10 complex Gaussian-rational Q(i) matrices (u = 2..6), including CE-6 (lambda = 0),
     - Explicit adversarial rejections (singular A, tampered m_6, singular Krylov on all
       15 Claim E pairs and CE-8), plus alpha_6 depth-5 redundancy identity check.
  3. Claim E (all-u >= 2 strictly positive integer Householder obstructions):
     - Unified family u = 2..16 (15/15 pairs): strict positivity, distinctness, exact ambient
       R_0..R_5, m_6, alpha_6 equality, exact (L_6(H) - L_6(H'))_{1,1} in {168, 744, 1224},
       regular-locus invariants (det A, lambda, beta), exact Bareiss det K(S_E, 5n) != 0,
       and direct exact fraction-free Bareiss det DF_5(H), det DF_5(H') for u = 2..6.
     - Independent alternative {1,2}-entry permutation family cross-check for u = 3..12.
  4. Claim A & Claim D exact algebraic structure checks:
     - Quadric-pencil isotropy bijection and witness D^{-1} E = diag(T_u, T_{u+1}) (u = 2..8).
     - Full GL_u(Q) equivariance of the reduced depth-5 map (u = 2..6).
  5. Live tamper tests (6/6 rejected) and AST zero-assert/zero-float self-audit.
  6. Exports (`--write-json`) or verifies exact parity against
     `data/depth_five_v4_verification.json`.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import random
import sys
from typing import Any, Dict, List, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    """Unconditional check that cannot be stripped by `python3 -O`."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# =============================================================================
# 0. Exact Gaussian Rational Q(i) Arithmetic (Pure Stdlib, Zero Float)
# =============================================================================


class QGauss:
    """Exact element re + im * i of Q(i) backed strictly by fractions.Fraction."""

    __slots__ = ("re", "im")

    def __init__(self, re: Any = 0, im: Any = 0) -> None:
        if isinstance(re, QGauss):
            self.re = re.re
            self.im = re.im
        else:
            self.re = Fraction(re)
            self.im = Fraction(im)

    def __eq__(self, other: object) -> bool:
        if isinstance(other, QGauss):
            return self.re == other.re and self.im == other.im
        if isinstance(other, (int, Fraction)):
            return self.re == Fraction(other) and self.im == 0
        return NotImplemented

    def __bool__(self) -> bool:
        return bool(self.re) or bool(self.im)

    def __neg__(self) -> "QGauss":
        return QGauss(-self.re, -self.im)

    def __add__(self, other: Any) -> "QGauss":
        o = other if isinstance(other, QGauss) else QGauss(other)
        return QGauss(self.re + o.re, self.im + o.im)

    def __radd__(self, other: Any) -> "QGauss":
        return self.__add__(other)

    def __sub__(self, other: Any) -> "QGauss":
        o = other if isinstance(other, QGauss) else QGauss(other)
        return QGauss(self.re - o.re, self.im - o.im)

    def __rsub__(self, other: Any) -> "QGauss":
        o = other if isinstance(other, QGauss) else QGauss(other)
        return QGauss(o.re - self.re, o.im - self.im)

    def __mul__(self, other: Any) -> "QGauss":
        o = other if isinstance(other, QGauss) else QGauss(other)
        return QGauss(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __rmul__(self, other: Any) -> "QGauss":
        return self.__mul__(other)

    def __truediv__(self, other: Any) -> "QGauss":
        o = other if isinstance(other, QGauss) else QGauss(other)
        denom = o.re * o.re + o.im * o.im
        if denom == 0:
            raise ZeroDivisionError("Division by zero in Q(i)")
        return QGauss(
            (self.re * o.re + self.im * o.im) / denom,
            (self.im * o.re - self.re * o.im) / denom,
        )

    def __repr__(self) -> str:
        return f"({self.re}+{self.im}i)"


# =============================================================================
# 1. Exact Ambient Model M(H) and Linear Algebra (int / Fraction / QGauss)
# =============================================================================


def zero_of(sample: Any) -> Any:
    if isinstance(sample, QGauss):
        return QGauss(0, 0)
    if isinstance(sample, Fraction):
        return Fraction(0)
    return 0


def one_of(sample: Any) -> Any:
    if isinstance(sample, QGauss):
        return QGauss(1, 0)
    if isinstance(sample, Fraction):
        return Fraction(1)
    return 1


def mat_path(n: int, one: Any, zero: Any) -> List[List[Any]]:
    return [[one if abs(i - j) == 1 else zero for j in range(n)] for i in range(n)]


def mat_eye(n: int, one: Any, zero: Any) -> List[List[Any]]:
    return [[one if i == j else zero for j in range(n)] for i in range(n)]


def mat_transpose(A: Sequence[Sequence[Any]]) -> List[List[Any]]:
    m, n = len(A), len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_add(A: Sequence[Sequence[Any]], B: Sequence[Sequence[Any]]) -> List[List[Any]]:
    m, n = len(A), len(A[0])
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(m)]


def mat_sub(A: Sequence[Sequence[Any]], B: Sequence[Sequence[Any]]) -> List[List[Any]]:
    m, n = len(A), len(A[0])
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(m)]


def mat_mul(A: Sequence[Sequence[Any]], B: Sequence[Sequence[Any]]) -> List[List[Any]]:
    m, k, n = len(A), len(A[0]), len(B[0])
    z = zero_of(A[0][0])
    out = [[z] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a != z:
                Bt = B[t]
                for j in range(n):
                    b = Bt[j]
                    if b != z:
                        oi[j] = oi[j] + a * b
    return out


def mat_vec(A: Sequence[Sequence[Any]], v: Sequence[Any]) -> List[Any]:
    z = zero_of(A[0][0])
    return [sum((A[i][j] * v[j] for j in range(len(v))), z) for i in range(len(A))]


def vec_dot(u: Sequence[Any], v: Sequence[Any]) -> Any:
    z = zero_of(u[0])
    return sum((u[i] * v[i] for i in range(len(u))), z)


def outer_prod(u: Sequence[Any], v: Sequence[Any]) -> List[List[Any]]:
    return [[ui * vj for vj in v] for ui in u]


def build_M_exact(H: Sequence[Sequence[Any]]) -> List[List[Any]]:
    """Direct ambient (2u + 1 + L) x (2u + 1 + L) symmetric matrix M(H) of eq. (2.1) (ordinary transpose)."""
    u = len(H)
    L = len(H[0])
    s = u + 1
    d = s + u + L
    z = zero_of(H[0][0])
    o = one_of(H[0][0])
    M = [[z] * d for _ in range(d)]
    for i in range(u):
        M[i][s + i] = o
        M[s + i][i] = o
    M[u][s + u] = o
    M[s + u][u] = o
    for j in range(L - 1):
        M[s + u + j][s + u + j + 1] = o
        M[s + u + j + 1][s + u + j] = o
    for i in range(u):
        for j in range(L):
            val = H[i][j]
            M[s + i][s + u + j] = val
            M[s + u + j][s + i] = val
    return M


def observe_exact(H: Sequence[Sequence[Any]], K: int) -> List[List[List[Any]]]:
    """Direct exact matrix-power evaluation R_k = P M(H)^k P^T for k = 0..K."""
    u = len(H)
    s = u + 1
    z = zero_of(H[0][0])
    o = one_of(H[0][0])
    M = build_M_exact(H)
    d = len(M)
    nz_rows = [[(c, M[r][c]) for c in range(d) if M[r][c] != z] for r in range(d)]
    V = [[o if r == c else z for c in range(s)] for r in range(d)]
    out: List[List[List[Any]]] = [[row[:] for row in V[:s]]]
    for _ in range(K):
        V_next = [[z] * s for _ in range(d)]
        for r in range(d):
            row_nz = nz_rows[r]
            dst = V_next[r]
            for c in range(s):
                acc = z
                for t, mval in row_nz:
                    vt = V[t][c]
                    if vt != z:
                        acc = acc + mval * vt
                dst[c] = acc
        V = V_next
        out.append([row[:] for row in V[:s]])
    return out


def bareiss_det_int(mat: Sequence[Sequence[int]]) -> int:
    """Exact fraction-free Bareiss integer determinant."""
    n = len(mat)
    if n == 0:
        return 1
    A = [[int(x) for x in row] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n):
        if A[k][k] == 0:
            swap_row = -1
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    swap_row = r
                    break
            if swap_row == -1:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * pivot - A[i][k] * A[k][j]
                require(num % prev_pivot == 0, "Bareiss exact division failed")
                A[i][j] = num // prev_pivot
            A[i][k] = 0
        prev_pivot = pivot
    return sign * A[n - 1][n - 1]


def mat_inv_field(A: Sequence[Sequence[Any]]) -> List[List[Any]]:
    """Exact Gauss-Jordan inverse over Fraction or QGauss; raises ValueError if singular."""
    n = len(A)
    z = zero_of(A[0][0])
    o = one_of(A[0][0])
    aug = [list(A[i]) + [o if i == j else z for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != z:
                piv = r
                break
        if piv == -1:
            raise ValueError("Singular matrix.")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        row_c = aug[col]
        for j in range(col, 2 * n):
            row_c[j] = row_c[j] / pv
        for r in range(n):
            if r != col and aug[r][col] != z:
                fac = aug[r][col]
                row_r = aug[r]
                for j in range(col, 2 * n):
                    row_r[j] = row_r[j] - fac * row_c[j]
    return [row[n:] for row in aug]


def charpoly_faddeev(A: Sequence[Sequence[Any]]) -> List[Any]:
    """Exact monic characteristic polynomial coefficients [1, c_1, ..., c_n] in char 0 (Fraction or QGauss)."""
    n = len(A)
    z = zero_of(A[0][0])
    o = one_of(A[0][0])
    I = mat_eye(n, o, z)
    coeffs: List[Any] = [o]
    B = [[z] * n for _ in range(n)]
    for k in range(1, n + 1):
        if k == 1:
            M = [row[:] for row in A]
        else:
            M = mat_mul(A, B)
        tr = sum((M[i][i] for i in range(n)), z)
        ck = (-tr) / k
        coeffs.append(ck)
        if k < n:
            B = [[M[i][j] + (ck if i == j else z) for j in range(n)] for i in range(n)]
    return coeffs


def krylov_matrix(D: Sequence[Sequence[Any]], v: Sequence[Any]) -> List[List[Any]]:
    u = len(D)
    cols = [list(v)]
    for _ in range(1, u):
        cols.append(mat_vec(D, cols[-1]))
    return [[cols[j][i] for j in range(u)] for i in range(u)]


# =============================================================================
# 2. Independent Exact Claim C Decoder (ONLY R_0..R_5 and m_6 — NO L_6, NO alpha_6!)
# =============================================================================


def check_alpha6_redundancy(R: Sequence[Sequence[Sequence[Any]]]) -> None:
    """Verify alpha_6 = 5 + 4 h1^T h1 + h2^T h2 + 2 h1^T h3 + h1^T L_4 h1 directly on R_0..R_6."""
    u = len(R[0]) - 1
    z = zero_of(R[0][0][0])
    o = one_of(R[0][0][0])
    L4 = [row[:u] for row in R[4][:u]]
    h1 = [R[3][i][u] for i in range(u)]
    h2 = [R[4][i][u] for i in range(u)]
    m5 = [R[5][i][u] for i in range(u)]
    L4_h1 = mat_vec(L4, h1)
    h3 = [m5[i] - (L4_h1[i] + 2 * h1[i]) for i in range(u)]
    rhs = (
        5 * o
        + 4 * vec_dot(h1, h1)
        + vec_dot(h2, h2)
        + 2 * vec_dot(h1, h3)
        + vec_dot(h1, L4_h1)
    )
    require(R[6][u][u] == rhs, "alpha_6 redundancy identity failed")


def decode_partial_depth6(
    R0_to_R5: Sequence[Sequence[Sequence[Any]]],
    m6: Sequence[Any],
) -> List[List[Any]]:
    """Exact Claim C rational decoder taking STRICTLY (R_0..R_5, m_6) — zero access to L_6 or alpha_6.

    Works over both Q (Fraction) and Q(i) (QGauss). Raises ValueError on singular A,
    inconsistent non-square characteristic polynomial, or singular Krylov matrix K(M, z).
    """
    require(len(R0_to_R5) == 6, "Expected exactly R_0 through R_5")
    u = len(R0_to_R5[0]) - 1
    require(len(m6) == u, "m6 length mismatch")
    sample = m6[0]
    z = zero_of(sample)
    o = one_of(sample)

    # Convert to field type (Fraction if int, else keep Fraction/QGauss)
    def lift(x: Any) -> Any:
        if isinstance(x, QGauss):
            return x
        return Fraction(x)

    L4 = [[lift(R0_to_R5[4][i][j]) for j in range(u)] for i in range(u)]
    L5 = [[lift(R0_to_R5[5][i][j]) for j in range(u)] for i in range(u)]
    h1 = [lift(R0_to_R5[3][i][u]) for i in range(u)]
    h2 = [lift(R0_to_R5[4][i][u]) for i in range(u)]
    m5 = [lift(R0_to_R5[5][i][u]) for i in range(u)]
    m6f = [lift(x) for x in m6]
    zf = zero_of(m6f[0])
    of = one_of(m6f[0])

    # Peel h_3 and b = h_4 using only R_0..R_5 and m_6
    L4_h1 = mat_vec(L4, h1)
    h3 = [m5[i] - (L4_h1[i] + 2 * h1[i]) for i in range(u)]
    L4_h2 = mat_vec(L4, h2)
    L5_h1 = mat_vec(L5, h1)
    b = [m6f[i] - (L4_h2[i] + 3 * h2[i]) - L5_h1[i] for i in range(u)]

    # Form residuals A = X X^T and B = X T_u X^T + b (X e_1)^T + (X e_1) b^T
    pref = [h1, h2, h3, b]
    A = [[L4[i][j] - (of if i == j else zf) - sum((pref[c][i] * pref[c][j] for c in range(4)), zf) for j in range(u)] for i in range(u)]
    B = [
        [
            L5[i][j]
            - sum((pref[c][i] * pref[c + 1][j] + pref[c + 1][i] * pref[c][j] for c in range(3)), zf)
            for j in range(u)
        ]
        for i in range(u)
    ]

    try:
        Q = mat_inv_field(A)
    except ValueError as exc:
        raise ValueError("Singular tail Gram matrix A.") from exc

    # Build 2u x 2u observable matrix N = [[Q B, -Q b e_0^T], [e_0 b^T, T_u]]
    QB = mat_mul(Q, B)
    Qb = mat_vec(Q, b)
    Tu = mat_path(u, of, zf)
    N = [[zf] * (2 * u) for _ in range(2 * u)]
    for i in range(u):
        for j in range(u):
            N[i][j] = QB[i][j]
            N[u + i][u + j] = Tu[i][j]
        N[i][u] = -Qb[i]
        N[u][i] = b[i]

    # Exact monic square root of chi_N(t) = p(t)^2 (dividing only by 2)
    chi = charpoly_faddeev(N)  # length 2u + 1, leading 1
    p = [of]
    for k in range(1, u + 1):
        cross = sum((p[j] * p[k - j] for j in range(1, k)), zf)
        p.append((chi[k] - cross) / 2)
    # Verify exact square p(t)^2 == chi(t)
    for k in range(2 * u + 1):
        prod_k = sum((p[j] * p[k - j] for j in range(max(0, k - u), min(u, k) + 1)), zf)
        if prod_k != chi[k]:
            raise ValueError("Characteristic polynomial is not a perfect square.")

    # Expand d_u(t) - p(t) in monic path polynomial basis {d_0, ..., d_{u-1}}
    # Store polynomials low-to-high degree: d_j[r] = coeff of t^r
    basis: List[List[Any]] = [[of], [zf, of]]
    for j in range(2, u + 1):
        prev1 = basis[-1]
        prev2 = basis[-2]
        cur = [zf] * (j + 1)
        for r in range(len(prev1)):
            cur[r + 1] = cur[r + 1] + prev1[r]
        for r in range(len(prev2)):
            cur[r] = cur[r] - prev2[r]
        basis.append(cur)
    p_low = list(reversed(p))  # degree 0..u
    delta = [basis[u][r] - p_low[r] for r in range(u + 1)]
    require(delta[u] == zf, "Non-monic p(t)")
    z_vec: List[Any] = []
    for k in range(u - 1, -1, -1):
        zk = delta[k]
        z_vec.append(zk)
        for r in range(k + 1):
            delta[r] = delta[r] - zk * basis[k][r]
    require(all(c == zf for c in delta), "Path-basis expansion residual nonzero")

    # Build M_u(z) = T_u + e_0 z^T + z e_0^T and Krylov matrix K(M_u(z), z)
    Mz = [row[:] for row in Tu]
    for j in range(u):
        Mz[0][j] = Mz[0][j] + z_vec[j]
        Mz[j][0] = Mz[j][0] + z_vec[j]
    Kz = krylov_matrix(Mz, z_vec)
    try:
        Kz_inv = mat_inv_field(Kz)
    except ValueError as exc:
        raise ValueError("Singular Krylov matrix K(M, z).") from exc

    W = mat_mul(B, Q)
    Kb = krylov_matrix(W, b)
    X = mat_mul(Kb, Kz_inv)
    return [[h1[i], h2[i], h3[i], b[i]] + X[i] for i in range(u)]


# =============================================================================
# 3. Direct Exact Integer DF_5 Jacobian Builder for Arbitrary Integer H
# =============================================================================


def build_DF5_int(h3: Sequence[int], X_tail: Sequence[Sequence[int]]) -> List[List[int]]:
    """Exact u(u+1) x u(u+1) integer Jacobian matrix of (A_5, B_5) w.r.t. X_tail = [h_4, ..., h_{u+4}]."""
    u = len(X_tail)
    n_cols = u + 1
    dim = u * n_cols
    pairs = [(a, b) for a in range(u) for b in range(a, u)]
    half = len(pairs)
    require(2 * half == dim, "dimension mismatch")
    J = [[0] * dim for _ in range(dim)]
    for i in range(u):
        for j in range(n_cols):
            col = i * n_cols + j
            # Derivative of A_5 = X X^T w.r.t. X_{i,j}: E_{i,j} X^T + X E_{j,i}
            for r_idx, (a, b) in enumerate(pairs):
                valA = 0
                if a == i:
                    valA += X_tail[b][j]
                if b == i:
                    valA += X_tail[a][j]
                J[r_idx][col] = valA
                # Derivative of B_5 = X T_{u+1} X^T + h_3 (X e_0)^T + (X e_0) h_3^T
                # = (E_{i,j} T X^T + X T E_{j,i}) + (if j==0 then h3 e_i^T + e_i h3^T else 0)
                valB = 0
                if a == i:
                    if j > 0:
                        valB += X_tail[b][j - 1]
                    if j + 1 < n_cols:
                        valB += X_tail[b][j + 1]
                    if j == 0:
                        valB += h3[b]
                if b == i:
                    if j > 0:
                        valB += X_tail[a][j - 1]
                    if j + 1 < n_cols:
                        valB += X_tail[a][j + 1]
                    if j == 0:
                        valB += h3[a]
                J[half + r_idx][col] = valB
    return J


# =============================================================================
# 4. Claim E Unified All-u >= 2 Positive Integer Householder Certificates
# =============================================================================


def make_claimE_pair(u: int) -> Tuple[List[List[int]], List[List[int]], List[int]]:
    """Construct unified Claim E positive integer pair (H, H') and scaled normal 5n for u >= 2."""
    require(u >= 2, "Claim E requires u >= 2")
    X = [[25 if i == j else 20 for j in range(u)] for i in range(u)]
    Xp = []
    for i in range(u):
        row = []
        for j in range(u):
            if j == 0:
                row.append(31 if i == 0 else (32 if i == 1 else 28))
            elif j == 1:
                row.append(8 if i == 0 else (1 if i == 1 else 4))
            else:
                row.append(25 if i == j else 20)
        Xp.append(row)
    z5 = ([6, 3, 10] + [0] * u)[:u]
    b = [sum(X[i][k] * z5[k] for k in range(u)) // 5 for i in range(u)]
    H = [[5, 5, b[i], b[i]] + X[i] for i in range(u)]
    Hp = [[5, 5, b[i], b[i]] + Xp[i] for i in range(u)]
    n5 = [-5] + z5
    return H, Hp, n5


def verify_claimE_all_u() -> List[Dict[str, Any]]:
    records: List[Dict[str, Any]] = []
    for u in range(2, 17):
        H, Hp, n5 = make_claimE_pair(u)
        require(H != Hp, f"Claim E identical pair at u={u}")
        min_H = min(v for row in H for v in row)
        min_Hp = min(v for row in Hp for v in row)
        require(min_H >= 1 and min_Hp >= 1, f"Claim E non-positive entry at u={u}")

        R = observe_exact(H, 6)
        Rp = observe_exact(Hp, 6)
        check_alpha6_redundancy(R)
        check_alpha6_redundancy(Rp)

        for k in range(6):
            require(R[k] == Rp[k], f"Claim E R_{k} mismatch at u={u}")
        m6_1 = [R[6][i][u] for i in range(u)]
        m6_2 = [Rp[6][i][u] for i in range(u)]
        require(m6_1 == m6_2, f"Claim E m_6 mismatch at u={u}")
        require(R[6][u][u] == Rp[6][u][u], f"Claim E alpha_6 mismatch at u={u}")

        gap = R[6][0][0] - Rp[6][0][0]
        expected_gap = 168 if u == 2 else (744 if u == 3 else 1224)
        require(gap == expected_gap, f"Claim E L6 gap mismatch at u={u}: {gap} != {expected_gap}")

        # Verify U_reg membership (det A, lambda, beta) for BOTH H and Hp
        b = [Fraction(H[i][3]) for i in range(u)]
        Tu = mat_path(u, Fraction(1), Fraction(0))
        expected_beta = Fraction(-3 if u == 2 else -19, 5)
        expected_lam = Fraction(14 if u == 2 else 34, 5)
        expected_detX = (5 ** u) * (1 + 4 * u)
        for tag, Mmat, sgn in (("H", H, 1), ("Hp", Hp, -1)):
            X_int = [row[4:] for row in Mmat]
            detX = bareiss_det_int(X_int)
            require(detX == sgn * expected_detX, f"Claim E detX mismatch on {tag} at u={u}")
            Xf = [[Fraction(v) for v in row] for row in X_int]
            Af = mat_mul(Xf, mat_transpose(Xf))
            Qf = mat_inv_field(Af)
            x1 = [Xf[i][0] for i in range(u)]
            Bf = mat_add(
                mat_mul(Xf, mat_mul(Tu, mat_transpose(Xf))),
                mat_add(outer_prod(b, x1), outer_prod(x1, b)),
            )
            Qb = mat_vec(Qf, b)
            lam = Fraction(1) + vec_dot(b, Qb)
            QB = mat_mul(Qf, Bf)
            trQB = sum((QB[i][i] for i in range(u)), Fraction(0))
            c = [b[i] - mat_vec(Bf, Qb)[i] for i in range(u)]
            beta = lam * trQB / 2 + vec_dot(c, Qb)
            require(lam == expected_lam, f"Claim E lambda mismatch on {tag} at u={u}")
            require(beta == expected_beta, f"Claim E beta mismatch on {tag} at u={u}")
            # Verify Y * (5 n) == 0
            Y_int = [row[3:] for row in Mmat]
            require(mat_vec(Y_int, n5) == [0] * u, f"Claim E normal check failed on {tag} at u={u}")

        # Verify exact Bareiss determinant of cyclic-normal Krylov matrix K(S_E, 5n) != 0
        S_E = mat_path(u + 1, 1, 0)
        S_E[0][0] = 1
        det_Kn = bareiss_det_int(krylov_matrix(S_E, n5))
        require(det_Kn != 0, f"Claim E normal not cyclic at u={u}")

        # Verify Claim C decoder explicitly rejects the ambiguous pair with singular Krylov
        rejected = False
        try:
            decode_partial_depth6(R[:6], m6_1)
        except ValueError as exc:
            if "Singular Krylov" in str(exc):
                rejected = True
        require(rejected, f"Claim E pair at u={u} was NOT rejected as singular Krylov")

        rec: Dict[str, Any] = {
            "u": u,
            "L": u + 4,
            "ambient_dim": 3 * u + 5,
            "min_entry_H": min_H,
            "min_entry_Hp": min_Hp,
            "det_X_abs": str(expected_detX),
            "lambda": f"{expected_lam.numerator}/{expected_lam.denominator}",
            "beta": f"{expected_beta.numerator}/{expected_beta.denominator}",
            "L6_11_gap": gap,
            "cyclic_normal_krylov_det_nonzero": True,
            "cyclic_normal_krylov_det_bits": abs(det_Kn).bit_length(),
            "claimC_rejected_singular_krylov": True,
        }

        # Direct exact fraction-free Bareiss det DF_5(H) and det DF_5(H') for u = 2..6
        if u <= 6:
            h3 = [H[i][2] for i in range(u)]
            d1 = bareiss_det_int(build_DF5_int(h3, [row[3:] for row in H]))
            d2 = bareiss_det_int(build_DF5_int(h3, [row[3:] for row in Hp]))
            require(d1 != 0 and d2 != 0, f"Direct Bareiss DF_5 vanished at u={u}")
            expected_sign = -1 if (u + 1) % 2 == 1 else 1
            require(
                d2 == expected_sign * d1,
                f"Direct Bareiss DF_5 sign/magnitude mismatch at u={u}: d1={d1}, d2={d2}",
            )
            rec["direct_bareiss_det_DF5_H"] = str(d1)
            rec["direct_bareiss_det_DF5_Hp"] = str(d2)

        records.append(rec)
    return records


def verify_alt_perm_family() -> Dict[str, Any]:
    """Independent cross-check of an alternative {1,2}-entry permutation Householder family for u = 3..12."""
    checked = []
    for u in range(3, 13):
        S = [[2 if i == j else 1 for j in range(u)] for i in range(u)]
        h1 = [2 if i == 0 else 1 for i in range(u)]
        h2 = [1] * u
        b = [S[i][2] for i in range(u)]
        Xp = [[S[i][1 if j == 0 else (0 if j == 1 else j)] for j in range(u)] for i in range(u)]
        H1 = [[h1[i], h2[i], b[i], b[i]] + S[i] for i in range(u)]
        H2 = [[h1[i], h2[i], b[i], b[i]] + Xp[i] for i in range(u)]
        require(H1 != H2 and min(v for r in H1 for v in r) == 1 and min(v for r in H2 for v in r) == 1, f"perm u={u}")
        R1, R2 = observe_exact(H1, 6), observe_exact(H2, 6)
        for k in range(6):
            require(R1[k] == R2[k], f"perm R_{k} mismatch u={u}")
        require([R1[6][i][u] for i in range(u)] == [R2[6][i][u] for i in range(u)], f"perm m6 mismatch u={u}")
        require(R1[6][u][u] == R2[6][u][u], f"perm alpha6 mismatch u={u}")
        gap = R1[6][0][2] - R2[6][0][2]
        require(gap == (2 if u == 3 else 1), f"perm L6 gap mismatch u={u}: {gap}")
        checked.append(u)
    return {"u_range": checked, "count": len(checked), "all_passed": True}


# =============================================================================
# 5. Claim C Comprehensive Exact Battery (Positive, Signed, Sparse, Q(i), Adversarial)
# =============================================================================


def verify_claimC_battery() -> Dict[str, Any]:
    # 5a. Exact reproduction of 27/27 positive trials (u=2..10, seed 25558672)
    rng_ref = random.Random(25558672)
    ref_passed = 0
    for u in range(2, 11):
        for _ in range(3):
            H = [[rng_ref.randint(1, 20) for _ in range(u + 4)] for _ in range(u)]
            R = observe_exact(H, 6)
            check_alpha6_redundancy(R)
            m6 = [R[6][i][u] for i in range(u)]
            rec = decode_partial_depth6(R[:6], m6)
            expected = [[Fraction(v) for v in row] for row in H]
            require(rec == expected, f"Claim C ref positive failed at u={u}")
            ref_passed += 1

    # 5b. Fresh independent seed 20261223 on signed integers (u=2..10, 27/27)
    rng_sgn = random.Random(20261223)
    sgn_passed = 0
    for u in range(2, 11):
        for _ in range(3):
            H = [[rng_sgn.randint(-15, 15) for _ in range(u + 4)] for _ in range(u)]
            R = observe_exact(H, 6)
            check_alpha6_redundancy(R)
            m6 = [R[6][i][u] for i in range(u)]
            rec = decode_partial_depth6(R[:6], m6)
            expected = [[Fraction(v) for v in row] for row in H]
            require(rec == expected, f"Claim C signed failed at u={u}")
            sgn_passed += 1

    # 5c. Sparse unit-triangular witnesses (X = I_u, b = e_1, h_1=h_2=h_3=0) for u=2..10
    wit_passed = 0
    for u in range(2, 11):
        H = [[0, 0, 0, 1 if i == 0 else 0] + [1 if i == j else 0 for j in range(u)] for i in range(u)]
        R = observe_exact(H, 6)
        check_alpha6_redundancy(R)
        m6 = [R[6][i][u] for i in range(u)]
        rec = decode_partial_depth6(R[:6], m6)
        expected = [[Fraction(v) for v in row] for row in H]
        require(rec == expected, f"Claim C unit witness failed at u={u}")
        wit_passed += 1

    # 5d. Complex Gaussian rationals Q(i) (u=2..6), INCLUDING CE-6 (X=I_u, b=i*e_1 where lambda=0!)
    rng_c = random.Random(424242)
    qi_passed = 0
    ce6_passed = 0
    for u in range(2, 7):
        # CE-6: X = I_u, b = i * e_1 -> det(A) = 1, lambda = 1 + i^2 = 0 (outside U_reg, inside U_C!)
        H_ce6 = [
            [QGauss(0), QGauss(0), QGauss(0), QGauss(0, 1) if i == 0 else QGauss(0)]
            + [QGauss(1) if i == j else QGauss(0) for j in range(u)]
            for i in range(u)
        ]
        R_ce6 = observe_exact(H_ce6, 6)
        check_alpha6_redundancy(R_ce6)
        m6_ce6 = [R_ce6[6][i][u] for i in range(u)]
        rec_ce6 = decode_partial_depth6(R_ce6[:6], m6_ce6)
        require(rec_ce6 == H_ce6, f"Claim C CE-6 Q(i) failed at u={u}")
        ce6_passed += 1
        qi_passed += 1

        # Random complex Gaussian rational matrix
        H_c = [
            [QGauss(rng_c.randint(-5, 5), rng_c.randint(-5, 5)) for _ in range(u + 4)]
            for _ in range(u)
        ]
        R_c = observe_exact(H_c, 6)
        check_alpha6_redundancy(R_c)
        m6_c = [R_c[6][i][u] for i in range(u)]
        rec_c = decode_partial_depth6(R_c[:6], m6_c)
        require(rec_c == H_c, f"Claim C random Q(i) failed at u={u}")
        qi_passed += 1

    # 5e. Explicit adversarial rejections
    adv_singular_A = 0
    for u in (2, 3, 4):
        H_sing = [[1, 2, 3, 4] + [0] * u for _ in range(u)]
        R_sing = observe_exact(H_sing, 6)
        m6_sing = [R_sing[6][i][u] for i in range(u)]
        caught = False
        try:
            decode_partial_depth6(R_sing[:6], m6_sing)
        except ValueError as exc:
            if "Singular tail Gram" in str(exc):
                caught = True
        require(caught, f"Singular A not rejected at u={u}")
        adv_singular_A += 1

    adv_tampered_m6 = 0
    for u in (2, 3, 4):
        H = [[1 + i, 2 + i, 3, 1 if i == 0 else 2] + [3 if i == j else 1 for j in range(u)] for i in range(u)]
        R = observe_exact(H, 6)
        bad_m6 = [R[6][i][u] + (1 if i == 0 else 0) for i in range(u)]
        caught = False
        try:
            rec_bad = decode_partial_depth6(R[:6], bad_m6)
            # Even if miraculously square, ambient replay MUST fail!
            R_bad = observe_exact(rec_bad, 6)
            if R_bad[:6] != [[[Fraction(v) for v in r] for r in blk] for blk in R[:6]]:
                caught = True
        except ValueError:
            caught = True
        require(caught, f"Tampered m6 not rejected at u={u}")
        adv_tampered_m6 += 1

    # CE-8 (v3 u=3 Householder pair) MUST be rejected with Singular Krylov
    H_ce8 = [[1, 2, 3, 12, 8, 5, 5], [2, 1, 2, 10, 5, 4, 6], [3, 2, 1, 10, 4, 6, 5]]
    R_ce8 = observe_exact(H_ce8, 6)
    ce8_rejected = False
    try:
        decode_partial_depth6(R_ce8[:6], [R_ce8[6][i][3] for i in range(3)])
    except ValueError as exc:
        if "Singular Krylov" in str(exc):
            ce8_rejected = True
    require(ce8_rejected, "CE-8 not rejected as singular Krylov")

    return {
        "positive_ref_seed_25558672_u2_to_10": f"{ref_passed}/27",
        "signed_fresh_seed_20261223_u2_to_10": f"{sgn_passed}/27",
        "sparse_unit_witness_u2_to_10": f"{wit_passed}/9",
        "complex_Q_i_u2_to_6_total": f"{qi_passed}/10",
        "complex_CE6_lambda_zero_u2_to_6": f"{ce6_passed}/5",
        "adversarial_singular_A_rejected": f"{adv_singular_A}/3",
        "adversarial_tampered_m6_rejected": f"{adv_tampered_m6}/3",
        "adversarial_CE8_singular_krylov_rejected": True,
        "alpha6_redundancy_verified_on_all_instances": True,
    }


# =============================================================================
# 6. Exact Algebraic Structure Checks (Claim A Quadrics & Claim D GL_u Equivariance)
# =============================================================================


def verify_algebraic_structure() -> Dict[str, Any]:
    # 6a. Claim A quadric-pencil isotropy bijection & witness D^{-1} E = diag(T_u, T_{u+1}) (u=2..8)
    rng = random.Random(77777)
    pencil_checked = []
    for u in range(2, 9):
        a = [Fraction(rng.randint(-5, 5)) for _ in range(u)]
        Y = [[Fraction(rng.randint(-5, 5)) for _ in range(u + 1)] for _ in range(u)]
        Tu1 = mat_path(u + 1, Fraction(1), Fraction(0))
        A5 = mat_mul(Y, mat_transpose(Y))
        y0 = [Y[i][0] for i in range(u)]
        B5 = mat_add(mat_mul(Y, mat_mul(Tu1, mat_transpose(Y))), mat_add(outer_prod(a, y0), outer_prod(y0, a)))

        D = [[Fraction(0)] * (2 * u + 1) for _ in range(2 * u + 1)]
        E = [[Fraction(0)] * (2 * u + 1) for _ in range(2 * u + 1)]
        for i in range(u):
            for j in range(u):
                D[i][j] = -A5[i][j]
                E[i][j] = -B5[i][j]
            E[i][u] = a[i]
            E[u][i] = a[i]
        for i in range(u + 1):
            D[u + i][u + i] = Fraction(1)
            for j in range(u + 1):
                E[u + i][u + j] = Tu1[i][j]
        ZY = [[Fraction(1) if i == j else Fraction(0) for j in range(u)] for i in range(u)] + mat_transpose(Y)
        zero_uu = [[Fraction(0)] * u for _ in range(u)]
        require(mat_mul(mat_transpose(ZY), mat_mul(D, ZY)) == zero_uu, f"Z^T D Z != 0 at u={u}")
        require(mat_mul(mat_transpose(ZY), mat_mul(E, ZY)) == zero_uu, f"Z^T E Z != 0 at u={u}")

        # Witness a=0, Y0=[I_u | 0] -> D_0^{-1} E_0 = diag(T_u, T_{u+1})
        Tu = mat_path(u, Fraction(1), Fraction(0))
        D0 = [[Fraction(-1) if (i == j and i < u) else (Fraction(1) if (i == j and i >= u) else Fraction(0)) for j in range(2 * u + 1)] for i in range(2 * u + 1)]
        E0 = [[(-Tu[i][j] if (i < u and j < u) else (Tu1[i - u][j - u] if (i >= u and j >= u) else Fraction(0))) for j in range(2 * u + 1)] for i in range(2 * u + 1)]
        D0E0 = mat_mul(D0, E0)
        for i in range(2 * u + 1):
            for j in range(2 * u + 1):
                exp = Tu[i][j] if (i < u and j < u) else (Tu1[i - u][j - u] if (i >= u and j >= u) else Fraction(0))
                require(D0E0[i][j] == exp, f"Witness D0^-1 E0 mismatch at u={u}")
        pencil_checked.append(u)

    # 6b. Claim D GL_u(Q) equivariance on non-orthogonal invertible G (u=2..6)
    gl_checked = []
    for u in range(2, 7):
        # Upper-triangular + shear G in GL_u(Q) (explicitly non-orthogonal!)
        G = [[Fraction(2 if i == j else (1 if i < j else (3 if i == u - 1 and j == 0 else 0))) for j in range(u)] for i in range(u)]
        _ = mat_inv_field(G)  # certifies G in GL_u(Q)
        a = [Fraction(rng.randint(-4, 4)) for _ in range(u)]
        Y = [[Fraction(rng.randint(-4, 4)) for _ in range(u + 1)] for _ in range(u)]
        Tu1 = mat_path(u + 1, Fraction(1), Fraction(0))
        y0 = [Y[i][0] for i in range(u)]
        A5 = mat_mul(Y, mat_transpose(Y))
        B5 = mat_add(mat_mul(Y, mat_mul(Tu1, mat_transpose(Y))), mat_add(outer_prod(a, y0), outer_prod(y0, a)))

        Ga = mat_vec(G, a)
        GY = mat_mul(G, Y)
        Gy0 = [GY[i][0] for i in range(u)]
        A5_G = mat_mul(GY, mat_transpose(GY))
        B5_G = mat_add(mat_mul(GY, mat_mul(Tu1, mat_transpose(GY))), mat_add(outer_prod(Ga, Gy0), outer_prod(Gy0, Ga)))

        require(Gy0 == mat_vec(G, y0), f"GL_u b-equivariance failed at u={u}")
        require(A5_G == mat_mul(G, mat_mul(A5, mat_transpose(G))), f"GL_u A5-equivariance failed at u={u}")
        require(B5_G == mat_mul(G, mat_mul(B5, mat_transpose(G))), f"GL_u B5-equivariance failed at u={u}")
        gl_checked.append(u)

    return {
        "quadric_pencil_bijection_and_witness_u": pencil_checked,
        "GL_u_equivariance_nonorthogonal_u": gl_checked,
    }


# =============================================================================
# 7. AST Self-Audit (Zero assert, Zero float, Pure Stdlib) & 6 Live Tamper Tests
# =============================================================================


def check_ast_hygiene() -> Dict[str, Any]:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    require(len(asserts) == 0, f"Found {len(asserts)} forbidden assert statements")
    float_calls = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in {"float", "complex"}
    ]
    require(len(float_calls) == 0, f"Found {len(float_calls)} forbidden float/complex calls")
    float_lits = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Constant) and isinstance(n.value, (float, complex))
    ]
    require(len(float_lits) == 0, f"Found {len(float_lits)} forbidden float/complex literals")
    allowed_imports = {"__future__", "ast", "fractions", "json", "pathlib", "random", "sys", "typing"}
    found_imports = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            for alias in n.names:
                found_imports.add(alias.name.split(".")[0])
        elif isinstance(n, ast.ImportFrom) and n.module:
            found_imports.add(n.module.split(".")[0])
    extra = found_imports - allowed_imports
    require(not extra, f"Unexpected non-stdlib imports: {sorted(extra)}")
    return {
        "assert_count": 0,
        "float_call_or_literal_count": 0,
        "stdlib_imports_only": sorted(found_imports),
    }


def run_live_tamper_tests() -> int:
    passed = 0
    # Tamper 1: Forged alpha_6 value MUST fail check_alpha6_redundancy
    H = [[1, 2, 3, 4, 5, 6], [2, 1, 1, 2, 3, 4]]
    R = observe_exact(H, 6)
    R_tamper = [[[v for v in row] for row in blk] for blk in R]
    R_tamper[6][2][2] += 1
    try:
        check_alpha6_redundancy(R_tamper)
    except RuntimeError:
        passed += 1
    else:
        raise RuntimeError("Tamper 1 (alpha_6) not caught")

    # Tamper 2: Forged singular matrix inversion MUST fail
    try:
        mat_inv_field([[Fraction(1), Fraction(2)], [Fraction(2), Fraction(4)]])
    except ValueError:
        passed += 1
    else:
        raise RuntimeError("Tamper 2 (singular inverse) not caught")

    # Tamper 3: Forged Claim E entry flip MUST break R_0..R_5 equality
    H_e, Hp_e, _ = make_claimE_pair(3)
    Hp_forged = [row[:] for row in Hp_e]
    Hp_forged[0][4] += 1
    R_e, R_f = observe_exact(H_e, 6), observe_exact(Hp_forged, 6)
    require(R_e[:6] != R_f[:6], "Tamper 3 (forged Claim E) did not break R_0..R_5")
    passed += 1

    # Tamper 4: Claim C MUST reject wrong-length moments
    try:
        decode_partial_depth6(R[:5], [R[6][0][2], R[6][1][2]])
    except RuntimeError:
        passed += 1
    else:
        raise RuntimeError("Tamper 4 (short moment list) not caught")

    # Tamper 5: Bareiss on singular matrix MUST return 0
    require(bareiss_det_int([[1, 2, 3], [4, 5, 6], [7, 8, 9]]) == 0, "Tamper 5 failed")
    passed += 1

    # Tamper 6: QGauss division by zero MUST raise ZeroDivisionError
    try:
        _ = QGauss(1, 0) / QGauss(0, 0)
    except ZeroDivisionError:
        passed += 1
    else:
        raise RuntimeError("Tamper 6 (QGauss div0) not caught")

    require(passed == 6, "Expected 6/6 tamper tests")
    return passed


def main() -> None:
    write_json = "--write-json" in sys.argv
    ast_res = check_ast_hygiene()
    tamper_passed = run_live_tamper_tests()
    claimE_recs = verify_claimE_all_u()
    perm_res = verify_alt_perm_family()
    claimC_res = verify_claimC_battery()
    alg_res = verify_algebraic_structure()

    payload: Dict[str, Any] = {
        "schema": "depth_five_v4_exact_verification",
        "ast_hygiene": ast_res,
        "live_tamper_tests_rejected": f"{tamper_passed}/6",
        "claim_C_partial_depth6_battery": claimC_res,
        "claim_E_unified_all_u_certificates": claimE_recs,
        "claim_E_alt_permutation_crosscheck": perm_res,
        "claims_A_D_exact_algebraic_structure": alg_res,
    }

    root = Path(__file__).resolve().parents[1]
    out_path = root / "data" / "depth_five_v4_verification.json"
    serialized = json.dumps(payload, indent=2) + "\n"
    if write_json:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(serialized, encoding="utf-8")
    else:
        require(out_path.is_file(), f"Missing canonical JSON artifact: {out_path}")
        actual = out_path.read_text(encoding="utf-8")
        require(actual == serialized, f"JSON parity mismatch against {out_path}")

    print(
        "[PASS] verify_depth_five_v4.py: Claim C (27/27 ref + 27/27 signed + 9/9 sparse + 10/10 Q(i) incl. 5/5 CE-6 + adversarial rejections), "
        f"Claim E (15/15 u=2..16 + direct Bareiss DF_5 u=2..6 + 10/10 perm cross-check), "
        f"Claim A/D exact algebraic checks, AST hygiene (0 assert/0 float), {tamper_passed}/6 tamper tests."
    )


if __name__ == "__main__":
    main()
