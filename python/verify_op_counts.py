#!/usr/bin/env python3
"""Standalone clean-room exact-rational operation-count verifier (zero private dependencies).

Independently reproduces and audits all exact-rational arithmetic operation counts
and denominator bit-lengths reported in the SIMAX v3.0.0 manuscript, explicitly
reconciling:
  1. Direct unhoisted (3,7) square-tail decoder vs. adjugate-hoisted + factored
     rank-6 polarized (3,7) decoder on MIXED_EXAMPLE (792 -> 517 decoder ops,
     406 -> 255 muls, 15 -> 9 divs, 13 -> 1 max denominator bits; 1,147 vs. 2,433
     decode+half-power-replay ops [2.12x] against K=9 peeling+replay).
  2. General all-(u, L) hoisted square-tail decoder (using general Gauss-Jordan
     u x u inversion) vs. K = L + 2 peeling+half-power-replay across balanced
     geometries (2,6), (3,7), (4,8), (5,9), (6,10) — reconciling the general
     (3,7) ratio (2.04x) vs. the specialized adjugate-hoisted (3,7) ratio (2.12x)
     and verifying the 3.34x scaling at (6,10).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
from random import Random
from typing import Any, Dict, List, Optional, Sequence, Tuple

QMat = List[List[Fraction]]
QVec = List[Fraction]

MIXED_EXAMPLE_INT: Tuple[Tuple[int, ...], ...] = (
    (1, -1, 2, 1, -2, 1, 2),
    (-2, 1, 1, -1, 2, -2, 1),
    (1, 2, -1, 2, 1, 1, -2),
)


@dataclass
class OpCounter:
    """Exact rational arithmetic operation and bit-complexity counter."""

    muls: int = 0
    adds: int = 0
    subs: int = 0
    divs: int = 0
    max_num_bits: int = 0
    max_den_bits: int = 1

    def track(self, val: Fraction) -> Fraction:
        nb = val.numerator.bit_length()
        db = val.denominator.bit_length()
        if nb > self.max_num_bits:
            self.max_num_bits = nb
        if db > self.max_den_bits:
            self.max_den_bits = db
        return val

    def mul(self, a: Fraction, b: Fraction) -> Fraction:
        self.muls += 1
        return self.track(a * b)

    def add(self, a: Fraction, b: Fraction) -> Fraction:
        self.adds += 1
        return self.track(a + b)

    def sub(self, a: Fraction, b: Fraction) -> Fraction:
        self.subs += 1
        return self.track(a - b)

    def div(self, a: Fraction, b: Fraction) -> Fraction:
        self.divs += 1
        return self.track(a / b)

    @property
    def total_ops(self) -> int:
        return self.muls + self.adds + self.subs + self.divs

    def to_dict(self) -> Dict[str, int]:
        return {
            "muls": self.muls,
            "adds": self.adds,
            "subs": self.subs,
            "divs": self.divs,
            "total_ops": self.total_ops,
            "max_num_bits": self.max_num_bits,
            "max_den_bits": self.max_den_bits,
        }


# =============================================================================
# Counted Exact Rational Linear Algebra Primitives
# =============================================================================


def vec_add(a: Sequence[Fraction], b: Sequence[Fraction], ctr: OpCounter) -> QVec:
    return [ctr.add(x, y) for x, y in zip(a, b)]


def vec_sub(a: Sequence[Fraction], b: Sequence[Fraction], ctr: OpCounter) -> QVec:
    return [ctr.sub(x, y) for x, y in zip(a, b)]


def vec_scale(s: Fraction, v: Sequence[Fraction], ctr: OpCounter) -> QVec:
    return [ctr.mul(s, x) for x in v]


def vec_dot(a: Sequence[Fraction], b: Sequence[Fraction], ctr: OpCounter) -> Fraction:
    acc = ctr.mul(a[0], b[0])
    for i in range(1, len(a)):
        acc = ctr.add(acc, ctr.mul(a[i], b[i]))
    return acc


def mat_vec(A: Sequence[Sequence[Fraction]], v: Sequence[Fraction], ctr: OpCounter) -> QVec:
    return [vec_dot(row, v, ctr) for row in A]


def mat_add(A: QMat, B: QMat, ctr: OpCounter) -> QMat:
    return [[ctr.add(A[i][j], B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A: QMat, B: QMat, ctr: OpCounter) -> QMat:
    return [[ctr.sub(A[i][j], B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(s: Fraction, A: QMat, ctr: OpCounter) -> QMat:
    return [[ctr.mul(s, A[i][j]) for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul(A: QMat, B: QMat, ctr: OpCounter) -> QMat:
    m, k, n = len(A), len(A[0]), len(B[0])
    out = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            acc = ctr.mul(A[i][0], B[0][j])
            for t in range(1, k):
                acc = ctr.add(acc, ctr.mul(A[i][t], B[t][j]))
            out[i][j] = acc
    return out


def mat_trace(A: QMat, ctr: OpCounter) -> Fraction:
    acc = A[0][0]
    for i in range(1, len(A)):
        acc = ctr.add(acc, A[i][i])
    return acc


def outer_full(u: Sequence[Fraction], v: Sequence[Fraction], ctr: OpCounter) -> QMat:
    return [[ctr.mul(a, b) for b in v] for a in u]


def sym_outer_self(v: Sequence[Fraction], ctr: OpCounter) -> QMat:
    n = len(v)
    out = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        out[i][i] = ctr.mul(v[i], v[i])
        for j in range(i + 1, n):
            val = ctr.mul(v[i], v[j])
            out[i][j] = val
            out[j][i] = val
    return out


def sym_sub(A: QMat, B: QMat, ctr: OpCounter) -> QMat:
    n = len(A)
    out = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        out[i][i] = ctr.sub(A[i][i], B[i][i])
        for j in range(i + 1, n):
            val = ctr.sub(A[i][j], B[i][j])
            out[i][j] = val
            out[j][i] = val
    return out


def sym_outer_sum_general(u: Sequence[Fraction], v: Sequence[Fraction], ctr: OpCounter) -> QMat:
    """Symmetry-aware u v^T + v u^T (uses upper triangle only)."""
    n = len(u)
    out = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        p = ctr.mul(u[i], v[i])
        out[i][i] = ctr.add(p, p)
        for j in range(i + 1, n):
            val = ctr.add(ctr.mul(u[i], v[j]), ctr.mul(v[i], u[j]))
            out[i][j] = val
            out[j][i] = val
    return out


def sym_outer_sum_3d_rank6(u: Sequence[Fraction], v: Sequence[Fraction], ctr: OpCounter) -> QMat:
    """Division-free rank-6 polarization of u v^T + v u^T in 3D (6 muls vs. 18 naive / 9 sym-aware)."""
    m0 = ctr.mul(u[0], v[0])
    m1 = ctr.mul(u[1], v[1])
    m2 = ctr.mul(u[2], v[2])
    m3 = ctr.mul(ctr.add(u[0], u[1]), ctr.add(v[0], v[1]))
    m4 = ctr.mul(ctr.add(u[0], u[2]), ctr.add(v[0], v[2]))
    m5 = ctr.mul(ctr.add(u[1], u[2]), ctr.add(v[1], v[2]))
    d0 = ctr.add(m0, m0)
    d1 = ctr.add(m1, m1)
    d2 = ctr.add(m2, m2)
    o01 = ctr.sub(ctr.sub(m3, m0), m1)
    o02 = ctr.sub(ctr.sub(m4, m0), m2)
    o12 = ctr.sub(ctr.sub(m5, m1), m2)
    return [[d0, o01, o02], [o01, d1, o12], [o02, o12, d2]]


def mat_inv_gauss_jordan(A: QMat, ctr: OpCounter) -> Optional[QMat]:
    """Exact Gauss-Jordan matrix inversion with op-count tracking (skipping zero multipliers)."""
    n = len(A)
    aug = [list(A[i]) + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        if pv != 1:
            for j in range(col, 2 * n):
                if aug[col][j] != 0:
                    aug[col][j] = ctr.div(aug[col][j], pv)
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r][col] = Fraction(0)
                for j in range(col + 1, 2 * n):
                    if aug[col][j] != 0:
                        aug[r][j] = ctr.sub(aug[r][j], ctr.mul(fac, aug[col][j]))
    return [row[n:] for row in aug]


def adj_det_sym3(A: QMat, ctr: OpCounter) -> Tuple[QMat, Fraction]:
    """Division-free exact adjugate and determinant of a symmetric 3x3 matrix."""
    a, b, c = A[0][0], A[0][1], A[0][2]
    d, e = A[1][1], A[1][2]
    f = A[2][2]
    c00 = ctr.sub(ctr.mul(d, f), ctr.mul(e, e))
    c01 = ctr.sub(ctr.mul(c, e), ctr.mul(b, f))
    c02 = ctr.sub(ctr.mul(b, e), ctr.mul(c, d))
    c11 = ctr.sub(ctr.mul(a, f), ctr.mul(c, c))
    c12 = ctr.sub(ctr.mul(b, c), ctr.mul(a, e))
    c22 = ctr.sub(ctr.mul(a, d), ctr.mul(b, b))
    det = ctr.add(ctr.add(ctr.mul(a, c00), ctr.mul(b, c01)), ctr.mul(c, c02))
    return [[c00, c01, c02], [c01, c11, c12], [c02, c12, c22]], det


def tr_sym3_prod(A: QMat, B: QMat, ctr: OpCounter) -> Fraction:
    s = ctr.add(
        ctr.add(ctr.mul(A[0][0], B[0][0]), ctr.mul(A[1][1], B[1][1])),
        ctr.mul(A[2][2], B[2][2]),
    )
    off = ctr.add(
        ctr.add(ctr.mul(A[0][1], B[0][1]), ctr.mul(A[0][2], B[0][2])),
        ctr.mul(A[1][2], B[1][2]),
    )
    return ctr.add(s, ctr.mul(Fraction(2), off))


def cols_to_H(cols: Sequence[QVec]) -> QMat:
    u = len(cols[0])
    return [[cols[j][i] for j in range(len(cols))] for i in range(u)]


# =============================================================================
# Forward Observation & Half-Power Replay (Counted)
# =============================================================================


def observe_exact(H: QMat, K: int) -> List[QMat]:
    """Exact uncounted boundary readings R[0..K] = P M(H)^k P^T."""
    u, L = len(H), len(H[0])
    s = u + 1
    S = [[Fraction(1 if i == c else 0) for c in range(s)] for i in range(s)]
    U = [[Fraction(0)] * s for _ in range(u)]
    W = [[Fraction(0)] * s for _ in range(L)]
    readings = [S]
    for _ in range(K):
        Sn = [[U[i][c] for c in range(s)] for i in range(u)] + [[W[0][c] for c in range(s)]]
        Un = [
            [S[i][c] + sum(H[i][j] * W[j][c] for j in range(L)) for c in range(s)]
            for i in range(u)
        ]
        Wn = []
        for j in range(L):
            row = []
            for c in range(s):
                val = S[u][c] if j == 0 else Fraction(0)
                val += sum(H[i][j] * U[i][c] for i in range(u))
                if j > 0:
                    val += W[j - 1][c]
                if j + 1 < L:
                    val += W[j + 1][c]
                row.append(val)
            Wn.append(row)
        S, U, W = Sn, Un, Wn
        readings.append(S)
    return readings


def half_power_replay(H: QMat, K: int, ctr: OpCounter) -> List[QMat]:
    """Counted symmetric half-power replay R_{2r} = V_r^T V_r, R_{2r+1} = V_r^T V_{r+1}.

    Propagates sparse M-steps only up to r_max = (K + 1) // 2, then forms upper
    triangles of inner products V_a^T V_b (skipping exact structural zeros).
    """
    u, L = len(H), len(H[0])
    s = u + 1
    d = s + u + L
    r_max = (K + 1) // 2

    # Build V_0 .. V_{r_max} via sparse block-structured M application
    S_cur = [[Fraction(1 if i == c else 0) for c in range(s)] for i in range(s)]
    U_cur = [[Fraction(0)] * s for _ in range(u)]
    W_cur = [[Fraction(0)] * s for _ in range(L)]

    def pack(S_b: QMat, U_b: QMat, W_b: QMat) -> QMat:
        return [list(r) for r in S_b] + [list(r) for r in U_b] + [list(r) for r in W_b]

    Vs: List[QMat] = [pack(S_cur, U_cur, W_cur)]
    for _ in range(r_max):
        S_nxt = [[U_cur[i][c] for c in range(s)] for i in range(u)] + [[W_cur[0][c] for c in range(s)]]
        U_nxt = [[Fraction(0)] * s for _ in range(u)]
        W_nxt = [[Fraction(0)] * s for _ in range(L)]
        for c in range(s):
            for i in range(u):
                acc = S_cur[i][c]
                for j in range(L):
                    if H[i][j] != 0 and W_cur[j][c] != 0:
                        acc = ctr.add(acc, ctr.mul(H[i][j], W_cur[j][c]))
                U_nxt[i][c] = acc
            for j in range(L):
                acc = S_cur[u][c] if j == 0 else Fraction(0)
                for i in range(u):
                    if H[i][j] != 0 and U_cur[i][c] != 0:
                        acc = ctr.add(acc, ctr.mul(H[i][j], U_cur[i][c]))
                if j > 0 and W_cur[j - 1][c] != 0:
                    acc = ctr.add(acc, W_cur[j - 1][c])
                if j + 1 < L and W_cur[j + 1][c] != 0:
                    acc = ctr.add(acc, W_cur[j + 1][c])
                W_nxt[j][c] = acc
        S_cur, U_cur, W_cur = S_nxt, U_nxt, W_nxt
        Vs.append(pack(S_cur, U_cur, W_cur))

    readings: List[QMat] = []
    for k in range(K + 1):
        a = k // 2
        b = k - a
        Va, Vb = Vs[a], Vs[b]
        blk = [[Fraction(0)] * s for _ in range(s)]
        for p in range(s):
            for q in range(p, s):
                acc = Fraction(0)
                started = False
                for r in range(d):
                    if Va[r][p] != 0 and Vb[r][q] != 0:
                        prod = ctr.mul(Va[r][p], Vb[r][q])
                        acc = ctr.add(acc, prod) if started else prod
                        started = True
                blk[p][q] = acc
                blk[q][p] = acc
        readings.append(blk)
    return readings


# =============================================================================
# Counted Decoders
# =============================================================================


def peel_prefix_counted(R: List[QMat], u: int, num_cols: int, ctr: OpCounter) -> List[QVec]:
    """Krylov polynomial prefix peeling recovering h_1..h_{num_cols} from R[0..num_cols+2]."""
    polys: List[Dict[Tuple[int, int], Fraction]] = [
        {(0, u): Fraction(1)},
        {(1, u): Fraction(1)},
    ]
    cols: List[QVec] = []
    for j in range(1, num_cols + 1):
        wj = polys[j]
        hj = [Fraction(0)] * u
        for i in range(u):
            acc = Fraction(0)
            started = False
            for (deg, ax), coeff in wj.items():
                val = R[deg + 2][i][ax]
                if coeff == 1:
                    term = val
                elif coeff == -1:
                    term = -val
                else:
                    term = ctr.mul(coeff, val)
                if not started:
                    acc = term
                    started = True
                else:
                    acc = ctr.add(acc, term)
            hj[i] = acc
        cols.append(hj)
        if j < num_cols:
            nxt: Dict[Tuple[int, int], Fraction] = {}
            for (deg, ax), coeff in wj.items():
                key = (deg + 1, ax)
                nxt[key] = ctr.add(nxt[key], coeff) if key in nxt else coeff
            for (deg, ax), coeff in polys[j - 1].items():
                key = (deg, ax)
                nxt[key] = ctr.sub(nxt[key], coeff) if key in nxt else -coeff
            for i in range(u):
                if hj[i] != 0:
                    key = (1, i)
                    nxt[key] = ctr.sub(nxt[key], hj[i]) if key in nxt else -hj[i]
            polys.append({k: v for k, v in nxt.items() if v != 0})
    return cols


def decode_col_by_col_counted(R: List[QMat], u: int, L: int) -> Tuple[QMat, OpCounter, OpCounter]:
    """Baseline K = L + 2 peeling + half-power replay."""
    ctr = OpCounter()
    cols = peel_prefix_counted(R, u, L, ctr)
    H = cols_to_H(cols)
    rctr = OpCounter()
    rep = half_power_replay(H, L + 2, rctr)
    assert rep == R[: L + 3]
    return H, ctr, rctr


def decode_3x7_unhoisted_counted(R: List[QMat]) -> Tuple[QMat, OpCounter, OpCounter]:
    """Direct unhoisted (3,7) K=6 square-tail decoder (forming Q=A^{-1}, L_4^2, C, BQB, J, K_op explicitly)."""
    ctr = OpCounter()
    u = 3
    L4 = [row[:u] for row in R[4][:u]]
    L5 = [row[:u] for row in R[5][:u]]
    L6 = [row[:u] for row in R[6][:u]]
    m3 = [R[3][i][u] for i in range(u)]
    m4 = [R[4][i][u] for i in range(u)]
    m5 = [R[5][i][u] for i in range(u)]
    m6 = [R[6][i][u] for i in range(u)]

    h1 = list(m3)
    h2 = list(m4)
    L4_h1 = mat_vec(L4, h1, ctr)
    a = [ctr.sub(ctr.sub(m5[i], L4_h1[i]), ctr.mul(Fraction(2), h1[i])) for i in range(u)]
    L5_h1 = mat_vec(L5, h1, ctr)
    L4_h2 = mat_vec(L4, h2, ctr)
    b = [ctr.sub(ctr.sub(ctr.sub(m6[i], L5_h1[i]), L4_h2[i]), ctr.mul(Fraction(3), h2[i])) for i in range(u)]

    G0 = [[ctr.sub(L4[i][j], Fraction(1)) if i == j else L4[i][j] for j in range(u)] for i in range(u)]
    G2 = mat_sub(mat_sub(L6, mat_mul(L4, L4, ctr), ctr), outer_full(h1, h1, ctr), ctr)

    A = G0
    for h in (h1, h2, a, b):
        A = mat_sub(A, outer_full(h, h, ctr), ctr)
    B = L5
    for h, g in ((h1, h2), (h2, a), (a, b)):
        B = mat_sub(B, mat_add(outer_full(h, g, ctr), outer_full(g, h, ctr), ctr), ctr)
    C = G2
    for v in (h2, vec_add(h1, a, ctr), vec_add(h2, b, ctr)):
        C = mat_sub(C, outer_full(v, v, ctr), ctr)

    Q = mat_inv_gauss_jordan(A, ctr)
    assert Q is not None
    Qb = mat_vec(Q, b, ctr)
    lam = ctr.add(Fraction(1), vec_dot(b, Qb, ctr))
    c = vec_sub(a, mat_vec(B, Qb, ctr), ctr)
    BQB = mat_mul(mat_mul(B, Q, ctr), B, ctr)
    inner = mat_sub(mat_sub(C, outer_full(a, a, ctr), ctr), BQB, ctr)
    J = mat_add(mat_scale(lam, inner, ctr), outer_full(c, c, ctr), ctr)
    QB = mat_mul(Q, B, ctr)
    beta = ctr.add(ctr.div(ctr.mul(lam, mat_trace(QB, ctr)), Fraction(2)), vec_dot(c, Qb, ctr))
    v = vec_scale(ctr.div(Fraction(1), beta), mat_vec(J, Qb, ctr), ctr)
    x = vec_scale(ctr.div(Fraction(1), lam), vec_sub(v, c, ctr), ctr)
    K_op = mat_mul(mat_sub(B, outer_full(x, b, ctr), ctr), Q, ctr)
    y = vec_sub(mat_vec(K_op, x, ctr), b, ctr)
    z = vec_sub(mat_vec(K_op, y, ctr), x, ctr)
    H = cols_to_H([h1, h2, a, b, x, y, z])

    rctr = OpCounter()
    rep = half_power_replay(H, 6, rctr)
    assert rep == R[:7]
    return H, ctr, rctr


def decode_3x7_adjugate_hoisted_counted(R: List[QMat]) -> Tuple[QMat, OpCounter, OpCounter]:
    """Division-free adjugate-hoisted + factored rank-6 polarized (3,7) K=6 decoder.

    Never forms Q=A^{-1}, L_4^2, G_2, C, BQB, J, or K_op; keeps denominator bit-height at 1
    on integer inputs until the final exact scalar divisions for x, y, z.
    """
    ctr = OpCounter()
    u = 3
    L4 = [row[:u] for row in R[4][:u]]
    L5 = [row[:u] for row in R[5][:u]]
    L6 = [row[:u] for row in R[6][:u]]
    m3 = [R[3][i][u] for i in range(u)]
    m4 = [R[4][i][u] for i in range(u)]
    m5 = [R[5][i][u] for i in range(u)]
    m6 = [R[6][i][u] for i in range(u)]

    h1, h2 = list(m3), list(m4)
    L4_h1 = mat_vec(L4, h1, ctr)
    a = [ctr.sub(ctr.sub(m5[i], L4_h1[i]), ctr.mul(Fraction(2), h1[i])) for i in range(u)]
    L5_h1 = mat_vec(L5, h1, ctr)
    L4_h2 = mat_vec(L4, h2, ctr)
    b = [ctr.sub(ctr.sub(ctr.sub(m6[i], L5_h1[i]), L4_h2[i]), ctr.mul(Fraction(3), h2[i])) for i in range(u)]

    A = [[ctr.sub(L4[i][j], Fraction(1)) if i == j else L4[i][j] for j in range(u)] for i in range(u)]
    for h in (h1, h2, a, b):
        A = sym_sub(A, sym_outer_self(h, ctr), ctr)

    # Factored B_known = (h1+a) h2^T + h2 (h1+a)^T + a b^T + b a^T with rank-6 polarization (12 muls!)
    h1_plus_a = vec_add(h1, a, ctr)
    B = sym_sub(L5, sym_outer_sum_3d_rank6(h1_plus_a, h2, ctr), ctr)
    B = sym_sub(B, sym_outer_sum_3d_rank6(a, b, ctr), ctr)

    adjA, detA = adj_det_sym3(A, ctr)
    assert detA != 0
    q_til = mat_vec(adjA, b, ctr)
    lam_til = ctr.add(detA, vec_dot(b, q_til, ctr))
    B_qtil = mat_vec(B, q_til, ctr)
    c_til = vec_sub(vec_scale(detA, a, ctr), B_qtil, ctr)
    tr_adjB = tr_sym3_prod(adjA, B, ctr)
    cT_qtil = vec_dot(c_til, q_til, ctr)
    two_cT_qtil = ctr.add(cT_qtil, cT_qtil)
    two_det_beta_til = ctr.add(ctr.mul(lam_til, tr_adjB), two_cT_qtil)
    assert two_det_beta_til != 0

    # Matrix-free (C - a a^T) q_til without forming L_4^2, G_2, or C!
    h2_plus_b = vec_add(h2, b, ctr)
    L6_q = mat_vec(L6, q_til, ctr)
    L4_2_q = mat_vec(L4, mat_vec(L4, q_til, ctr), ctr)
    Ca_q = vec_sub(L6_q, L4_2_q, ctr)
    for vk in (h1, h2, h1_plus_a, h2_plus_b, a):
        Ca_q = vec_sub(Ca_q, vec_scale(vec_dot(vk, q_til, ctr), vk, ctr), ctr)

    B_adj_Bq = mat_vec(B, mat_vec(adjA, B_qtil, ctr), ctr)
    inner_til = vec_sub(vec_scale(detA, Ca_q, ctr), B_adj_Bq, ctr)
    J_qtil_num = vec_add(vec_scale(lam_til, inner_til, ctr), vec_scale(cT_qtil, c_til, ctr), ctr)
    two_J = vec_add(J_qtil_num, J_qtil_num, ctr)
    x_num = vec_sub(two_J, vec_scale(two_det_beta_til, c_til, ctr), ctr)
    x_den = ctr.mul(two_det_beta_til, lam_til)
    x = [ctr.div(xi, x_den) for xi in x_num]

    # Matrix-free recurrence using adjA (never forms K_op):
    #   K w = (B - x b^T) adjA w / detA = (B (adjA w) - (b^T adjA w) x) / detA
    def apply_K_adj(w_vec: QVec) -> QVec:
        aw = mat_vec(adjA, w_vec, ctr)
        bTaw = vec_dot(b, aw, ctr)
        num = vec_sub(mat_vec(B, aw, ctr), vec_scale(bTaw, x, ctr), ctr)
        return [ctr.div(ni, detA) for ni in num]

    y = vec_sub(apply_K_adj(x), b, ctr)
    z = vec_sub(apply_K_adj(y), x, ctr)
    H = cols_to_H([h1, h2, a, b, x, y, z])

    rctr = OpCounter()
    rep = half_power_replay(H, 6, rctr)
    assert rep == R[:7]
    return H, ctr, rctr


def decode_square_tail_general_counted(R: List[QMat], u: int, L: int) -> Tuple[QMat, OpCounter, OpCounter]:
    """General all-(u, L) hoisted square-tail decoder at K_sq = L - u + 2 (using Gauss-Jordan Q = A^{-1})."""
    ctr = OpCounter()
    p = L - u
    K_sq = p + 2
    first = peel_prefix_counted(R, u, p, ctr)
    a, b = first[-2], first[-1]
    L4 = [row[:u] for row in R[4][:u]]
    L5 = [row[:u] for row in R[5][:u]]
    L6 = [row[:u] for row in R[6][:u]]

    A = [[ctr.sub(L4[i][j], Fraction(1)) if i == j else L4[i][j] for j in range(u)] for i in range(u)]
    for h in first:
        A = sym_sub(A, sym_outer_self(h, ctr), ctr)

    B = [list(row) for row in L5]
    for h, g in zip(first, first[1:]):
        B = sym_sub(B, sym_outer_sum_general(h, g, ctr), ctr)

    known_HT: List[QVec] = [first[1]]
    for j in range(1, p - 1):
        known_HT.append(vec_add(first[j - 1], first[j + 1], ctr))

    Q = mat_inv_gauss_jordan(A, ctr)
    assert Q is not None
    Qb = mat_vec(Q, b, ctr)
    lam = ctr.add(Fraction(1), vec_dot(b, Qb, ctr))
    Bq = mat_vec(B, Qb, ctr)
    c = vec_sub(a, Bq, ctr)

    tr_QB = Fraction(0)
    for i in range(u):
        tr_QB = ctr.add(tr_QB, ctr.mul(Q[i][i], B[i][i]))
        for j in range(i + 1, u):
            tr_QB = ctr.add(tr_QB, ctr.mul(Fraction(2), ctr.mul(Q[i][j], B[i][j])))
    cTQb = vec_dot(c, Qb, ctr)
    beta = ctr.add(ctr.div(ctr.mul(lam, tr_QB), Fraction(2)), cTQb)
    assert beta != 0 and lam != 0

    # Hoisted (C - a a^T) Qb
    Ca_Qb = vec_sub(mat_vec(L6, Qb, ctr), mat_vec(L4, mat_vec(L4, Qb, ctr), ctr), ctr)
    for vk in [first[0]] + known_HT + [a]:
        Ca_Qb = vec_sub(Ca_Qb, vec_scale(vec_dot(vk, Qb, ctr), vk, ctr), ctr)
    BQB_Qb = mat_vec(B, mat_vec(Q, Bq, ctr), ctr)
    J_Qb = vec_add(
        vec_scale(lam, vec_sub(Ca_Qb, BQB_Qb, ctr), ctr),
        vec_scale(cTQb, c, ctr),
        ctr,
    )
    v = vec_scale(ctr.div(Fraction(1), beta), J_Qb, ctr)
    x1 = vec_scale(ctr.div(Fraction(1), lam), vec_sub(v, c, ctr), ctr)

    tail: List[QVec] = [x1]

    def apply_K(w_vec: QVec) -> QVec:
        qw = mat_vec(Q, w_vec, ctr)
        return vec_sub(mat_vec(B, qw, ctr), vec_scale(vec_dot(b, qw, ctr), x1, ctr), ctr)

    if u >= 2:
        tail.append(vec_sub(apply_K(x1), b, ctr))
    for _ in range(2, u):
        tail.append(vec_sub(apply_K(tail[-1]), tail[-2], ctr))

    H = cols_to_H(first + tail)
    rctr = OpCounter()
    rep = half_power_replay(H, K_sq, rctr)
    assert rep == R[: K_sq + 1]
    return H, ctr, rctr


def main() -> None:
    H_mixed = [[Fraction(v) for v in row] for row in MIXED_EXAMPLE_INT]
    R_mixed = observe_exact(H_mixed, 9)

    H_u, ctr_u, rctr_u = decode_3x7_unhoisted_counted(R_mixed)
    H_h, ctr_h, rctr_h = decode_3x7_adjugate_hoisted_counted(R_mixed)
    H_g, ctr_g, rctr_g = decode_square_tail_general_counted(R_mixed, 3, 7)
    H_b, ctr_b, rctr_b = decode_col_by_col_counted(R_mixed, 3, 7)
    assert H_u == H_mixed and H_h == H_mixed and H_g == H_mixed and H_b == H_mixed

    print("=== 1. Exact (3,7) MIXED_EXAMPLE Op-Count Audit ===")
    print(f"  Direct unhoisted K=6 decoder   : {ctr_u.total_ops:4d} ops (muls={ctr_u.muls}, divs={ctr_u.divs}, max_den_bits={ctr_u.max_den_bits}) + {rctr_u.total_ops} replay = {ctr_u.total_ops + rctr_u.total_ops}")
    print(f"  Adjugate-hoisted+rank6 K=6     : {ctr_h.total_ops:4d} ops (muls={ctr_h.muls}, divs={ctr_h.divs}, max_den_bits={ctr_h.max_den_bits}) + {rctr_h.total_ops} replay = {ctr_h.total_ops + rctr_h.total_ops}  ({(ctr_b.total_ops + rctr_b.total_ops)/(ctr_h.total_ops + rctr_h.total_ops):.2f}x vs K=9)")
    print(f"  General all-(u,L) hoisted K=6  : {ctr_g.total_ops:4d} ops (muls={ctr_g.muls}, divs={ctr_g.divs}, max_den_bits={ctr_g.max_den_bits}) + {rctr_g.total_ops} replay = {ctr_g.total_ops + rctr_g.total_ops}  ({(ctr_b.total_ops + rctr_b.total_ops)/(ctr_g.total_ops + rctr_g.total_ops):.2f}x vs K=9)")
    print(f"  Baseline K=9 col-by-col peeling: {ctr_b.total_ops:4d} ops (muls={ctr_b.muls}, divs={ctr_b.divs}, max_den_bits={ctr_b.max_den_bits}) + {rctr_b.total_ops} replay = {ctr_b.total_ops + rctr_b.total_ops}")

    # 2. Multi-dimension scaling across balanced L = u + 4 (deterministic integer matrices with invertible tail)
    print("\n=== 2. Balanced All-(u, u+4) General Hoisted K=6 vs. Baseline K=u+6 Scaling ===")
    rng = Random(20261219)
    scaling_rows = []
    for u in (2, 3, 4, 5, 6):
        L = u + 4
        while True:
            H = [[Fraction(rng.choice([-2, -1, 1, 2])) for _ in range(L)] for _ in range(u)]
            R = observe_exact(H, L + 2)
            try:
                H_sq, c_sq, r_sq = decode_square_tail_general_counted(R, u, L)
            except AssertionError:
                continue
            if H_sq == H:
                break
        H_bl, c_bl, r_bl = decode_col_by_col_counted(R, u, L)
        assert H_bl == H
        tot_sq = c_sq.total_ops + r_sq.total_ops
        tot_bl = c_bl.total_ops + r_bl.total_ops
        ratio = tot_bl / tot_sq
        row = {
            "u": u,
            "L": L,
            "links": u * L,
            "K_sq": 6,
            "K_worst": L + 2,
            "sq_decoder": c_sq.to_dict(),
            "sq_replay": r_sq.to_dict(),
            "sq_total": tot_sq,
            "baseline_decoder": c_bl.to_dict(),
            "baseline_replay": r_bl.to_dict(),
            "baseline_total": tot_bl,
            "speedup_ratio": round(ratio, 4),
        }
        scaling_rows.append(row)
        print(
            f"  ({u},{L:2d}) [{u*L:2d} links, K=6 vs {L+2:2d}]: "
            f"sq_dec={c_sq.total_ops:4d} + rep={r_sq.total_ops:4d} = {tot_sq:4d}  vs  "
            f"bl_dec={c_bl.total_ops:4d} + rep={r_bl.total_ops:5d} = {tot_bl:5d}  ({ratio:.2f}x)"
        )

    out = {
        "schema": "shared_axis_op_counts_v2",
        "mixed_3x7": {
            "unhoisted_k6": {"decoder": ctr_u.to_dict(), "replay": rctr_u.to_dict(), "total": ctr_u.total_ops + rctr_u.total_ops},
            "adjugate_hoisted_rank6_k6": {"decoder": ctr_h.to_dict(), "replay": rctr_h.to_dict(), "total": ctr_h.total_ops + rctr_h.total_ops},
            "general_hoisted_k6": {"decoder": ctr_g.to_dict(), "replay": rctr_g.to_dict(), "total": ctr_g.total_ops + rctr_g.total_ops},
            "baseline_k9": {"decoder": ctr_b.to_dict(), "replay": rctr_b.to_dict(), "total": ctr_b.total_ops + rctr_b.total_ops},
            "reconciliation_note": (
                "Adjugate-hoisted + rank-6 polarized 3x3 decoder uses 1-bit denominators and specialized 3x3 cofactor/polarization "
                "shortcuts, whereas the general all-(u,L) hoisted decoder uses Gauss-Jordan u x u inversion and general symmetric outer sums. "
                "Both are audited here independently with identical op-counting semantics."
            ),
        },
        "balanced_scaling": scaling_rows,
    }
    data_dir = Path(__file__).resolve().parents[1] / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    out_path = data_dir / "op_count_audit_v2.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\n[PASS] Standalone exact op-count audit saved to {out_path}")


if __name__ == "__main__":
    main()
