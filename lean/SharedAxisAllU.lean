import SharedAxisGeneral

/-!
# Universal All-u Depth-5 Non-Identifiability Core — Standalone Core Lean 4 Formalization

Strictly standalone Core Lean 4 (v4.36.0):
  - ZERO Mathlib
  - ZERO `sorry` / `admit`
  - ZERO `native_decide`
  - ZERO custom axioms (verified by `#print axioms` and `lake env leanchecker --fresh`)

Formally certifies the complete pure-algebraic core of the all-`u` depth-`K = 5`
non-identifiability and Jacobian regularity theorem for the balanced family `L = u + 4`
over arbitrary commutative rings `CRing` and fields `CField` of characteristic != 2:
  1. Reversal involution `P = revMat (u + 1)`: `P^T = P`, `P^2 = I`, `P T_{u+1} P^T = T_{u+1}`.
  2. Reversal invariance `G_0(X P) = G_0(X)` AND full boundary matrix-moment agreement
     `R_0 .. R_5` (`obsBlock`) for balanced `H = [h_1, h_2, 0 | X]` vs. `[h_1, h_2, 0 | X P]`
     for ALL `u >= 1` and ANY `CRing R`.
  3. Exact polynomial Taylor identity `G_0(X + t D) = G_0(X) + t DG_0(X)[D] + t^2 G_0(D)`
     and block decomposition of `DG_0(X_0)[A | z]` into `A + A^T` and
     `[A, T_u] + z e_last^T + e_last z^T`.
  4. Trace cancellation `tr([A, T_u] T_u^k) = 0 ==> 2 (T_u^k e_last)^T z = 0` for all `k`.
  5. Endpoint cyclicity / anti-unitriangular Krylov basis `{T_u^k e_last}_{k < u} ==> z = 0`.
  6. Commuting skew-symmetric theorem: `A T_u = T_u A` and `A^T = -A ==> A = q(T_u)` symmetric
     `==> 2 A = 0 ==> A = 0` (zero spectral theory, valid in every `CField` of char != 2).
  7. Universal trivial kernel `ker DG_0(X_0) = {0}` AND transfer `ker DG_0(X_0 P) = {0}`.
  8. Strict distinctness `X_eps != X_eps P` AND direct `m_6` separation for ALL `u >= 1` and
     ALL `eps : F`.
-/

namespace SharedAxisAllU

open SharedAxisGeneral

-- ============================================================================
-- PART 1: Additional Matrix & Vector Helpers over CRing R
-- ============================================================================

section ExtraHelpers

variable {R : Type} [CRing R]

def matNeg {m n : Nat} (A : Mat m n R) : Mat m n R :=
  fun i j => CRing.neg (A i j)

def matPow {n : Nat} (A : Mat n n R) : Nat → Mat n n R
  | 0 => matId n
  | k + 1 => matMul A (matPow A k)

def vecSum {u : Nat} : (n : Nat) → (Fin n → Vec u R) → Vec u R
  | 0, _ => vecZero u
  | n + 1, f => vecAdd (vecSum n (fun i => f i.castSucc)) (f (Fin.last n))

theorem vecSum_entry {u n : Nat} (f : Fin n → Vec u R) (i : Fin u) :
    vecSum n f i = sumFin n (fun k => f k i) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [vecSum, vecAdd, sumFin, ih]

theorem matTrans_id (n : Nat) : matTrans (matId (R := R) n) = matId n := by
  funext i j; unfold matTrans matId
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := fun hc => h hc.symm
    simp [h, h']

theorem matTrans_add {m n : Nat} (A B : Mat m n R) :
    matTrans (matAdd A B) = matAdd (matTrans A) (matTrans B) := rfl

theorem matTrans_scale {m n : Nat} (c : R) (A : Mat m n R) :
    matTrans (matScale c A) = matScale c (matTrans A) := rfl

theorem matTrans_matSum {u n : Nat} (f : Fin n → Mat u u R) :
    matTrans (matSum n f) = matSum n (fun k => matTrans (f k)) := by
  funext i j
  unfold matTrans
  rw [matSum_entry, matSum_entry]

theorem matMul_neg_left {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j; unfold matMul matNeg
  rw [← sumFin_neg]
  exact sumFin_congr k (fun t => CRing.neg_mul (A i t) (B t j))

theorem matMul_neg_right {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j; unfold matMul matNeg
  rw [← sumFin_neg]
  exact sumFin_congr k (fun t => CRing.mul_neg (A i t) (B t j))

theorem matMul_scale_left {m k n : Nat} (c : R) (A : Mat m k R) (B : Mat k n R) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j; unfold matMul matScale
  rw [← sumFin_mul_left]
  exact sumFin_congr k (fun t => CRing.mul_assoc c (A i t) (B t j))

theorem matMul_scale_right {m k n : Nat} (c : R) (A : Mat m k R) (B : Mat k n R) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j; unfold matMul matScale
  rw [← sumFin_mul_left]
  refine sumFin_congr k (fun t => ?_)
  rw [← CRing.mul_assoc, CRing.mul_comm (A i t) c, CRing.mul_assoc]

theorem matMul_matSum_left {u n : Nat} (f : Fin n → Mat u u R) (B : Mat u u R) :
    matMul (matSum n f) B = matSum n (fun k => matMul (f k) B) := by
  induction n with
  | zero =>
    funext i j; unfold matSum matMul matZero
    rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]
    exact sumFin_zero u
  | succ k ih =>
    simp only [matSum, matMul_add_left, ih]

theorem matMul_matSum_right {u n : Nat} (A : Mat u u R) (f : Fin n → Mat u u R) :
    matMul A (matSum n f) = matSum n (fun k => matMul A (f k)) := by
  induction n with
  | zero =>
    funext i j; unfold matSum matMul matZero
    rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.mul_zero _)]
    exact sumFin_zero u
  | succ k ih =>
    simp only [matSum, matMul_add_right, ih]

theorem matVec_matSum {u n : Nat} (f : Fin n → Mat u u R) (v : Vec u R) :
    matVec (matSum n f) v = vecSum n (fun k => matVec (f k) v) := by
  induction n with
  | zero =>
    funext i; unfold matSum vecSum matVec matZero vecZero
    rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]
    exact sumFin_zero u
  | succ k ih =>
    simp only [matSum, vecSum, matVec_matAdd, ih]

theorem matVec_matScale {m n : Nat} (c : R) (A : Mat m n R) (v : Vec n R) :
    matVec (matScale c A) v = vecScale c (matVec A v) := by
  funext i; unfold matVec matScale vecScale
  rw [← sumFin_mul_left]
  exact sumFin_congr n (fun j => CRing.mul_assoc c (A i j) (v j))

theorem matVec_matSub {m n : Nat} (A B : Mat m n R) (v : Vec n R) :
    matVec (matSub A B) v = vecSub (matVec A v) (matVec B v) := by
  funext i; unfold matVec matSub vecSub
  rw [← sumFin_sub]
  exact sumFin_congr n (fun j => CRing.sub_mul (A i j) (B i j) (v j))

theorem matTrace_zero (n : Nat) : matTrace (matZero (R := R) n n) = CRing.zero := by
  unfold matTrace matZero; exact sumFin_zero n

theorem matTrace_sub {n : Nat} (A B : Mat n n R) :
    matTrace (matSub A B) = CRing.sub (matTrace A) (matTrace B) := by
  unfold matTrace matSub; exact sumFin_sub n _ _

theorem matPow_succ_right {n : Nat} (A : Mat n n R) (k : Nat) :
    matPow A (k + 1) = matMul (matPow A k) A := by
  induction k with
  | zero => simp only [matPow, matMul_id_right, matMul_id_left]
  | succ m ih =>
    change matMul A (matPow A (m + 1)) = matMul (matMul A (matPow A m)) A
    rw [ih, matMul_assoc]

theorem matPow_comm_base {n : Nat} (A : Mat n n R) (k : Nat) :
    matMul A (matPow A k) = matMul (matPow A k) A :=
  matPow_succ_right A k

theorem matPow_sym {n : Nat} {A : Mat n n R} (hA : matTrans A = A) (k : Nat) :
    matTrans (matPow A k) = matPow A k := by
  induction k with
  | zero => exact matTrans_id n
  | succ m ih =>
    simp only [matPow]
    rw [matTrans_mul, ih, hA, ← matPow_comm_base]

theorem matTrace_commutator_mul_pow {n : Nat} (A M : Mat n n R) (k : Nat) :
    matTrace (matMul (matSub (matMul A M) (matMul M A)) (matPow M k)) = CRing.zero := by
  rw [matMul_sub_left, matTrace_sub, matMul_assoc, matMul_assoc,
      matTrace_mul_comm M (matMul A (matPow M k)), matMul_assoc,
      ← matPow_comm_base M k, CRing.sub_self]

theorem sumFin_rev_index (n : Nat) (f : Fin n → R) :
    sumFin n (fun i => f ⟨n - 1 - i.val, by omega⟩) = sumFin n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hfront : ∀ (k : Nat) (g : Fin (k + 1) → R),
        sumFin (k + 1) g = CRing.add (g ⟨0, Nat.zero_lt_succ k⟩)
                                     (sumFin k (fun i => g ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)) := by
      intro k
      induction k with
      | zero =>
        intro g
        simp only [sumFin, CRing.zero_add, CRing.add_zero]
        rfl
      | succ r ihr =>
        intro g
        change CRing.add (sumFin (r + 1) (fun i => g i.castSucc)) (g (Fin.last (r + 1))) =
               CRing.add (g ⟨0, Nat.zero_lt_succ (r + 1)⟩)
                         (CRing.add (sumFin r (fun i => g ⟨i.castSucc.val + 1, Nat.add_lt_add_right i.castSucc.isLt 1⟩))
                                    (g ⟨(Fin.last r).val + 1, Nat.add_lt_add_right (Fin.last r).isLt 1⟩))
        rw [ihr (fun i => g i.castSucc), CRing.add_assoc]
        rfl
    rw [hfront m f]
    simp only [sumFin]
    rw [CRing.add_comm]
    congr 1
    · congr 1; exact Fin.ext (by simp)
    · have hih := ih (fun j => f ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)
      rw [← hih]
      refine sumFin_congr m (fun i => ?_)
      congr 1; exact Fin.ext (by simp only [Fin.val_castSucc]; omega)

end ExtraHelpers


-- ============================================================================
-- PART 2: Path-Reversal Involution P and Full R_0 .. R_5 Invariance at h_3 = 0
-- ============================================================================

section ReversalAndMoments

variable {R : Type} [CRing R]

/-- Anti-diagonal path-reversal involution `P_n`: `(P_n)_{i,j} = 1` iff `i + j + 1 = n`. -/
def revMat (n : Nat) : Mat n n R :=
  fun i j => if i.val + j.val + 1 = n then CRing.one else CRing.zero

/-- Principal Theorem 1a: `P_n^T = P_n` for all `n` over any `CRing R`. -/
theorem revMat_sym (n : Nat) : matTrans (revMat (R := R) n) = revMat n := by
  funext i j; unfold matTrans revMat
  have hiff : (j.val + i.val + 1 = n) ↔ (i.val + j.val + 1 = n) := by omega
  by_cases h : i.val + j.val + 1 = n
  · rw [ite_T (hiff.mpr h), ite_T h]
  · rw [ite_F (fun hc => h (hiff.mp hc)), ite_F h]

theorem matMul_revMat_entry {m n : Nat} (A : Mat m n R) (i : Fin m) (j : Fin n) :
    matMul A (revMat n) i j = A i ⟨n - 1 - j.val, by omega⟩ := by
  unfold matMul revMat
  have hcongr : ∀ t : Fin n,
      CRing.mul (A i t) (if t.val + j.val + 1 = n then (CRing.one : R) else CRing.zero) =
      CRing.mul (A i t) (if t = ⟨n - 1 - j.val, by omega⟩ then CRing.one else CRing.zero) := by
    intro t
    by_cases h : t.val + j.val + 1 = n
    · have heq : t = ⟨n - 1 - j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ite_T h, ite_T heq]
    · have hne : t ≠ ⟨n - 1 - j.val, by omega⟩ := fun hc => h (by have hv : t.val = n - 1 - j.val := congrArg Fin.val hc; omega)
      rw [ite_F h, ite_F hne]
  rw [sumFin_congr n hcongr]
  exact sumFin_mul_delta n ⟨n - 1 - j.val, by omega⟩ (fun t => A i t)

theorem revMat_mul_entry {m n : Nat} (A : Mat n m R) (i : Fin n) (j : Fin m) :
    matMul (revMat n) A i j = A ⟨n - 1 - i.val, by omega⟩ j := by
  unfold matMul revMat
  have hcongr : ∀ t : Fin n,
      CRing.mul (if i.val + t.val + 1 = n then (CRing.one : R) else CRing.zero) (A t j) =
      CRing.mul (if (⟨n - 1 - i.val, by omega⟩ : Fin n) = t then CRing.one else CRing.zero) (A t j) := by
    intro t
    by_cases h : i.val + t.val + 1 = n
    · have heq : (⟨n - 1 - i.val, by omega⟩ : Fin n) = t := Fin.ext (by dsimp only; omega)
      rw [ite_T h, ite_T heq]
    · have hne : (⟨n - 1 - i.val, by omega⟩ : Fin n) ≠ t := fun hc => h (by have hv : n - 1 - i.val = t.val := congrArg Fin.val hc; omega)
      rw [ite_F h, ite_F hne]
  rw [sumFin_congr n hcongr]
  exact sumFin_delta_mul n ⟨n - 1 - i.val, by omega⟩ (fun t => A t j)

/-- Principal Theorem 1b: `P_n^2 = I_n` for all `n` over any `CRing R`. -/
theorem revMat_sq (n : Nat) : matMul (revMat (R := R) n) (revMat n) = matId n := by
  funext i j
  rw [revMat_mul_entry]
  unfold revMat matId
  by_cases h : i = j
  · subst h
    have hsum : (n - 1 - i.val) + i.val + 1 = n := by omega
    rw [ite_T hsum, ite_T rfl]
  · have hnsum : ¬ ((n - 1 - i.val) + j.val + 1 = n) := by
      intro hc; exact h (Fin.ext (by omega))
    rw [ite_F hnsum, ite_F h]

/-- Principal Theorem 1c: `P_n T_n P_n^T = T_n` for all `n` over any `CRing R`. -/
theorem revMat_pathAdj (n : Nat) :
    matMul (revMat (R := R) n) (matMul (pathAdj n) (matTrans (revMat n))) = pathAdj n := by
  rw [revMat_sym]
  funext i j
  rw [revMat_mul_entry, matMul_revMat_entry]
  unfold pathAdj
  simp only
  have hiff : ((n - 1 - i.val) + 1 = n - 1 - j.val ∨ (n - 1 - j.val) + 1 = n - 1 - i.val) ↔
              (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
  by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · rw [ite_T (hiff.mpr h), ite_T h]
  · rw [ite_F (fun hc => h (hiff.mp hc)), ite_F h]

/-- Reduced depth-5 map at `h_3 = 0`: `G_0(X) = (X X^T, X T_{u+1} X^T)`. -/
def G0 {u : Nat} (X : Mat u (u + 1) R) : Mat u u R × Mat u u R :=
  (matMul X (matTrans X), matMul X (matMul (pathAdj (u + 1)) (matTrans X)))

/-- Principal Theorem 2a: Reversal invariance `G_0(X P_{u+1}) = G_0(X)` for ALL `u` and any `CRing R`. -/
theorem G0_reversal_invariant {u : Nat} (X : Mat u (u + 1) R) :
    G0 (matMul X (revMat (u + 1))) = G0 X := by
  unfold G0
  congr 1
  · calc matMul (matMul X (revMat (u + 1))) (matTrans (matMul X (revMat (u + 1))))
        = matMul (matMul X (revMat (u + 1))) (matMul (matTrans (revMat (u + 1))) (matTrans X)) := by
            rw [matTrans_mul]
      _ = matMul X (matMul (matMul (revMat (u + 1)) (revMat (u + 1))) (matTrans X)) := by
            rw [revMat_sym, matMul_assoc, ← matMul_assoc (revMat (u + 1))]
      _ = matMul X (matTrans X) := by rw [revMat_sq, matMul_id_left]
  · calc matMul (matMul X (revMat (u + 1))) (matMul (pathAdj (u + 1)) (matTrans (matMul X (revMat (u + 1)))))
        = matMul X (matMul (matMul (revMat (u + 1)) (matMul (pathAdj (u + 1)) (matTrans (revMat (u + 1))))) (matTrans X)) := by
            rw [matTrans_mul, matMul_assoc, matMul_assoc, matMul_assoc]
      _ = matMul X (matMul (pathAdj (u + 1)) (matTrans X)) := by rw [revMat_pathAdj]

/-- Construct balanced `u x (u + 4)` coupling matrix `H = [h_1, h_2, h_3 | X]`. -/
def buildBalancedH {u : Nat} (h1 h2 h3 : Vec u R) (X : Mat u (u + 1) R) : Mat u (u + 4) R :=
  fun i j =>
    if j.val = 0 then h1 i
    else if j.val = 1 then h2 i
    else if j.val = 2 then h3 i
    else X i ⟨j.val - 3, by omega⟩

-- Explicit low-order powers of M(H) on eSLast for any L >= 4
theorem iterM_1_eSLast {u L : Nat} (hL : 0 < L) (H : Mat u L R) :
    iterM hL H 1 eSLast = eW ⟨0, hL⟩ :=
  applyM_eSLast hL H

theorem iterM_2_eSLast {u L : Nat} (hL : 2 ≤ L) (H : Mat u L R) :
    iterM (by omega : 0 < L) H 2 eSLast =
      ⟨vecZero u, CRing.one, matCol H ⟨0, by omega⟩, stdBasis L ⟨1, by omega⟩⟩ := by
  have h1 : iterM (by omega : 0 < L) H 2 eSLast = applyM (by omega : 0 < L) H (eW ⟨0, by omega⟩) := by
    simp only [iterM, applyM_eSLast]
  rw [h1]
  unfold applyM eW
  simp only [matVec_zero, vecAdd_zero_left, vecAdd_zero_right, matVec_stdBasis, State.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · unfold stdBasis; simp
  · funext j; unfold vecAdd matCol pathAdj stdBasis
    dsimp only
    rw [ite_self, CRing.zero_add]
    by_cases hj : j.val = 1
    · have heq : j = ⟨1, by omega⟩ := Fin.ext hj
      have hor : j.val + 1 = 0 ∨ 0 + 1 = j.val := Or.inr (by omega)
      rw [ite_T hor, ite_T heq]
    · have hne : j ≠ ⟨1, by omega⟩ := fun hc => hj (congrArg Fin.val hc)
      have hnor : ¬ (j.val + 1 = 0 ∨ 0 + 1 = j.val) := by omega
      rw [ite_F hnor, ite_F hne]

theorem iterM_3_eSLast {u L : Nat} (hL : 3 ≤ L) (H : Mat u L R) :
    iterM (by omega : 0 < L) H 3 eSLast =
      ⟨matCol H ⟨0, by omega⟩, CRing.zero, matCol H ⟨1, by omega⟩,
       vecAdd (vecAdd (vecScale CRing.two (stdBasis L ⟨0, by omega⟩))
                      (matVec (matTrans H) (matCol H ⟨0, by omega⟩)))
              (stdBasis L ⟨2, by omega⟩)⟩ := by
  have h2 : iterM (by omega : 0 < L) H 3 eSLast =
            applyM (by omega : 0 < L) H (iterM (by omega : 0 < L) H 2 eSLast) := rfl
  rw [h2, iterM_2_eSLast (by omega)]
  unfold applyM
  simp only [vecAdd_zero_left, matVec_stdBasis, State.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · unfold stdBasis
    have hne : (⟨0, by omega⟩ : Fin L) ≠ ⟨1, by omega⟩ := fun hc => by
      have hv := congrArg Fin.val hc; dsimp only at hv; omega
    rw [ite_F hne]
  · funext j; unfold vecAdd vecScale stdBasis matCol pathAdj
    dsimp only
    have h0 : (if j.val = 0 then (CRing.one : R) else CRing.zero) =
              (if j = ⟨0, by omega⟩ then CRing.one else CRing.zero) := by
      by_cases hj : j.val = 0
      · rw [ite_T hj, ite_T (Fin.ext hj)]
      · rw [ite_F hj, ite_F (fun hc => hj (congrArg Fin.val hc))]
    have hT1 : (if j.val + 1 = 1 ∨ 1 + 1 = j.val then (CRing.one : R) else CRing.zero) =
               CRing.add (if j = ⟨0, by omega⟩ then CRing.one else CRing.zero)
                         (if j = ⟨2, by omega⟩ then CRing.one else CRing.zero) := by
      by_cases hj0 : j.val = 0
      · have hne2 : j ≠ ⟨2, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        rw [ite_T (Or.inl (by omega)), ite_T (Fin.ext hj0), ite_F hne2, CRing.add_zero]
      · by_cases hj2 : j.val = 2
        · have hne0 : j ≠ ⟨0, by omega⟩ := fun hc => hj0 (congrArg Fin.val hc)
          rw [ite_T (Or.inr hj2.symm), ite_F hne0, ite_T (Fin.ext hj2), CRing.zero_add]
        · have hnor : ¬ (j.val + 1 = 1 ∨ 1 + 1 = j.val) := by omega
          have hne0 : j ≠ ⟨0, by omega⟩ := fun hc => hj0 (congrArg Fin.val hc)
          have hne2 : j ≠ ⟨2, by omega⟩ := fun hc => hj2 (congrArg Fin.val hc)
          rw [ite_F hnor, ite_F hne0, ite_F hne2, CRing.zero_add]
    rw [h0, hT1, CRing.two_mul]
    generalize (if j = ⟨0, by omega⟩ then (CRing.one : R) else CRing.zero) = e0
    generalize (if j = ⟨2, by omega⟩ then (CRing.one : R) else CRing.zero) = e2
    generalize matVec (matTrans H) (fun i => H i ⟨0, by omega⟩) j = mh
    rw [← CRing.add_assoc, CRing.add_assoc e0 mh e0, CRing.add_comm mh e0, ← CRing.add_assoc e0 e0 mh]

theorem m_vec_eq_dot {u L : Nat} (hL : 0 < L) (H : Mat u L R) (r s : Nat) (i : Fin u) :
    m_vec hL H (r + s) i = State.dot (iterM hL H r (eS i)) (iterM hL H s eSLast) := by
  unfold m_vec
  rw [← State.dot_eS, iterM_add_steps, iterM_sym_step]

theorem alpha_val_eq_dot {u L : Nat} (hL : 0 < L) (H : Mat u L R) (r s : Nat) :
    alpha_val hL H (r + s) = State.dot (iterM hL H r eSLast) (iterM hL H s eSLast) := by
  unfold alpha_val
  rw [← State.dot_eSLast, iterM_add_steps, iterM_sym_step]

/-- Helper: `L_4` of `buildBalancedH h1 h2 0 X` depends only on `(h1, h2, X X^T)`. -/
theorem buildBalancedH_HHt {u : Nat} (h1 h2 : Vec u R) (X : Mat u (u + 1) R) :
    let H := buildBalancedH h1 h2 (vecZero u) X
    matMul H (matTrans H) =
      matAdd (matAdd (outer h1 h1) (outer h2 h2)) (matMul X (matTrans X)) := by
  intro H
  funext i j
  unfold matMul matTrans matAdd outer
  have hlen : u + 4 = 3 + (u + 1) := by omega
  have hsplit : ∀ (a b : Nat) (heq : a = b) (f : Fin a → R),
      sumFin a f = sumFin b (fun k => f ⟨k.val, heq ▸ k.isLt⟩) := by
    intro a b heq f; subst heq; rfl
  rw [hsplit (u + 4) (3 + (u + 1)) hlen, sumFin_add_split 3 (u + 1)]
  have hpref :
      sumFin 3 (fun k => CRing.mul (H i ⟨k.val, by omega⟩) (H j ⟨k.val, by omega⟩)) =
      CRing.add (CRing.mul (h1 i) (h1 j)) (CRing.mul (h2 i) (h2 j)) := by
    simp only [sumFin, CRing.zero_add, Fin.val_castSucc, Fin.val_last]
    unfold H buildBalancedH vecZero
    dsimp only
    have h10 : ¬ ((1 : Nat) = 0) := by omega
    have h20 : ¬ ((2 : Nat) = 0) := by omega
    have h21 : ¬ ((2 : Nat) = 1) := by omega
    simp only [ite_true, ite_F h10, ite_F h20, ite_F h21, CRing.mul_zero, CRing.add_zero]
  have htail :
      sumFin (u + 1) (fun t => CRing.mul (H i ⟨3 + t.val, by omega⟩) (H j ⟨3 + t.val, by omega⟩)) =
      sumFin (u + 1) (fun t => CRing.mul (X i t) (X j t)) := by
    refine sumFin_congr (u + 1) (fun t => ?_)
    unfold H buildBalancedH
    dsimp only
    have hn0 : ¬ (3 + t.val = 0) := by omega
    have hn1 : ¬ (3 + t.val = 1) := by omega
    have hn2 : ¬ (3 + t.val = 2) := by omega
    have hidx : (⟨3 + t.val - 3, by omega⟩ : Fin (u + 1)) = t := Fin.ext (by dsimp only; omega)
    simp only [ite_F hn0, ite_F hn1, ite_F hn2, hidx]
  rw [hpref, htail]

/-- Helper: `L_5` of `buildBalancedH h1 h2 0 X` depends only on `(h1, h2, X T_{u+1} X^T)`. -/
theorem buildBalancedH_HTHt {u : Nat} (h1 h2 : Vec u R) (X : Mat u (u + 1) R) :
    let H := buildBalancedH h1 h2 (vecZero u) X
    matMul H (matMul (pathAdj (u + 4)) (matTrans H)) =
      matAdd (matAdd (outer h1 h2) (outer h2 h1))
             (matMul X (matMul (pathAdj (u + 1)) (matTrans X))) := by
  intro H
  funext i j
  rw [← matMul_assoc, ← matMul_assoc]
  change sumFin (u + 4) (fun k => CRing.mul (matMul H (pathAdj (u + 4)) i k) (H j k)) =
         CRing.add (CRing.add (CRing.mul (h1 i) (h2 j)) (CRing.mul (h2 i) (h1 j)))
                   (sumFin (u + 1) (fun t => CRing.mul (matMul X (pathAdj (u + 1)) i t) (X j t)))
  have hlen : u + 4 = 3 + (u + 1) := by omega
  have hsplit : ∀ (a b : Nat) (heq : a = b) (f : Fin a → R),
      sumFin a f = sumFin b (fun k => f ⟨k.val, heq ▸ k.isLt⟩) := by
    intro a b heq f; subst heq; rfl
  rw [hsplit (u + 4) (3 + (u + 1)) hlen, sumFin_add_split 3 (u + 1)]
  have hH0 : ∀ r : Fin u, H r ⟨0, by omega⟩ = h1 r := fun _ => rfl
  have hH1 : ∀ r : Fin u, H r ⟨1, by omega⟩ = h2 r := fun _ => rfl
  have hH2 : ∀ r : Fin u, H r ⟨2, by omega⟩ = CRing.zero := fun _ => rfl
  have hHt : ∀ (r : Fin u) (t : Fin (u + 1)), H r ⟨3 + t.val, by omega⟩ = X r t := by
    intro r t; unfold H buildBalancedH; dsimp only
    have hn0 : ¬ (3 + t.val = 0) := by omega
    have hn1 : ¬ (3 + t.val = 1) := by omega
    have hn2 : ¬ (3 + t.val = 2) := by omega
    rw [ite_F hn0, ite_F hn1, ite_F hn2]
    exact congrArg (X r) (Fin.ext (by dsimp only; omega))
  have hpref :
      sumFin 3 (fun k => CRing.mul (matMul H (pathAdj (u + 4)) i ⟨k.val, by omega⟩) (H j ⟨k.val, by omega⟩)) =
      CRing.add (CRing.mul (h1 i) (h2 j)) (CRing.mul (h2 i) (h1 j)) := by
    simp only [sumFin, CRing.zero_add, Fin.val_castSucc, Fin.val_last]
    have hc0 : matMul H (pathAdj (u + 4)) i ⟨0, by omega⟩ = h2 i := by
      rw [matMul_pathAdj_entry]; simp only [Nat.lt_irrefl, dite_false, CRing.zero_add]
      rw [dite_T (by omega : 0 + 1 < u + 4)]; exact hH1 i
    have hc1 : matMul H (pathAdj (u + 4)) i ⟨1, by omega⟩ = h1 i := by
      rw [matMul_pathAdj_entry]
      rw [dite_T (by omega : 0 < 1), dite_T (by omega : 1 + 1 < u + 4)]
      dsimp only
      rw [hH0 i, hH2 i, CRing.add_zero]
    rw [hc0, hc1, hH0 j, hH1 j, hH2 j, CRing.mul_zero, CRing.add_zero, CRing.add_comm]
  have htail :
      sumFin (u + 1) (fun t => CRing.mul (matMul H (pathAdj (u + 4)) i ⟨3 + t.val, by omega⟩)
                                         (H j ⟨3 + t.val, by omega⟩)) =
      sumFin (u + 1) (fun t => CRing.mul (matMul X (pathAdj (u + 1)) i t) (X j t)) := by
    refine sumFin_congr (u + 1) (fun t => ?_)
    rw [hHt j t]
    congr 1
    rw [matMul_pathAdj_entry, matMul_pathAdj_entry]
    congr 1
    · by_cases ht0 : 0 < t.val
      · rw [dite_T (by omega : 0 < 3 + t.val), dite_T ht0]
        have hidx : (⟨3 + t.val - 1, by omega⟩ : Fin (u + 4)) = ⟨3 + (t.val - 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]; exact hHt i ⟨t.val - 1, by omega⟩
      · rw [dite_T (by omega : 0 < 3 + t.val), dite_F ht0]
        have hidx : (⟨3 + t.val - 1, by omega⟩ : Fin (u + 4)) = ⟨2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]; exact hH2 i
    · by_cases ht1 : t.val + 1 < u + 1
      · rw [dite_T (by omega : 3 + t.val + 1 < u + 4), dite_T ht1]
        have hidx : (⟨3 + t.val + 1, by omega⟩ : Fin (u + 4)) = ⟨3 + (t.val + 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]; exact hHt i ⟨t.val + 1, ht1⟩
      · rw [dite_F (by omega : ¬ (3 + t.val + 1 < u + 4)), dite_F ht1]
  rw [hpref, htail]

/-- Principal Theorem 2b (Full Ambient Operator `R_0 .. R_5` Reversal Invariance for ALL `u >= 1`):
    For ANY `u >= 1`, ANY `CRing R`, ANY `h_1, h_2 : Vec u R`, and ANY `X : Mat u (u + 1) R`,
    the balanced `(3u + 5) x (3u + 5)` operators `M([h_1, h_2, 0 | X])` and
    `M([h_1, h_2, 0 | X P_{u+1}])` have IDENTICAL boundary matrix moments `R_k = (L_k, m_k, alpha_k)`
    for EVERY `k <= 5`! -/
theorem reversal_preserves_R0_to_R5 {u : Nat} (hu : 1 ≤ u)
    (h1 h2 : Vec u R) (X : Mat u (u + 1) R) :
    let H1 := buildBalancedH h1 h2 (vecZero u) X
    let H2 := buildBalancedH h1 h2 (vecZero u) (matMul X (revMat (u + 1)))
    ∀ k, k ≤ 5 → obsBlock (by omega : 0 < u + 4) H1 k = obsBlock (by omega : 0 < u + 4) H2 k := by
  intro H1 H2
  have hL : 0 < u + 4 := by omega
  have hL2 : 2 ≤ u + 4 := by omega
  have hL3 : 3 ≤ u + 4 := by omega
  have hG0 := G0_reversal_invariant X
  have hXXt : matMul (matMul X (revMat (u + 1))) (matTrans (matMul X (revMat (u + 1)))) =
              matMul X (matTrans X) := congrArg Prod.fst hG0
  have hXTXt : matMul (matMul X (revMat (u + 1)))
                 (matMul (pathAdj (u + 1)) (matTrans (matMul X (revMat (u + 1))))) =
               matMul X (matMul (pathAdj (u + 1)) (matTrans X)) := congrArg Prod.snd hG0
  have hH1_c0 : matCol H1 ⟨0, hL⟩ = h1 := rfl
  have hH2_c0 : matCol H2 ⟨0, hL⟩ = h1 := rfl
  have hH1_c1 : matCol H1 ⟨1, by omega⟩ = h2 := rfl
  have hH2_c1 : matCol H2 ⟨1, by omega⟩ = h2 := rfl
  have hH1_c2 : matCol H1 ⟨2, by omega⟩ = vecZero u := rfl
  have hH2_c2 : matCol H2 ⟨2, by omega⟩ = vecZero u := rfl
  have hHHt_eq : matMul H1 (matTrans H1) = matMul H2 (matTrans H2) := by
    unfold H1 H2
    rw [buildBalancedH_HHt, buildBalancedH_HHt, hXXt]
  have hHTHt_eq : matMul H1 (matMul (pathAdj (u + 4)) (matTrans H1)) =
                  matMul H2 (matMul (pathAdj (u + 4)) (matTrans H2)) := by
    unfold H1 H2
    rw [buildBalancedH_HTHt, buildBalancedH_HTHt, hXTXt]
  have hL4 : L_block hL H1 4 = L_block hL H2 4 := by
    rw [L4_eq, L4_eq, hHHt_eq]
  have hL5 : L_block hL H1 5 = L_block hL H2 5 := by
    rw [L5_eq, L5_eq, hHTHt_eq]
  -- Helper: compute m_vec 5 from L_4, h_1, h_3!
  have hm5_eq : ∀ H : Mat u (u + 4) R,
      m_vec hL H 5 = fun i =>
        CRing.add (CRing.add (CRing.add (H i ⟨0, hL⟩) (CRing.mul CRing.two (H i ⟨0, hL⟩)))
                             (matVec (matMul H (matTrans H)) (matCol H ⟨0, hL⟩) i))
                  (H i ⟨2, by omega⟩) := by
    intro H
    funext i
    have h5 : (5 : Nat) = 2 + 3 := rfl
    rw [h5, m_vec_eq_dot, iterM_2_eS, iterM_3_eSLast hL3]
    unfold State.dot
    have hd1 : vecDot (stdBasis (R := R) u i) (matCol H ⟨0, hL⟩) = H i ⟨0, hL⟩ := by
      unfold vecDot stdBasis matCol
      rw [sumFin_congr u (g := fun t => if t = i then H t ⟨0, hL⟩ else CRing.zero)]
      · exact sumFin_ite_eq' u i (fun t => H t ⟨0, hL⟩)
      · intro t; by_cases h : t = i <;> simp [h, CRing.one_mul, CRing.zero_mul]
    have hd2 : vecDot (vecZero (R := R) u) (matCol H ⟨1, by omega⟩) = CRing.zero := by
      unfold vecDot vecZero; rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]; exact sumFin_zero u
    have hd3 : vecDot (matCol (matTrans H) i)
                      (vecAdd (vecAdd (vecScale CRing.two (stdBasis (u + 4) ⟨0, hL⟩))
                                      (matVec (matTrans H) (matCol H ⟨0, hL⟩)))
                              (stdBasis (u + 4) ⟨2, by omega⟩)) =
               CRing.add (CRing.add (CRing.mul CRing.two (H i ⟨0, hL⟩))
                                    (matVec (matMul H (matTrans H)) (matCol H ⟨0, hL⟩) i))
                         (H i ⟨2, by omega⟩) := by
      rw [vecDot_add_right, vecDot_add_right, vecDot_scale_right]
      have ha : vecDot (matCol (matTrans H) i) (stdBasis (u + 4) ⟨0, hL⟩) = H i ⟨0, hL⟩ := by
        unfold vecDot matCol matTrans stdBasis
        exact sumFin_mul_delta (u + 4) ⟨0, hL⟩ (fun t => H i t)
      have hc : vecDot (matCol (matTrans H) i) (stdBasis (u + 4) ⟨2, by omega⟩) = H i ⟨2, by omega⟩ := by
        unfold vecDot matCol matTrans stdBasis
        exact sumFin_mul_delta (u + 4) ⟨2, by omega⟩ (fun t => H i t)
      have hb : vecDot (matCol (matTrans H) i) (matVec (matTrans H) (matCol H ⟨0, hL⟩)) =
                matVec (matMul H (matTrans H)) (matCol H ⟨0, hL⟩) i := by
        rw [matMul_vec]; rfl
      rw [ha, hb, hc]
    rw [hd1, CRing.zero_mul, CRing.add_zero, hd2, CRing.zero_add, hd3, ← CRing.add_assoc, ← CRing.add_assoc]
  -- Helper: compute alpha_val 4 and alpha_val 5!
  have ha4_eq : ∀ H : Mat u (u + 4) R,
      alpha_val hL H 4 =
        CRing.add (CRing.add CRing.one (vecDot (matCol H ⟨0, hL⟩) (matCol H ⟨0, hL⟩))) CRing.one := by
    intro H
    change alpha_val hL H (2 + 2) = _
    rw [alpha_val_eq_dot, iterM_2_eSLast hL2]
    unfold State.dot
    have hz : vecDot (vecZero (R := R) u) (vecZero u) = CRing.zero := by
      unfold vecDot vecZero; rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]; exact sumFin_zero u
    have he : vecDot (stdBasis (R := R) (u + 4) ⟨1, by omega⟩) (stdBasis (u + 4) ⟨1, by omega⟩) = CRing.one := by
      unfold vecDot stdBasis
      rw [sumFin_congr (u + 4) (g := fun t => if t = ⟨1, by omega⟩ then (CRing.one : R) else CRing.zero)]
      · exact sumFin_ite_eq' (u + 4) ⟨1, by omega⟩ (fun _ => CRing.one)
      · intro t; by_cases h : t = ⟨1, by omega⟩
        · rw [ite_T h, CRing.one_mul]
        · rw [ite_F h, CRing.zero_mul]
    rw [hz, CRing.one_mul, CRing.zero_add, he, CRing.add_assoc]
  have ha5_eq : ∀ H : Mat u (u + 4) R,
      alpha_val hL H 5 =
        CRing.add (vecDot (matCol H ⟨0, hL⟩) (matCol H ⟨1, by omega⟩))
                  (vecDot (matCol H ⟨0, hL⟩) (matCol H ⟨1, by omega⟩)) := by
    intro H
    change alpha_val hL H (2 + 3) = _
    rw [alpha_val_eq_dot, iterM_2_eSLast hL2, iterM_3_eSLast hL3]
    unfold State.dot
    have hz : vecDot (vecZero (R := R) u) (matCol H ⟨0, hL⟩) = CRing.zero := by
      unfold vecDot vecZero; rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]; exact sumFin_zero u
    have hw : vecDot (stdBasis (R := R) (u + 4) ⟨1, by omega⟩)
                     (vecAdd (vecAdd (vecScale CRing.two (stdBasis (u + 4) ⟨0, hL⟩))
                                     (matVec (matTrans H) (matCol H ⟨0, hL⟩)))
                             (stdBasis (u + 4) ⟨2, by omega⟩)) =
              vecDot (matCol H ⟨0, hL⟩) (matCol H ⟨1, by omega⟩) := by
      rw [vecDot_add_right, vecDot_add_right, vecDot_scale_right]
      have h10 : vecDot (stdBasis (R := R) (u + 4) ⟨1, by omega⟩) (stdBasis (u + 4) ⟨0, hL⟩) = CRing.zero := by
        unfold vecDot stdBasis
        have hne : (⟨1, by omega⟩ : Fin (u + 4)) ≠ ⟨0, hL⟩ := fun hc => by
          have hv := congrArg Fin.val hc; dsimp only at hv; omega
        rw [sumFin_congr (u + 4) (g := fun _ => CRing.zero)]
        · exact sumFin_zero (u + 4)
        · intro t; by_cases h : t = ⟨1, by omega⟩
          · subst h; rw [ite_T rfl, ite_F hne, CRing.mul_zero]
          · rw [ite_F h, CRing.zero_mul]
      have h12 : vecDot (stdBasis (R := R) (u + 4) ⟨1, by omega⟩) (stdBasis (u + 4) ⟨2, by omega⟩) = CRing.zero := by
        unfold vecDot stdBasis
        have hne : (⟨1, by omega⟩ : Fin (u + 4)) ≠ ⟨2, by omega⟩ := fun hc => by
          have hv := congrArg Fin.val hc; dsimp only at hv; omega
        rw [sumFin_congr (u + 4) (g := fun _ => CRing.zero)]
        · exact sumFin_zero (u + 4)
        · intro t; by_cases h : t = ⟨1, by omega⟩
          · subst h; rw [ite_T rfl, ite_F hne, CRing.mul_zero]
          · rw [ite_F h, CRing.zero_mul]
      have h1H : vecDot (stdBasis (R := R) (u + 4) ⟨1, by omega⟩)
                        (matVec (matTrans H) (matCol H ⟨0, hL⟩)) =
                 vecDot (matCol H ⟨0, hL⟩) (matCol H ⟨1, by omega⟩) := by
        rw [vecDot_matVec, matTrans_trans, matVec_stdBasis, vecDot_comm]
      rw [h10, CRing.mul_zero, CRing.zero_add, h12, CRing.add_zero, h1H]
    rw [hz, CRing.mul_zero, CRing.zero_add, CRing.zero_add, hw]
  -- Now dispatch k = 0, 1, 2, 3, 4, 5!
  intro k hk
  match k with
  | 0 => rfl
  | 1 =>
    unfold obsBlock L_block m_vec alpha_val
    simp only [iterM_1_eS, iterM_1_eSLast]
  | 2 =>
    unfold obsBlock L_block m_vec alpha_val
    simp only [iterM_2_eS, iterM_2_eSLast hL2]
  | 3 =>
    unfold obsBlock L_block m_vec alpha_val
    simp only [iterM_3_eS, iterM_3_eSLast hL3, hH1_c0, hH2_c0]
  | 4 =>
    unfold obsBlock
    refine Prod.ext hL4 (Prod.ext ?_ ?_)
    · dsimp only
      funext i
      change m_vec hL H1 (2 + 2) i = m_vec hL H2 (2 + 2) i
      rw [m_vec_eq_dot, m_vec_eq_dot, iterM_2_eS, iterM_2_eS, iterM_2_eSLast hL2, iterM_2_eSLast hL2]
      unfold State.dot
      have h1 : vecDot (matCol (matTrans H1) i) (stdBasis (u + 4) ⟨1, by omega⟩) = H1 i ⟨1, by omega⟩ := by
        unfold vecDot matCol matTrans stdBasis; exact sumFin_mul_delta (u + 4) ⟨1, by omega⟩ (fun t => H1 i t)
      have h2 : vecDot (matCol (matTrans H2) i) (stdBasis (u + 4) ⟨1, by omega⟩) = H2 i ⟨1, by omega⟩ := by
        unfold vecDot matCol matTrans stdBasis; exact sumFin_mul_delta (u + 4) ⟨1, by omega⟩ (fun t => H2 i t)
      rw [h1, h2]
      have hz1 : vecDot (vecZero (R := R) u) (matCol H1 ⟨0, hL⟩) = CRing.zero := by
        unfold vecDot vecZero; rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]; exact sumFin_zero u
      have hz2 : vecDot (vecZero (R := R) u) (matCol H2 ⟨0, hL⟩) = CRing.zero := by
        unfold vecDot vecZero; rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]; exact sumFin_zero u
      rw [hz1, hz2]; rfl
    · dsimp only; rw [ha4_eq, ha4_eq, hH1_c0, hH2_c0]
  | 5 =>
    unfold obsBlock
    refine Prod.ext hL5 (Prod.ext ?_ ?_)
    · dsimp only; rw [hm5_eq, hm5_eq, hHHt_eq]
      funext i
      have hc0 : H1 i ⟨0, hL⟩ = H2 i ⟨0, hL⟩ := rfl
      have hc2 : H1 i ⟨2, by omega⟩ = H2 i ⟨2, by omega⟩ := rfl
      rw [hc0, hc2, hH1_c0, hH2_c0]
    · dsimp only; rw [ha5_eq, ha5_eq, hH1_c0, hH2_c0, hH1_c1, hH2_c1]
  | k + 6 => omega

/-- Exact formula for `m_6` of any `H : Mat u (u + 4) R`:
    `m_6 = L_4 h_2 + L_5 h_1 + 3 h_2 + h_4` (so if `h_1, h_2, L_4, L_5` match, `m_6`
    uniquely determines `h_4`!). -/
theorem m6_eq {u : Nat} (H : Mat u (u + 4) R) :
    have hL : 0 < u + 4 := by omega
    m_vec hL H 6 =
      vecAdd (vecAdd (matVec (L_block hL H 4) (matCol H ⟨1, by omega⟩))
                     (matVec (L_block hL H 5) (matCol H ⟨0, hL⟩)))
             (vecAdd (vecAdd (vecScale CRing.two (matCol H ⟨1, by omega⟩)) (matCol H ⟨1, by omega⟩))
                     (matCol H ⟨3, by omega⟩)) := by
  intro hL
  have hL3 : 3 ≤ u + 4 := by omega
  funext i
  have h6 : (6 : Nat) = 3 + 3 := rfl
  rw [h6, m_vec_eq_dot, iterM_3_eS, iterM_3_eSLast hL3, L4_eq, L5_eq]
  unfold State.dot
  have hz1 : vecDot (vecZero (R := R) u) (matCol H ⟨0, hL⟩) = CRing.zero := by
    unfold vecDot vecZero; rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]; exact sumFin_zero u
  rw [hz1, CRing.mul_zero, CRing.zero_add, CRing.zero_add]
  have hU : vecDot (vecAdd (stdBasis (R := R) u i) (matCol (matMul H (matTrans H)) i))
                   (matCol H ⟨1, by omega⟩) =
            matVec (matAdd (matId u) (matMul H (matTrans H))) (matCol H ⟨1, by omega⟩) i := by
    rw [matVec_matAdd, matVec_id, vecDot_add_left]
    unfold vecAdd
    congr 1
    · unfold vecDot stdBasis matCol
      rw [sumFin_congr u (g := fun t => if t = i then H t ⟨1, by omega⟩ else CRing.zero)]
      · exact sumFin_ite_eq' u i (fun t => H t ⟨1, by omega⟩)
      · intro t; by_cases h : t = i <;> simp [h, CRing.one_mul, CRing.zero_mul]
    · unfold vecDot matCol matMul matVec matTrans
      refine sumFin_congr u (fun t => ?_)
      congr 1
      exact sumFin_congr (u + 4) (fun r => CRing.mul_comm (H t r) (H i r))
  have hW : vecDot (matCol (matMul (pathAdj (u + 4)) (matTrans H)) i)
                   (vecAdd (vecAdd (vecScale CRing.two (stdBasis (u + 4) ⟨0, hL⟩))
                                   (matVec (matTrans H) (matCol H ⟨0, hL⟩)))
                           (stdBasis (u + 4) ⟨2, by omega⟩)) =
            CRing.add (matVec (matMul H (matMul (pathAdj (u + 4)) (matTrans H))) (matCol H ⟨0, hL⟩) i)
                      (CRing.add (CRing.add (CRing.mul CRing.two (H i ⟨1, by omega⟩)) (H i ⟨1, by omega⟩))
                                 (H i ⟨3, by omega⟩)) := by
    rw [vecDot_add_right, vecDot_add_right, vecDot_scale_right]
    have hcol_T : ∀ k : Fin (u + 4),
        vecDot (matCol (matMul (pathAdj (u + 4)) (matTrans H)) i) (stdBasis (u + 4) k) =
        matMul H (pathAdj (u + 4)) i k := by
      intro k
      unfold vecDot matCol stdBasis
      rw [sumFin_mul_delta (u + 4) k]
      unfold matMul matTrans
      refine sumFin_congr (u + 4) (fun t => ?_)
      have hp : pathAdj (R := R) (u + 4) k t = pathAdj (u + 4) t k := congrFun (congrFun (pathAdj_sym (u + 4)) t) k
      rw [hp, CRing.mul_comm]
    have h0 : vecDot (matCol (matMul (pathAdj (u + 4)) (matTrans H)) i) (stdBasis (u + 4) ⟨0, hL⟩) =
              H i ⟨1, by omega⟩ := by
      rw [hcol_T, matMul_pathAdj_entry]
      simp only [Nat.lt_irrefl, dite_false, CRing.zero_add]
      rw [dite_T (by omega : 0 + 1 < u + 4)]
    have h2 : vecDot (matCol (matMul (pathAdj (u + 4)) (matTrans H)) i) (stdBasis (u + 4) ⟨2, by omega⟩) =
              CRing.add (H i ⟨1, by omega⟩) (H i ⟨3, by omega⟩) := by
      rw [hcol_T, matMul_pathAdj_entry]
      rw [dite_T (by omega : 0 < 2), dite_T (by omega : 2 + 1 < u + 4)]
      rfl
    have hH : vecDot (matCol (matMul (pathAdj (u + 4)) (matTrans H)) i)
                     (matVec (matTrans H) (matCol H ⟨0, hL⟩)) =
              matVec (matMul H (matMul (pathAdj (u + 4)) (matTrans H))) (matCol H ⟨0, hL⟩) i := by
      have htrans_col : matCol (matMul (pathAdj (u + 4)) (matTrans H)) i =
                        fun t => matMul H (pathAdj (u + 4)) i t := by
        funext t; unfold matCol matMul matTrans
        refine sumFin_congr (u + 4) (fun r => ?_)
        have hp : pathAdj (R := R) (u + 4) t r = pathAdj (u + 4) r t := congrFun (congrFun (pathAdj_sym (u + 4)) r) t
        rw [hp, CRing.mul_comm]
      rw [htrans_col, ← matMul_assoc, matMul_vec]
      rfl
    rw [h0, h2, hH]
    generalize CRing.mul CRing.two (H i ⟨1, by omega⟩) = t2
    generalize matVec (matMul H (matMul (pathAdj (u + 4)) (matTrans H))) (matCol H ⟨0, hL⟩) i = mL5
    generalize H i ⟨1, by omega⟩ = h1v
    generalize H i ⟨3, by omega⟩ = h3v
    rw [CRing.add_comm t2 mL5, CRing.add_assoc mL5 t2, ← CRing.add_assoc t2 h1v h3v]
  rw [hU, hW]
  unfold vecAdd vecScale matCol
  rw [← CRing.add_assoc]

end ReversalAndMoments


-- ============================================================================
-- PART 3: Exact Directional Derivative DG_0(X)[D] and Block Decomposition at X_0
-- ============================================================================

section DirectionalDerivative

variable {R : Type} [CRing R]

/-- Exact directional derivative of `G_0(X) = (X X^T, X T_{u+1} X^T)` at `X` along `D`. -/
def DG0 {u : Nat} (X D : Mat u (u + 1) R) : Mat u u R × Mat u u R :=
  (matAdd (matMul D (matTrans X)) (matMul X (matTrans D)),
   matAdd (matMul D (matMul (pathAdj (u + 1)) (matTrans X)))
          (matMul X (matMul (pathAdj (u + 1)) (matTrans D))))

/-- Principal Theorem 3a (Exact Polynomial Taylor Identity):
    `G_0(X + t D) = G_0(X) + t DG_0(X)[D] + t^2 G_0(D)` for EVERY `X, D` and scalar `t`. -/
theorem G0_taylor_exact {u : Nat} (X D : Mat u (u + 1) R) (t : R) :
    let X' := matAdd X (matScale t D)
    G0 X' =
      (matAdd (matAdd (G0 X).1 (matScale t (DG0 X D).1)) (matScale (CRing.mul t t) (G0 D).1),
       matAdd (matAdd (G0 X).2 (matScale t (DG0 X D).2)) (matScale (CRing.mul t t) (G0 D).2)) := by
  intro X'
  have h1 : matMul X' (matTrans X') =
      matAdd (matAdd (matMul X (matTrans X)) (matScale t (DG0 X D).1))
             (matScale (CRing.mul t t) (matMul D (matTrans D))) := by
    unfold X' DG0
    rw [matTrans_add, matTrans_scale, matMul_add_left, matMul_add_right, matMul_add_right,
        matMul_scale_left, matMul_scale_right, matMul_scale_left, matMul_scale_right]
    funext i j; unfold matAdd matScale
    rw [CRing.left_distrib, CRing.mul_assoc]
    rw [CRing.add_assoc (matMul X (matTrans X) i j),
        CRing.add_comm (CRing.mul t (matMul X (matTrans D) i j)),
        ← CRing.add_assoc (matMul X (matTrans X) i j),
        CRing.add_assoc (matMul X (matTrans X) i j),
        CRing.add_assoc (CRing.mul t (matMul D (matTrans X) i j)),
        CRing.add_comm (CRing.mul t (CRing.mul t (matMul D (matTrans D) i j))),
        ← CRing.add_assoc (CRing.mul t (matMul D (matTrans X) i j)),
        ← CRing.add_assoc (matMul X (matTrans X) i j)]
  have h2 : matMul X' (matMul (pathAdj (u + 1)) (matTrans X')) =
      matAdd (matAdd (matMul X (matMul (pathAdj (u + 1)) (matTrans X))) (matScale t (DG0 X D).2))
             (matScale (CRing.mul t t) (matMul D (matMul (pathAdj (u + 1)) (matTrans D)))) := by
    unfold X' DG0
    rw [matTrans_add, matTrans_scale, matMul_add_right, matMul_scale_right,
        matMul_add_left, matMul_add_right, matMul_add_right,
        matMul_scale_left, matMul_scale_right, matMul_scale_left, matMul_scale_right]
    funext i j; unfold matAdd matScale
    rw [CRing.left_distrib, CRing.mul_assoc]
    rw [CRing.add_assoc (matMul X (matMul (pathAdj (u + 1)) (matTrans X)) i j),
        CRing.add_comm (CRing.mul t (matMul X (matMul (pathAdj (u + 1)) (matTrans D)) i j)),
        ← CRing.add_assoc (matMul X (matMul (pathAdj (u + 1)) (matTrans X)) i j),
        CRing.add_assoc (matMul X (matMul (pathAdj (u + 1)) (matTrans X)) i j),
        CRing.add_assoc (CRing.mul t (matMul D (matMul (pathAdj (u + 1)) (matTrans X)) i j)),
        CRing.add_comm (CRing.mul t (CRing.mul t (matMul D (matMul (pathAdj (u + 1)) (matTrans D)) i j))),
        ← CRing.add_assoc (CRing.mul t (matMul D (matMul (pathAdj (u + 1)) (matTrans X)) i j)),
        ← CRing.add_assoc (matMul X (matMul (pathAdj (u + 1)) (matTrans X)) i j)]
  exact Prod.ext h1 h2

/-- Base point `X_0 = [I_u | 0] : Mat u (u + 1) R`. -/
def X0 (u : Nat) : Mat u (u + 1) R :=
  fun i j => if i.val = j.val then CRing.one else CRing.zero

/-- Block decomposition `D = [A | z]` of a tangent matrix `D : Mat u (u + 1) R`. -/
def blockA {u : Nat} (D : Mat u (u + 1) R) : Mat u u R :=
  fun i j => D i j.castSucc

def blockZ {u : Nat} (D : Mat u (u + 1) R) : Vec u R :=
  fun i => D i (Fin.last u)

omit [CRing R] in
theorem mat_ext_blocks {u : Nat} {D1 D2 : Mat u (u + 1) R}
    (hA : blockA D1 = blockA D2) (hZ : blockZ D1 = blockZ D2) : D1 = D2 := by
  funext i j
  by_cases hj : j = Fin.last u
  · subst hj; exact congrFun hZ i
  · have hlt : j.val < u := by have := j.isLt; have : j.val ≠ u := fun hc => hj (Fin.ext hc); omega
    have hj_eq : j = (⟨j.val, hlt⟩ : Fin u).castSucc := Fin.ext rfl
    rw [hj_eq]
    exact congrFun (congrFun hA i) ⟨j.val, hlt⟩

/-- Principal Theorem 3b (Exact Block Formula for `DG_0(X_0)[A | z]` for ALL `u >= 1`):
    1. `(DG_0(X_0)[D]).1 = A + A^T`.
    2. `(DG_0(X_0)[D]).2 = A T_u + T_u A^T + z e_{u-1}^T + e_{u-1} z^T`. -/
theorem DG0_at_X0 {u : Nat} (hu : 0 < u) (D : Mat u (u + 1) R) :
    let A := blockA D
    let z := blockZ D
    let eLast := stdBasis (R := R) u ⟨u - 1, by omega⟩
    (DG0 (X0 u) D).1 = matAdd A (matTrans A) ∧
    (DG0 (X0 u) D).2 =
      matAdd (matAdd (matMul A (pathAdj u)) (matMul (pathAdj u) (matTrans A)))
             (matAdd (outer z eLast) (outer eLast z)) := by
  intro A z eLast
  have hDX0 : matMul D (matTrans (X0 u)) = A := by
    funext i j
    unfold matMul matTrans X0 A blockA
    simp only [sumFin]
    have hlast : ¬ (j.val = (Fin.last u).val) := by simp only [Fin.val_last]; omega
    rw [ite_F hlast, CRing.mul_zero, CRing.add_zero]
    have hcongr : ∀ t : Fin u,
        CRing.mul (D i t.castSucc) (if j.val = t.castSucc.val then (CRing.one : R) else CRing.zero) =
        CRing.mul (D i t.castSucc) (if t = j then CRing.one else CRing.zero) := by
      intro t
      by_cases h : t = j
      · subst h; dsimp only [Fin.val_castSucc]; rw [ite_T rfl, ite_T rfl]
      · have hne : ¬ (j.val = t.castSucc.val) := fun hc => h (Fin.ext (by simp only [Fin.val_castSucc] at hc; omega))
        rw [ite_F hne, ite_F h]
    rw [sumFin_congr u hcongr]
    exact sumFin_mul_delta u j (fun t => D i t.castSucc)
  have hX0Dt : matMul (X0 u) (matTrans D) = matTrans A := by
    have h := congrArg matTrans hDX0
    rw [matTrans_mul, matTrans_trans] at h
    exact h
  have h1 : (DG0 (X0 u) D).1 = matAdd A (matTrans A) := by
    unfold DG0; dsimp only; rw [hDX0, hX0Dt]
  -- Compute D * T_{u+1} * X_0^T = A * T_u + z * e_{u-1}^T!
  have hDTX0 : matMul D (matMul (pathAdj (u + 1)) (matTrans (X0 u))) =
               matAdd (matMul A (pathAdj u)) (outer z eLast) := by
    rw [← matMul_assoc]
    funext i j
    change sumFin (u + 1) (fun t => CRing.mul (matMul D (pathAdj (u + 1)) i t) (X0 u j t)) = _
    unfold X0
    simp only [sumFin]
    have hlast : ¬ (j.val = (Fin.last u).val) := by simp only [Fin.val_last]; omega
    rw [ite_F hlast, CRing.mul_zero, CRing.add_zero]
    have hcongr : ∀ t : Fin u,
        CRing.mul (matMul D (pathAdj (u + 1)) i t.castSucc)
                  (if j.val = t.castSucc.val then (CRing.one : R) else CRing.zero) =
        CRing.mul (matMul D (pathAdj (u + 1)) i t.castSucc)
                  (if t = j then CRing.one else CRing.zero) := by
      intro t
      by_cases h : t = j
      · subst h; dsimp only [Fin.val_castSucc]; rw [ite_T rfl, ite_T rfl]
      · have hne : ¬ (j.val = t.castSucc.val) := fun hc => h (Fin.ext (by simp only [Fin.val_castSucc] at hc; omega))
        rw [ite_F hne, ite_F h]
    rw [sumFin_congr u hcongr, sumFin_mul_delta u j (fun t => matMul D (pathAdj (u + 1)) i t.castSucc)]
    -- Now expand matMul D (pathAdj (u+1)) i j.castSucc by splitting Fin (u+1) into Fin u + last u!
    unfold matMul matAdd outer A blockA z blockZ eLast stdBasis
    simp only [sumFin]
    congr 1
    unfold pathAdj
    dsimp only [Fin.val_last, Fin.val_castSucc]
    by_cases hj : j = ⟨u - 1, by omega⟩
    · subst hj
      dsimp only
      have hor : u + 1 = u - 1 ∨ (u - 1) + 1 = u := Or.inr (by omega)
      rw [ite_T hor, ite_T rfl]
    · have hnor : ¬ (u + 1 = j.val ∨ j.val + 1 = u) := by
        intro hor; rcases hor with h' | h'
        · omega
        · exact hj (Fin.ext (by dsimp only; omega))
      rw [ite_F hnor, ite_F hj]
  have hX0TDt : matMul (X0 u) (matMul (pathAdj (u + 1)) (matTrans D)) =
                matAdd (matMul (pathAdj u) (matTrans A)) (outer eLast z) := by
    have h := congrArg matTrans hDTX0
    rw [matTrans_mul, matTrans_mul, matTrans_trans, pathAdj_sym, matMul_assoc] at h
    rw [h, matTrans_add, matTrans_mul, pathAdj_sym, matTrans_outer]
  have h2 : (DG0 (X0 u) D).2 =
      matAdd (matAdd (matMul A (pathAdj u)) (matMul (pathAdj u) (matTrans A)))
             (matAdd (outer z eLast) (outer eLast z)) := by
    unfold DG0; dsimp only; rw [hDTX0, hX0TDt]
    funext i j; unfold matAdd
    exact CRing.add_four_swap _ _ _ _
  exact ⟨h1, h2⟩

/-- Reversal equivariance of `DG_0`: `DG_0(X P)[D] = DG_0(X)[D P]` for EVERY `X, D`! -/
theorem DG0_reversal_equivariant {u : Nat} (X D : Mat u (u + 1) R) :
    DG0 (matMul X (revMat (u + 1))) D = DG0 X (matMul D (revMat (u + 1))) := by
  unfold DG0
  have hP2 : matMul (revMat (R := R) (u + 1)) (revMat (u + 1)) = matId (u + 1) := revMat_sq (u + 1)
  have hPsym : matTrans (revMat (R := R) (u + 1)) = revMat (u + 1) := revMat_sym (u + 1)
  have hPT : matMul (revMat (R := R) (u + 1)) (pathAdj (u + 1)) =
             matMul (pathAdj (u + 1)) (revMat (u + 1)) := by
    have h := revMat_pathAdj (R := R) (u + 1)
    rw [hPsym] at h
    calc matMul (revMat (u + 1)) (pathAdj (u + 1))
        = matMul (revMat (u + 1)) (matMul (pathAdj (u + 1)) (matId (u + 1))) := by rw [matMul_id_right]
      _ = matMul (matMul (revMat (u + 1)) (matMul (pathAdj (u + 1)) (revMat (u + 1)))) (revMat (u + 1)) := by
            rw [← hP2, ← matMul_assoc (pathAdj (u + 1)), ← matMul_assoc (revMat (u + 1))]
      _ = matMul (pathAdj (u + 1)) (revMat (u + 1)) := by rw [h]
  congr 1
  · congr 1
    · rw [matTrans_mul, hPsym, ← matMul_assoc]
    · rw [matTrans_mul, hPsym, matMul_assoc]
  · congr 1
    · rw [matTrans_mul, hPsym, ← matMul_assoc (pathAdj (u + 1)), ← hPT,
          matMul_assoc (revMat (u + 1)), ← matMul_assoc D]
    · rw [matTrans_mul, hPsym, matMul_assoc X (revMat (u + 1)), ← matMul_assoc (revMat (u + 1)),
          hPT, matMul_assoc (pathAdj (u + 1))]

end DirectionalDerivative


-- ============================================================================
-- PART 4: Pure-Algebraic Trace/Krylov Kernel Proof (ALL u >= 1, char F != 2)
-- ============================================================================

section PureAlgebraicKernelProof

variable {R : Type} [CRing R]

/-- Endpoint Krylov sequence `v_k := T_u^k e_{u-1}` for `0 < u`. -/
def krylovVec (u : Nat) (hu : 0 < u) (k : Nat) : Vec u R :=
  matVec (matPow (pathAdj u) k) (stdBasis u ⟨u - 1, by omega⟩)

/-- Helper: entry `i` of `T_u v` equals `(if i > 0 then v_{i-1} else 0) + (if i+1 < u then v_{i+1} else 0)`. -/
theorem matVec_pathAdj_entry {u : Nat} (v : Vec u R) (i : Fin u) :
    matVec (pathAdj u) v i =
    CRing.add
      (if h0 : 0 < i.val then v ⟨i.val - 1, by omega⟩ else CRing.zero)
      (if h1 : i.val + 1 < u then v ⟨i.val + 1, h1⟩ else CRing.zero) := by
  unfold matVec pathAdj
  have hfn : ∀ j : Fin u,
      CRing.mul (if i.val + 1 = j.val ∨ j.val + 1 = i.val then (CRing.one : R) else CRing.zero) (v j) =
      CRing.add
        (if h0 : 0 < i.val then (if j = ⟨i.val - 1, by omega⟩ then v j else CRing.zero) else CRing.zero)
        (if h1 : i.val + 1 < u then (if j = ⟨i.val + 1, h1⟩ then v j else CRing.zero) else CRing.zero) := by
    intro j
    by_cases hjm : j.val + 1 = i.val
    · have h0 : 0 < i.val := by omega
      have heq : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ite_T (Or.inr hjm), CRing.one_mul, dite_T h0, ite_T heq]
      by_cases h1 : i.val + 1 < u
      · have hne : j ≠ ⟨i.val + 1, h1⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        rw [dite_T h1, ite_F hne, CRing.add_zero]
      · rw [dite_F h1, CRing.add_zero]
    · by_cases hjp : i.val + 1 = j.val
      · have h1 : i.val + 1 < u := by omega
        have heq : j = ⟨i.val + 1, h1⟩ := Fin.ext hjp.symm
        rw [ite_T (Or.inl hjp), CRing.one_mul, dite_T h1, ite_T heq]
        by_cases h0 : 0 < i.val
        · have hne : j ≠ ⟨i.val - 1, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
          rw [dite_T h0, ite_F hne, CRing.zero_add]
        · rw [dite_F h0, CRing.zero_add]
      · have hnor : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
        rw [ite_F hnor, CRing.zero_mul]
        have hz1 : (if h0 : 0 < i.val then (if j = ⟨i.val - 1, by omega⟩ then v j else CRing.zero) else CRing.zero) = CRing.zero := by
          by_cases h0 : 0 < i.val
          · have hne : j ≠ ⟨i.val - 1, by omega⟩ := fun hc => hjm (by have hv := congrArg Fin.val hc; dsimp only at hv; omega)
            rw [dite_T h0, ite_F hne]
          · rw [dite_F h0]
        have hz2 : (if h1 : i.val + 1 < u then (if j = ⟨i.val + 1, h1⟩ then v j else CRing.zero) else CRing.zero) = CRing.zero := by
          by_cases h1 : i.val + 1 < u
          · have hne : j ≠ ⟨i.val + 1, h1⟩ := fun hc => hjp (by have hv := congrArg Fin.val hc; dsimp only at hv; omega)
            rw [dite_T h1, ite_F hne]
          · rw [dite_F h1]
        rw [hz1, hz2, CRing.zero_add]
  rw [sumFin_congr u hfn, sumFin_add]
  congr 1
  · by_cases h0 : 0 < i.val
    · rw [dite_T h0]
      rw [sumFin_congr u (g := fun j => if j = ⟨i.val - 1, by omega⟩ then v j else CRing.zero) (fun _ => dite_T h0)]
      exact sumFin_ite_eq' u ⟨i.val - 1, by omega⟩ v
    · rw [dite_F h0]
      rw [sumFin_congr u (g := fun _ => (CRing.zero : R)) (fun _ => dite_F h0)]
      exact sumFin_zero u
  · by_cases h1 : i.val + 1 < u
    · rw [dite_T h1]
      rw [sumFin_congr u (g := fun j => if j = ⟨i.val + 1, h1⟩ then v j else CRing.zero) (fun _ => dite_T h1)]
      exact sumFin_ite_eq' u ⟨i.val + 1, h1⟩ v
    · rw [dite_F h1]
      rw [sumFin_congr u (g := fun _ => (CRing.zero : R)) (fun _ => dite_F h1)]
      exact sumFin_zero u

/-- Principal Theorem 4a (Anti-Unitriangular Endpoint Krylov Basis for ALL `u >= 1`):
    For every `k < u`:
    - `(T_u^k e_{u-1})_i = 0` whenever `i < u - 1 - k`, and
    - `(T_u^k e_{u-1})_{u - 1 - k} = 1`. -/
theorem krylovVec_anti_unitriangular (u : Nat) (hu : 0 < u) :
    ∀ (k : Nat), k < u →
      (∀ i : Fin u, i.val + k + 1 < u → krylovVec (R := R) u hu k i = CRing.zero) ∧
      krylovVec (R := R) u hu k ⟨u - 1 - k, by omega⟩ = CRing.one
  | 0, _ => by
    constructor
    · intro i hi
      unfold krylovVec matPow; rw [matVec_id]; unfold stdBasis
      have hne : i ≠ ⟨u - 1, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
      rw [ite_F hne]
    · unfold krylovVec matPow; rw [matVec_id]; unfold stdBasis
      have heq : (⟨u - 1 - 0, by omega⟩ : Fin u) = ⟨u - 1, by omega⟩ := Fin.ext (by simp)
      rw [ite_T heq]
  | k + 1, hk => by
    have ⟨ih0, ih1⟩ := krylovVec_anti_unitriangular u hu k (by omega)
    have hstep : krylovVec (R := R) u hu (k + 1) = matVec (pathAdj u) (krylovVec u hu k) := by
      change matVec (matMul (pathAdj u) (matPow (pathAdj u) k)) _ = _
      exact matMul_vec _ _ _
    constructor
    · intro i hi
      rw [hstep, matVec_pathAdj_entry]
      have hz1 : (if h0 : 0 < i.val then krylovVec (R := R) u hu k ⟨i.val - 1, by omega⟩ else CRing.zero) = CRing.zero := by
        by_cases h0 : 0 < i.val
        · rw [dite_T h0]; exact ih0 ⟨i.val - 1, by omega⟩ (by dsimp only; omega)
        · rw [dite_F h0]
      have hz2 : (if h1 : i.val + 1 < u then krylovVec (R := R) u hu k ⟨i.val + 1, h1⟩ else CRing.zero) = CRing.zero := by
        by_cases h1 : i.val + 1 < u
        · rw [dite_T h1]; exact ih0 ⟨i.val + 1, h1⟩ (by dsimp only; omega)
        · rw [dite_F h1]
      rw [hz1, hz2, CRing.zero_add]
    · rw [hstep, matVec_pathAdj_entry]
      have hz1 : (if h0 : 0 < (⟨u - 1 - (k + 1), by omega⟩ : Fin u).val
                  then krylovVec (R := R) u hu k ⟨(⟨u - 1 - (k + 1), by omega⟩ : Fin u).val - 1, by omega⟩
                  else CRing.zero) = CRing.zero := by
        by_cases h0 : 0 < (⟨u - 1 - (k + 1), by omega⟩ : Fin u).val
        · rw [dite_T h0]; exact ih0 _ (by dsimp only; omega)
        · rw [dite_F h0]
      have h1 : (⟨u - 1 - (k + 1), by omega⟩ : Fin u).val + 1 < u := by dsimp only; omega
      rw [hz1, CRing.zero_add, dite_T h1]
      have hidx : (⟨(⟨u - 1 - (k + 1), by omega⟩ : Fin u).val + 1, h1⟩ : Fin u) = ⟨u - 1 - k, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]; exact ih1

/-- Principal Theorem 4b (Krylov Orthogonality Implies Zero Vector, over ANY `CRing R`!):
    If `(T_u^k e_{u-1})^T w = 0` for all `k < u`, then `w = 0`. -/
theorem vec_eq_zero_of_orth_krylov {u : Nat} (hu : 0 < u) (w : Vec u R)
    (horth : ∀ k, k < u → vecDot (krylovVec (R := R) u hu k) w = CRing.zero) :
    w = vecZero u := by
  -- Strong induction on r < u: w (u - 1 - r) = 0!
  have hstrong : ∀ (r : Nat), r < u → w ⟨u - 1 - r, by omega⟩ = CRing.zero := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hr
      have ⟨hzero, hone⟩ := krylovVec_anti_unitriangular (R := R) u hu r hr
      have hdot := horth r hr
      unfold vecDot at hdot
      have hcongr : ∀ i : Fin u,
          CRing.mul (krylovVec (R := R) u hu r i) (w i) =
          if i = ⟨u - 1 - r, by omega⟩ then w i else CRing.zero := by
        intro i
        by_cases heq : i = ⟨u - 1 - r, by omega⟩
        · subst heq; rw [ite_T rfl, hone, CRing.one_mul]
        · rw [ite_F heq]
          by_cases hlt : i.val + r + 1 < u
          · rw [hzero i hlt, CRing.zero_mul]
          · have hgt : u - 1 - r < i.val := by
              have hne : i.val ≠ u - 1 - r := fun hc => heq (Fin.ext hc)
              omega
            have hr' : u - 1 - i.val < r := by omega
            have hi_eq : i = ⟨u - 1 - (u - 1 - i.val), by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hi_eq, ih (u - 1 - i.val) hr' (by omega), CRing.mul_zero]
      rw [sumFin_congr u hcongr, sumFin_ite_eq'] at hdot
      exact hdot
  funext i
  have hr : u - 1 - i.val < u := by omega
  have hi_eq : i = ⟨u - 1 - (u - 1 - i.val), by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hi_eq]; exact hstrong (u - 1 - i.val) hr

/-- Corollary: if `B (T_u^k e_{u-1}) = 0` for all `k < u`, then `B = 0`! -/
theorem mat_eq_zero_of_mul_krylov {u : Nat} (hu : 0 < u) (B : Mat u u R)
    (hB : ∀ k, k < u → matVec B (krylovVec (R := R) u hu k) = vecZero u) :
    B = matZero u u := by
  funext i
  have hrow : (fun j => B i j) = vecZero u := by
    apply vec_eq_zero_of_orth_krylov hu
    intro k hk
    have hi := congrFun (hB k hk) i
    rw [vecDot_comm]; exact hi
  exact hrow

/-- Recursive cyclic expansion coefficients `d_i = c_{u - 1 - i}` so that
    `y = sum_{k < u} c_k (T_u^k e_{u-1})` over ANY `CRing R`! -/
def cyclicCoeffD {u : Nat} (hu : 0 < u) (y : Vec u R) : Nat → R
  | 0 => y ⟨0, hu⟩
  | i + 1 =>
    if hi : i + 1 < u then
      CRing.sub (y ⟨i + 1, hi⟩)
        (sumFin (i + 1) (fun j =>
          CRing.mul (cyclicCoeffD hu y j.val)
                    (krylovVec (R := R) u hu (u - 1 - j.val) ⟨i + 1, hi⟩)))
    else CRing.zero
termination_by i => i
decreasing_by exact j.isLt

/-- Principal Theorem 4c (Endpoint Cyclicity over ANY `CRing R`):
    Every vector `y : Vec u R` lies in the `R`-span of `{T_u^k e_{u-1}}_{k < u}`! -/
theorem exists_krylov_expansion {u : Nat} (hu : 0 < u) (y : Vec u R) :
    ∃ c : Fin u → R, y = vecSum u (fun k => vecScale (c k) (krylovVec (R := R) u hu k.val)) := by
  refine ⟨fun k => cyclicCoeffD hu y (u - 1 - k.val), ?_⟩
  funext i
  rw [vecSum_entry]
  -- Reindex sum over k : Fin u by j = u - 1 - k!
  rw [← sumFin_rev_index u (fun k => vecScale (cyclicCoeffD hu y (u - 1 - k.val)) (krylovVec u hu k.val) i)]
  have hcongr1 :
      sumFin u (fun j => vecScale (cyclicCoeffD hu y (u - 1 - (⟨u - 1 - j.val, by omega⟩ : Fin u).val))
                                  (krylovVec (R := R) u hu (⟨u - 1 - j.val, by omega⟩ : Fin u).val) i) =
      sumFin u (fun j => CRing.mul (cyclicCoeffD hu y j.val)
                                   (krylovVec (R := R) u hu (u - 1 - j.val) i)) := by
    refine sumFin_congr u (fun j => ?_)
    unfold vecScale; dsimp only
    have heq : u - 1 - (u - 1 - j.val) = j.val := by omega
    rw [heq]
  rw [hcongr1]
  -- Split sumFin u at i.val + 1: terms with j > i vanish because i < u - 1 - (u - 1 - j) = j!
  have hlen : u = (i.val + 1) + (u - (i.val + 1)) := by omega
  have hsplit : ∀ (a b : Nat) (heq : a = b) (f : Fin a → R),
      sumFin a f = sumFin b (fun k => f ⟨k.val, heq ▸ k.isLt⟩) := by
    intro a b heq f; subst heq; rfl
  rw [hsplit u ((i.val + 1) + (u - (i.val + 1))) hlen, sumFin_add_split (i.val + 1) (u - (i.val + 1))]
  have htail_zero :
      sumFin (u - (i.val + 1)) (fun t =>
        CRing.mul (cyclicCoeffD hu y ((i.val + 1) + t.val))
                  (krylovVec (R := R) u hu (u - 1 - ((i.val + 1) + t.val)) i)) = CRing.zero := by
    rw [sumFin_congr (u - (i.val + 1)) (g := fun _ => CRing.zero)]
    · exact sumFin_zero _
    · intro t
      have hkt : u - 1 - ((i.val + 1) + t.val) < u := by omega
      have ⟨hzero, _⟩ := krylovVec_anti_unitriangular (R := R) u hu (u - 1 - ((i.val + 1) + t.val)) hkt
      rw [hzero i (by omega), CRing.mul_zero]
  rw [htail_zero, CRing.add_zero]
  -- Now evaluate sumFin (i.val + 1): last term is j = i.val where krylovVec = 1!
  rcases i with ⟨iv, hiv⟩
  dsimp only
  cases iv with
  | zero =>
    simp only [sumFin, CRing.zero_add, Fin.val_last]
    have ⟨_, hone⟩ := krylovVec_anti_unitriangular (R := R) u hu (u - 1 - 0) (by omega)
    have h0eq : (⟨0, hiv⟩ : Fin u) = ⟨u - 1 - (u - 1 - 0), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [h0eq, hone, CRing.mul_one, cyclicCoeffD]
    exact congrArg y (Fin.ext (by dsimp only; omega))
  | succ m =>
    have hlt : m + 1 < u := hiv
    change y ⟨m + 1, hiv⟩ =
      CRing.add
        (sumFin (m + 1) (fun j =>
          CRing.mul (cyclicCoeffD hu y j.val)
                    (krylovVec (R := R) u hu (u - 1 - j.val) ⟨m + 1, hiv⟩)))
        (CRing.mul (cyclicCoeffD hu y (m + 1))
                   (krylovVec (R := R) u hu (u - 1 - (m + 1)) ⟨m + 1, hiv⟩))
    have ⟨_, hone⟩ := krylovVec_anti_unitriangular (R := R) u hu (u - 1 - (m + 1)) (by omega)
    have hmeq : (⟨m + 1, hiv⟩ : Fin u) = ⟨u - 1 - (u - 1 - (m + 1)), by omega⟩ := Fin.ext (by dsimp only; omega)
    have hone' : krylovVec (R := R) u hu (u - 1 - (m + 1)) ⟨m + 1, hiv⟩ = CRing.one := by
      rw [hmeq]; exact hone
    rw [hone', CRing.mul_one]
    have hdef : cyclicCoeffD hu y (m + 1) =
        CRing.sub (y ⟨m + 1, hlt⟩)
          (sumFin (m + 1) (fun j =>
            CRing.mul (cyclicCoeffD hu y j.val)
                      (krylovVec (R := R) u hu (u - 1 - j.val) ⟨m + 1, hlt⟩))) := by
      conv => lhs; unfold cyclicCoeffD
      rw [dite_T hlt]
    rw [hdef, CRing.add_comm, CRing.sub_add_cancel]

/-- Matrix polynomial `q(T_u) = sum_{k < u} c_k T_u^k`. -/
def polyPathAdj (u : Nat) (c : Fin u → R) : Mat u u R :=
  matSum u (fun k => matScale (c k) (matPow (pathAdj u) k.val))

theorem polyPathAdj_sym (u : Nat) (c : Fin u → R) :
    matTrans (polyPathAdj u c) = polyPathAdj u c := by
  unfold polyPathAdj
  rw [matTrans_matSum]
  congr 1; funext k
  rw [matTrans_scale, matPow_sym (pathAdj_sym u) k.val]

theorem polyPathAdj_comm (u : Nat) (c : Fin u → R) :
    matMul (polyPathAdj u c) (pathAdj u) = matMul (pathAdj u) (polyPathAdj u c) := by
  unfold polyPathAdj
  rw [matMul_matSum_left, matMul_matSum_right]
  congr 1; funext k
  rw [matMul_scale_left, matMul_scale_right, ← matPow_comm_base (pathAdj u) k.val]

/-- Principal Theorem 4d (Centralizer of `T_u` is Symmetric Polynomials `q(T_u)` over ANY `CRing R`!):
    If `A T_u = T_u A`, then `∃ c, A = q(T_u)` and consequently `A^T = A`! -/
theorem commuting_with_pathAdj_is_poly_and_sym {u : Nat} (hu : 0 < u) (A : Mat u u R)
    (hcomm : matMul A (pathAdj u) = matMul (pathAdj u) A) :
    (∃ c : Fin u → R, A = polyPathAdj u c) ∧ matTrans A = A := by
  let eLast := stdBasis (R := R) u ⟨u - 1, by omega⟩
  obtain ⟨c, hc⟩ := exists_krylov_expansion hu (matVec A eLast)
  have hpoly_eLast : matVec (polyPathAdj u c) eLast = matVec A eLast := by
    unfold polyPathAdj
    rw [matVec_matSum]
    symm; rw [hc]
    congr 1; funext k
    rw [matVec_matScale]; rfl
  let B := matSub A (polyPathAdj u c)
  have hB_comm : matMul B (pathAdj u) = matMul (pathAdj u) B := by
    unfold B
    rw [matMul_sub_left, matMul_sub_right, hcomm, polyPathAdj_comm]
  have hB_eLast : matVec B eLast = vecZero u := by
    unfold B; rw [matVec_matSub, hpoly_eLast]
    funext i; exact CRing.sub_self _
  have hB_pow : ∀ k : Nat, matMul B (matPow (pathAdj u) k) = matMul (matPow (pathAdj u) k) B := by
    intro k
    induction k with
    | zero => simp only [matPow, matMul_id_right, matMul_id_left]
    | succ m ih =>
      simp only [matPow]
      calc matMul B (matMul (pathAdj u) (matPow (pathAdj u) m))
          = matMul (matMul B (pathAdj u)) (matPow (pathAdj u) m) := (matMul_assoc _ _ _).symm
        _ = matMul (matMul (pathAdj u) B) (matPow (pathAdj u) m) := by rw [hB_comm]
        _ = matMul (pathAdj u) (matMul B (matPow (pathAdj u) m)) := matMul_assoc _ _ _
        _ = matMul (pathAdj u) (matMul (matPow (pathAdj u) m) B) := by rw [ih]
        _ = matMul (matMul (pathAdj u) (matPow (pathAdj u) m)) B := (matMul_assoc _ _ _).symm
  have hB_krylov : ∀ k, k < u → matVec B (krylovVec (R := R) u hu k) = vecZero u := by
    intro k _
    unfold krylovVec
    rw [← matMul_vec, hB_pow k, matMul_vec, hB_eLast, matVec_zero]
  have hB_zero : B = matZero u u := mat_eq_zero_of_mul_krylov hu B hB_krylov
  have hA_eq : A = polyPathAdj u c := by
    funext i j
    have hij := congrFun (congrFun hB_zero i) j
    exact CRing.sub_eq_zero_iff.mp hij
  exact ⟨⟨c, hA_eq⟩, hA_eq ▸ polyPathAdj_sym u c⟩

/-- Principal Theorem 4e (Trace Cancellation Ring Identity):
    If `[A, T_u] + z e_{u-1}^T + e_{u-1} z^T = 0`, then `2 * (T_u^k e_{u-1})^T z = 0` for EVERY `k`. -/
theorem trace_cancellation_krylov {u : Nat} (hu : 0 < u) (A : Mat u u R) (z : Vec u R)
    (heq : matAdd (matSub (matMul A (pathAdj u)) (matMul (pathAdj u) A))
                  (matAdd (outer z (stdBasis u ⟨u - 1, by omega⟩))
                          (outer (stdBasis u ⟨u - 1, by omega⟩) z)) = matZero u u)
    (k : Nat) :
    CRing.mul CRing.two (vecDot (krylovVec (R := R) u hu k) z) = CRing.zero := by
  let eLast := stdBasis (R := R) u ⟨u - 1, by omega⟩
  let Tk := matPow (pathAdj (R := R) u) k
  have hTk_sym : matTrans Tk = Tk := matPow_sym (pathAdj_sym u) k
  have hmul : matMul (matAdd (matSub (matMul A (pathAdj u)) (matMul (pathAdj u) A))
                             (matAdd (outer z eLast) (outer eLast z))) Tk = matZero u u := by
    rw [heq]
    funext i j; unfold matMul matZero
    rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]
    exact sumFin_zero u
  have htr := congrArg matTrace hmul
  rw [matTrace_zero, matMul_add_left, matMul_add_left, matTrace_add, matTrace_add,
      matTrace_commutator_mul_pow A (pathAdj u) k, CRing.zero_add] at htr
  have ht1 : matTrace (matMul (outer z eLast) Tk) = vecDot (krylovVec u hu k) z := by
    rw [matTrace_mul_comm, matTrace_outer, vecDot_matVec, hTk_sym]
    rfl
  have ht2 : matTrace (matMul (outer eLast z) Tk) = vecDot (krylovVec u hu k) z := by
    rw [matTrace_mul_comm, matTrace_outer, vecDot_comm]
    rfl
  rw [ht1, ht2, ← CRing.two_mul] at htr
  exact htr

end PureAlgebraicKernelProof


-- ============================================================================
-- PART 5: Flagship All-u Kernel Triviality, Reversal Transfer, and X_eps != X_eps P
-- ============================================================================

section FieldFlagshipTheorems

variable {F : Type} [CField F]

/-- Principal Theorem 5a (Commuting Skew-Symmetric Matrix Vanishes for ALL `u >= 1`, `char F != 2`):
    `A + A^T = 0` and `A T_u = T_u A ==> A = 0`. -/
theorem skew_commuting_with_pathAdj_eq_zero {u : Nat} (hu : 0 < u) (A : Mat u u F)
    (hskew : matAdd A (matTrans A) = matZero u u)
    (hcomm : matMul A (pathAdj u) = matMul (pathAdj u) A) :
    A = matZero u u := by
  have hsym : matTrans A = A := (commuting_with_pathAdj_is_poly_and_sym hu A hcomm).2
  funext i j
  have hij := congrFun (congrFun hskew i) j
  unfold matAdd matZero at hij
  rw [hsym] at hij
  rw [← CRing.two_mul] at hij
  rcases CField.mul_eq_zero_iff.mp hij with h2 | hA
  · exact absurd h2 CField.two_ne_zero
  · exact hA

/-- FLAGSHIP THEOREM 1 (Universal All-`u` Trivial Kernel of `DG_0(X_0)` over ANY field `char != 2`):
    For EVERY `u >= 1`, ANY `CField F` (`2 != 0`), and ANY `D : Mat u (u + 1) F`:
    `DG_0(X_0)[D] = (0, 0) ==> D = 0`. -/
theorem DG0_X0_ker_trivial {u : Nat} (hu : 0 < u) (D : Mat u (u + 1) F)
    (hker : DG0 (X0 u) D = (matZero u u, matZero u u)) :
    D = matZero u (u + 1) := by
  have ⟨hD1, hD2⟩ := DG0_at_X0 hu D
  have h1 : matAdd (blockA D) (matTrans (blockA D)) = matZero u u :=
    hD1.symm.trans (congrArg Prod.fst hker)
  have hAt : matTrans (blockA D) = matNeg (blockA D) := by
    funext i j
    have hij := congrFun (congrFun h1 i) j
    exact CRing.neg_eq_of_add_eq_zero hij
  have h2_raw :
      matAdd (matAdd (matMul (blockA D) (pathAdj u)) (matMul (pathAdj u) (matTrans (blockA D))))
             (matAdd (outer (blockZ D) (stdBasis u ⟨u - 1, by omega⟩))
                     (outer (stdBasis u ⟨u - 1, by omega⟩) (blockZ D))) = matZero u u :=
    hD2.symm.trans (congrArg Prod.snd hker)
  have h2 :
      matAdd (matSub (matMul (blockA D) (pathAdj u)) (matMul (pathAdj u) (blockA D)))
             (matAdd (outer (blockZ D) (stdBasis u ⟨u - 1, by omega⟩))
                     (outer (stdBasis u ⟨u - 1, by omega⟩) (blockZ D))) = matZero u u := by
    rw [hAt, matMul_neg_right] at h2_raw
    exact h2_raw
  -- Step 1: Trace cancellation + anti-unitriangular Krylov basis ==> z = 0!
  have hZ_zero : blockZ D = vecZero u := by
    apply vec_eq_zero_of_orth_krylov hu
    intro k _
    have h2dot := trace_cancellation_krylov hu (blockA D) (blockZ D) h2 k
    rcases CField.mul_eq_zero_iff.mp h2dot with htwo | hdot
    · exact absurd htwo CField.two_ne_zero
    · exact hdot
  -- Step 2: Substitute z = 0 ==> [A, T_u] = 0 ==> A commutes with T_u and is skew ==> A = 0!
  have hcomm : matMul (blockA D) (pathAdj u) = matMul (pathAdj u) (blockA D) := by
    rw [hZ_zero] at h2
    have houter_zero :
        matAdd (outer (vecZero (R := F) u) (stdBasis u ⟨u - 1, by omega⟩))
               (outer (stdBasis u ⟨u - 1, by omega⟩) (vecZero u)) = matZero u u := by
      funext i j; unfold matAdd outer vecZero matZero
      rw [CRing.zero_mul, CRing.mul_zero, CRing.zero_add]
    rw [houter_zero] at h2
    funext i j
    have hij := congrFun (congrFun h2 i) j
    unfold matAdd matZero at hij
    rw [CRing.add_zero] at hij
    exact CRing.sub_eq_zero_iff.mp hij
  have hA_zero : blockA D = matZero u u :=
    skew_commuting_with_pathAdj_eq_zero hu (blockA D) h1 hcomm
  exact mat_ext_blocks hA_zero hZ_zero

/-- FLAGSHIP THEOREM 2 (Universal All-`u` Trivial Kernel of `DG_0(X_0 P)` via Reversal Transfer):
    For EVERY `u >= 1`, ANY `CField F` (`2 != 0`), and ANY `D : Mat u (u + 1) F`:
    `DG_0(X_0 P_{u+1})[D] = (0, 0) ==> D = 0`. -/
theorem DG0_X0P_ker_trivial {u : Nat} (hu : 0 < u) (D : Mat u (u + 1) F)
    (hker : DG0 (matMul (X0 u) (revMat (u + 1))) D = (matZero u u, matZero u u)) :
    D = matZero u (u + 1) := by
  rw [DG0_reversal_equivariant] at hker
  have hDP_zero : matMul D (revMat (u + 1)) = matZero u (u + 1) :=
    DG0_X0_ker_trivial hu (matMul D (revMat (u + 1))) hker
  calc D = matMul D (matId (u + 1)) := (matMul_id_right D).symm
    _ = matMul D (matMul (revMat (u + 1)) (revMat (u + 1))) := by rw [revMat_sq]
    _ = matMul (matMul D (revMat (u + 1))) (revMat (u + 1)) := (matMul_assoc _ _ _).symm
    _ = matMul (matZero u (u + 1)) (revMat (u + 1)) := by rw [hDP_zero]
    _ = matZero u (u + 1) := by
        funext i j; unfold matMul matZero
        rw [sumFin_congr (u + 1) (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]
        exact sumFin_zero (u + 1)

/-- Strictly positive perturbation `X_eps = X_0 + eps * 1 1^T`. -/
def Xeps (u : Nat) (eps : F) : Mat u (u + 1) F :=
  fun i j => CRing.add (X0 u i j) eps

/-- FLAGSHIP THEOREM 3 (Universal Strict Distinctness `X_eps != X_eps P` for ALL `u >= 1` and ALL `eps`):
    Entry `(0, 0)` of `X_eps` equals `1 + eps`, while entry `(0, 0)` of `X_eps P` equals `eps`,
    so `X_eps != X_eps P` identically for EVERY `u >= 1` and EVERY `eps : F`. -/
theorem Xeps_ne_Xeps_rev {u : Nat} (hu : 0 < u) (eps : F) :
    Xeps u eps ≠ matMul (Xeps u eps) (revMat (u + 1)) := by
  intro heq
  have h00 := congrFun (congrFun heq ⟨0, hu⟩) ⟨0, by omega⟩
  rw [matMul_revMat_entry] at h00
  unfold Xeps X0 at h00
  dsimp only at h00
  have hne : ¬ (0 = u + 1 - 1 - 0) := by omega
  rw [ite_T rfl, ite_F hne, CRing.zero_add] at h00
  have h10 : CRing.one = (CRing.zero : F) := by
    apply CRing.add_right_cancel (a := eps)
    rw [h00, CRing.zero_add]
  exact CField.one_ne_zero h10

/-- FLAGSHIP THEOREM 4 (Universal All-`u` Collision at `R_0..R_5` AND Guaranteed Separation at `m_6`):
    For EVERY `u >= 1`, ANY `CField F`, ANY `h_1, h_2 : Vec u F`, and ANY `eps : F`,
    the balanced matrices `H_1 = [h_1, h_2, 0 | X_eps]` and `H_2 = [h_1, h_2, 0 | X_eps P]`
    are distinct, have IDENTICAL boundary moments `R_0 .. R_5`, and SEPARATE at `m_6` (hence `R_6`)! -/
theorem all_u_reversal_collision_and_R6_separation {u : Nat} (hu : 1 ≤ u)
    (h1 h2 : Vec u F) (eps : F) :
    let H1 := buildBalancedH h1 h2 (vecZero u) (Xeps u eps)
    let H2 := buildBalancedH h1 h2 (vecZero u) (matMul (Xeps u eps) (revMat (u + 1)))
    H1 ≠ H2 ∧
    (∀ k, k ≤ 5 → obsBlock (by omega : 0 < u + 4) H1 k = obsBlock (by omega : 0 < u + 4) H2 k) ∧
    m_vec (by omega : 0 < u + 4) H1 6 ≠ m_vec (by omega : 0 < u + 4) H2 6 := by
  intro H1 H2
  have hu0 : 0 < u := by omega
  have hL : 0 < u + 4 := by omega
  have hR05 := reversal_preserves_R0_to_R5 hu h1 h2 (Xeps u eps)
  have hL4_eq : L_block hL H1 4 = L_block hL H2 4 := congrArg Prod.fst (hR05 4 (by omega))
  have hL5_eq : L_block hL H1 5 = L_block hL H2 5 := congrArg Prod.fst (hR05 5 (by omega))
  have hH1_c0 : matCol H1 ⟨0, hL⟩ = h1 := rfl
  have hH2_c0 : matCol H2 ⟨0, hL⟩ = h1 := rfl
  have hH1_c1 : matCol H1 ⟨1, by omega⟩ = h2 := rfl
  have hH2_c1 : matCol H2 ⟨1, by omega⟩ = h2 := rfl
  have hcol3_ne : H1 ⟨0, hu0⟩ ⟨3, by omega⟩ ≠ H2 ⟨0, hu0⟩ ⟨3, by omega⟩ := by
    intro heq
    have h1_3 : H1 ⟨0, hu0⟩ ⟨3, by omega⟩ = Xeps u eps ⟨0, hu0⟩ ⟨0, by omega⟩ := rfl
    have h2_3 : H2 ⟨0, hu0⟩ ⟨3, by omega⟩ = matMul (Xeps u eps) (revMat (u + 1)) ⟨0, hu0⟩ ⟨0, by omega⟩ := rfl
    rw [h1_3, h2_3, matMul_revMat_entry] at heq
    unfold Xeps X0 at heq
    dsimp only at heq
    have hne : ¬ (0 = u + 1 - 1 - 0) := by omega
    rw [ite_T rfl, ite_F hne, CRing.zero_add] at heq
    have h10 : CRing.one = (CRing.zero : F) := by
      apply CRing.add_right_cancel (a := eps)
      rw [heq, CRing.zero_add]
    exact CField.one_ne_zero h10
  have hH_ne : H1 ≠ H2 := fun heq => hcol3_ne (congrFun (congrFun heq ⟨0, hu0⟩) ⟨3, by omega⟩)
  have hm6_ne : m_vec hL H1 6 ≠ m_vec hL H2 6 := by
    intro hm_eq
    have hi := congrFun hm_eq ⟨0, hu0⟩
    rw [m6_eq H1, m6_eq H2] at hi
    rw [hL4_eq, hL5_eq, hH1_c0, hH2_c0, hH1_c1, hH2_c1] at hi
    unfold vecAdd matCol at hi
    have h1 := CRing.add_left_cancel hi
    have h2 := CRing.add_left_cancel h1
    exact hcol3_ne h2
  exact ⟨hH_ne, hR05, hm6_ne⟩

end FieldFlagshipTheorems

-- Axiom cleanliness audit on all flagship all-u theorems
#print axioms revMat_sym
#print axioms revMat_sq
#print axioms revMat_pathAdj
#print axioms G0_reversal_invariant
#print axioms reversal_preserves_R0_to_R5
#print axioms G0_taylor_exact
#print axioms DG0_at_X0
#print axioms DG0_reversal_equivariant
#print axioms krylovVec_anti_unitriangular
#print axioms vec_eq_zero_of_orth_krylov
#print axioms exists_krylov_expansion
#print axioms commuting_with_pathAdj_is_poly_and_sym
#print axioms trace_cancellation_krylov
#print axioms skew_commuting_with_pathAdj_eq_zero
#print axioms DG0_X0_ker_trivial
#print axioms DG0_X0P_ker_trivial
#print axioms Xeps_ne_Xeps_rev
#print axioms all_u_reversal_collision_and_R6_separation

end SharedAxisAllU
