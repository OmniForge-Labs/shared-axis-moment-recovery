/-!
# Shared-Axis 14D 21-Link Recovery & Identifiability — Core Lean 4 Formalization (`SharedAxis`)

Strictly standalone Core Lean 4 (v4.36.0):
  - ZERO Mathlib
  - ZERO `sorry` / `admit`
  - ZERO `native_decide`
  - ZERO custom axioms (verified by `#print axioms` on every flagship theorem)

Formally certifies eight flagship theorems for boundary-probed coupled chains:
  1. `sym_outer_sum_3d_rank6_exact`: Division-free rank-6 polarization of `u v^T + v u^T` over `Int` (all rings).
  2. `factored_B_known_exact`: Exact factorization `(h1+a) h2^T + h2 (h1+a)^T + a b^T + b a^T` (54 -> 12 muls).
  3. `gamma_vanishing_beta_identity`: Universal algebraic identity `2 * c^T Q v = v^T Q v + c^T Q c - λ^2`
     whenever `v = λ x + c` and `x^T Q x = 1` (justifying the vanishing-β `γ`-branch for all dimensions `u`).
  4. `sum_three_sq_eq_zero` & `kernel_annihilation_Bn_Cn`: Over ordered domains (`Int`, hence `Q`),
     `n^T x = n^T y = n^T z = 0` from `n^T A n = 0`, forcing exact linear annihilation
     `B n = (b^T n) x` and `C n = (a^T n)(a + x) + (b^T n)(b + y)` (singular tails & K=4/5 peeling).
  5. `householder_rank2_commutator_identity`: Universal polynomial identity over `Int` for ANY dimension `n`,
     ANY symmetric `T`, and ALL `w ∈ Z^n`:
     `(s I - 2 w w^T) T (s I - 2 w w^T) - s^2 T = 2 (w r^T + r w^T)` where `r = (w^T T w) w - s (T w)`.
  6. `broken_chain_T2_involution`, `broken_chain_T2_pow`, `broken_chain_klein_V4_invariance`,
     & `broken_chain_V4_all_k_invariant`:
     Proves `T_2^2 = I_2`, `T_2^(2m) = I_2`, `T_2^(2m+1) = T_2` for all `m : Nat`, that all 4 Klein
     four-group transformations `V_4 = {±I_2, ±P_67}` preserve `A_iso = h6 h6^T + h7 h7^T` and
     `B_iso = h6 h7^T + h7 h6^T` identically for ALL `h6, h7 ∈ Z^3`, AND proves UNIVERSALLY by
     14D orthogonal equivariance induction that ALL 4 Klein `V_4` transforms leave the entire 14D
     broken-chain reading sequence `observeRk H true k` IDENTICAL for EVERY `H : H3x7` and EVERY
     depth `k : Nat` (`k = 0, 1, 2, ..., ∞`)!
  7. `sharpness_distance_9_witness`: Exact 14D symmetric matrix-power proof (`M_sym` symmetry proved!)
     that `H_+ = +E_{1,7}` and `H_- = -E_{1,7}` have IDENTICAL `4 × 4` readings `R_0 .. R_8` and diverge
     at `R_9[0,3] = 1 ≠ -1`.
  8. `k5_strictly_positive_collision_witness`: Exact 14D symmetric matrix-power proof that two distinct
     STRICTLY POSITIVE integer matrices `H_1, H_2 ∈ Z_{>0}^{3×7}` have IDENTICAL `R_0 .. R_5` AND
     identical `m_6`, diverging only at `L_6`.
-/

namespace SharedAxis

-- ============================================================================
-- PART 1: Division-Free Rank-6 Symmetric Outer Sum & Factored B_known (Int)
-- ============================================================================

structure Sym3 where
  m00 : Int
  m01 : Int
  m02 : Int
  m11 : Int
  m12 : Int
  m22 : Int
  deriving DecidableEq, Repr

structure Vec3 where
  x0 : Int
  x1 : Int
  x2 : Int
  deriving DecidableEq, Repr

def Vec3.add (u v : Vec3) : Vec3 := ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2⟩
def Vec3.neg (u : Vec3) : Vec3 := ⟨-u.x0, -u.x1, -u.x2⟩
def Vec3.scale (s : Int) (u : Vec3) : Vec3 := ⟨s * u.x0, s * u.x1, s * u.x2⟩
def Vec3.dot (u v : Vec3) : Int := u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2

def Sym3.add (A B : Sym3) : Sym3 :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m02 + B.m02, A.m11 + B.m11, A.m12 + B.m12, A.m22 + B.m22⟩

def Sym3.mulVec (A : Sym3) (v : Vec3) : Vec3 :=
  ⟨A.m00 * v.x0 + A.m01 * v.x1 + A.m02 * v.x2,
   A.m01 * v.x0 + A.m11 * v.x1 + A.m12 * v.x2,
   A.m02 * v.x0 + A.m12 * v.x1 + A.m22 * v.x2⟩

def outerSelf3 (u : Vec3) : Sym3 :=
  ⟨u.x0 * u.x0, u.x0 * u.x1, u.x0 * u.x2, u.x1 * u.x1, u.x1 * u.x2, u.x2 * u.x2⟩

def symOuterSum3Direct (u v : Vec3) : Sym3 :=
  ⟨u.x0 * v.x0 + v.x0 * u.x0,
   u.x0 * v.x1 + v.x0 * u.x1,
   u.x0 * v.x2 + v.x0 * u.x2,
   u.x1 * v.x1 + v.x1 * u.x1,
   u.x1 * v.x2 + v.x1 * u.x2,
   u.x2 * v.x2 + v.x2 * u.x2⟩

def symOuterSum3Rank6 (u v : Vec3) : Sym3 :=
  let m0 := u.x0 * v.x0
  let m1 := u.x1 * v.x1
  let m2 := u.x2 * v.x2
  let m3 := (u.x0 + u.x1) * (v.x0 + v.x1)
  let m4 := (u.x0 + u.x2) * (v.x0 + v.x2)
  let m5 := (u.x1 + u.x2) * (v.x1 + v.x2)
  ⟨m0 + m0, m3 - m0 - m1, m4 - m0 - m2, m1 + m1, m5 - m1 - m2, m2 + m2⟩

/-- Theorem 1: Exact division-free rank-6 polarization of `u v^T + v u^T` over `Int` (all rings). -/
theorem sym_outer_sum_3d_rank6_exact (u v : Vec3) :
    symOuterSum3Rank6 u v = symOuterSum3Direct u v := by
  cases u with | mk u0 u1 u2 =>
  cases v with | mk v0 v1 v2 =>
    simp only [symOuterSum3Rank6, symOuterSum3Direct, Sym3.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Int.mul_comm v0 u0]
    · have h : (u0 + u1) * (v0 + v1) = u0 * v0 + u0 * v1 + u1 * v0 + u1 * v1 := by
        simp only [Int.add_mul, Int.mul_add]; omega
      have hc : v0 * u1 = u1 * v0 := Int.mul_comm v0 u1
      omega
    · have h : (u0 + u2) * (v0 + v2) = u0 * v0 + u0 * v2 + u2 * v0 + u2 * v2 := by
        simp only [Int.add_mul, Int.mul_add]; omega
      have hc : v0 * u2 = u2 * v0 := Int.mul_comm v0 u2
      omega
    · rw [Int.mul_comm v1 u1]
    · have h : (u1 + u2) * (v1 + v2) = u1 * v1 + u1 * v2 + u2 * v1 + u2 * v2 := by
        simp only [Int.add_mul, Int.mul_add]; omega
      have hc : v1 * u2 = u2 * v1 := Int.mul_comm v1 u2
      omega
    · rw [Int.mul_comm v2 u2]

/-- Theorem 2: Exact factorization of `B_known` into two rank-6 symmetric outer sums (54 -> 12 muls). -/
theorem factored_B_known_exact (h1 h2 a b : Vec3) :
    Sym3.add (Sym3.add (symOuterSum3Direct h1 h2) (symOuterSum3Direct h2 a)) (symOuterSum3Direct a b) =
    Sym3.add (symOuterSum3Rank6 (Vec3.add h1 a) h2) (symOuterSum3Rank6 a b) := by
  rw [sym_outer_sum_3d_rank6_exact, sym_outer_sum_3d_rank6_exact]
  cases h1 with | mk p0 p1 p2 =>
  cases h2 with | mk q0 q1 q2 =>
  cases a with | mk a0 a1 a2 =>
  cases b with | mk b0 b1 b2 =>
    simp only [Sym3.add, symOuterSum3Direct, Vec3.add, Sym3.mk.injEq, Int.add_mul, Int.mul_add]
    have h00 : q0 * a0 = a0 * q0 := Int.mul_comm q0 a0
    have h01 : q0 * a1 = a1 * q0 := Int.mul_comm q0 a1
    have h02 : q0 * a2 = a2 * q0 := Int.mul_comm q0 a2
    have h10 : q1 * a0 = a0 * q1 := Int.mul_comm q1 a0
    have h11 : q1 * a1 = a1 * q1 := Int.mul_comm q1 a1
    have h12 : q1 * a2 = a2 * q1 := Int.mul_comm q1 a2
    have h20 : q2 * a0 = a0 * q2 := Int.mul_comm q2 a0
    have h21 : q2 * a1 = a1 * q2 := Int.mul_comm q2 a1
    have h22 : q2 * a2 = a2 * q2 := Int.mul_comm q2 a2
    omega


-- ============================================================================
-- PART 2: Universal Vanishing-Beta `gamma = c^T Q v` Identity (All Dimensions)
-- ============================================================================

/-- Theorem 3: For ANY symmetric bilinear form `bilin(u, w) = u^T Q w` on ANY module `V`,
    if `v = lam * x + c` and `bilin x x = 1`, then `2 * bilin c v = bilin v v + bilin c c - lam^2`.
    Justifies the exact rational vanishing-β branch `v = J Q c / γ` for ALL dimensions `u >= 2`. -/
theorem gamma_vanishing_beta_identity
    {V : Type}
    (addV : V → V → V) (scaleV : Int → V → V)
    (bilin : V → V → Int)
    (h_sym : ∀ u w, bilin u w = bilin w u)
    (h_add_l : ∀ u1 u2 w, bilin (addV u1 u2) w = bilin u1 w + bilin u2 w)
    (h_add_r : ∀ u w1 w2, bilin u (addV w1 w2) = bilin u w1 + bilin u w2)
    (h_scale_l : ∀ s u w, bilin (scaleV s u) w = s * bilin u w)
    (h_scale_r : ∀ s u w, bilin u (scaleV s w) = s * bilin u w)
    (lam : Int) (x c v : V)
    (hv : v = addV (scaleV lam x) c)
    (hx : bilin x x = 1) :
    2 * bilin c v = bilin v v + bilin c c - lam * lam := by
  rw [hv, h_add_r, h_scale_r, h_add_l, h_add_r, h_add_r, h_scale_l, h_scale_r, h_scale_l, h_scale_r, hx]
  have hcx : bilin x c = bilin c x := h_sym x c
  rw [hcx]
  have h1 : lam * (lam * 1) = lam * lam := by rw [Int.mul_one]
  rw [h1]
  omega


-- ============================================================================
-- PART 3: Real Positive-Definiteness & Singular-Tail Kernel Annihilation
-- ============================================================================

theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

theorem sq_eq_zero_int (a : Int) (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1

/-- Over ordered integral domains (`Int`, hence `Q`), a sum of squares vanishes iff each term is 0. -/
theorem sum_three_sq_eq_zero (a b c : Int) (h : a * a + b * b + c * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha := sq_nonneg_int a
  have hb := sq_nonneg_int b
  have hc := sq_nonneg_int c
  have ha0 : a * a = 0 := by omega
  have hb0 : b * b = 0 := by omega
  have hc0 : c * c = 0 := by omega
  exact ⟨sq_eq_zero_int a ha0, sq_eq_zero_int b hb0, sq_eq_zero_int c hc0⟩

theorem symOuterSum3_mulVec (u v n : Vec3) :
    Sym3.mulVec (symOuterSum3Direct u v) n =
    Vec3.add (Vec3.scale (Vec3.dot v n) u) (Vec3.scale (Vec3.dot u n) v) := by
  cases u with | mk u0 u1 u2 =>
  cases v with | mk v0 v1 v2 =>
  cases n with | mk n0 n1 n2 =>
    simp only [Sym3.mulVec, symOuterSum3Direct, Vec3.add, Vec3.scale, Vec3.dot, Vec3.mk.injEq,
      Int.add_mul]
    have h0 : ∀ p q r : Int, p * q * r = q * r * p := fun p q r => by
      rw [Int.mul_assoc, Int.mul_comm p (q * r)]
    have h1 : ∀ p q r : Int, p * q * r = p * r * q := fun p q r => by
      rw [Int.mul_assoc, Int.mul_comm q r, ← Int.mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [h0 u0 v0 n0, h0 v0 u0 n0, h0 u0 v1 n1, h0 v0 u1 n1, h0 u0 v2 n2, h0 v0 u2 n2]; omega
    · rw [h1 u0 v1 n0, h1 v0 u1 n0, h0 u1 v1 n1, h0 v1 u1 n1, h0 u1 v2 n2, h0 v1 u2 n2]; omega
    · rw [h1 u0 v2 n0, h1 v0 u2 n0, h1 u1 v2 n1, h1 v1 u2 n1, h0 u2 v2 n2, h0 v2 u2 n2]; omega

theorem outerSelf3_mulVec (u n : Vec3) :
    Sym3.mulVec (outerSelf3 u) n = Vec3.scale (Vec3.dot u n) u := by
  cases u with | mk u0 u1 u2 =>
  cases n with | mk n0 n1 n2 =>
    simp only [Sym3.mulVec, outerSelf3, Vec3.scale, Vec3.dot, Vec3.mk.injEq, Int.add_mul]
    have h0 : ∀ p q r : Int, p * q * r = q * r * p := fun p q r => by
      rw [Int.mul_assoc, Int.mul_comm p (q * r)]
    refine ⟨?_, ?_, ?_⟩
    · rw [h0 u0 u0 n0, h0 u0 u1 n1, h0 u0 u2 n2]
    · rw [Int.mul_comm u0 u1, h0 u1 u0 n0, h0 u1 u1 n1, h0 u1 u2 n2]
    · rw [Int.mul_comm u0 u2, Int.mul_comm u1 u2, h0 u2 u0 n0, h0 u2 u1 n1, h0 u2 u2 n2]

theorem sym3_add_mulVec (A B : Sym3) (n : Vec3) :
    Sym3.mulVec (Sym3.add A B) n = Vec3.add (Sym3.mulVec A n) (Sym3.mulVec B n) := by
  cases A; cases B; cases n
  simp only [Sym3.add, Sym3.mulVec, Vec3.add, Vec3.mk.injEq, Int.add_mul]
  omega

theorem dot_add_left (u v n : Vec3) : Vec3.dot (Vec3.add u v) n = Vec3.dot u n + Vec3.dot v n := by
  cases u; cases v; cases n
  simp only [Vec3.dot, Vec3.add, Int.add_mul]; omega

/-- Theorem 4: Kernel annihilation for singular tail `A = x x^T + y y^T + z z^T`!
    If `n^T A n = 0`, then `n^T x = n^T y = n^T z = 0`, forcing exact linear recovery:
      `B n = (b^T n) x` and `C n = (a^T n)(a + x) + (b^T n)(b + y)`. -/
theorem kernel_annihilation_Bn_Cn (a b x y z n : Vec3)
    (hAn : Vec3.dot n (Sym3.mulVec (Sym3.add (Sym3.add (outerSelf3 x) (outerSelf3 y)) (outerSelf3 z)) n) = 0) :
    let B := Sym3.add (Sym3.add (symOuterSum3Direct b x) (symOuterSum3Direct x y)) (symOuterSum3Direct y z)
    let C := Sym3.add (Sym3.add (Sym3.add (outerSelf3 (Vec3.add a x)) (outerSelf3 (Vec3.add b y)))
                                (outerSelf3 (Vec3.add x z))) (outerSelf3 y)
    (Vec3.dot x n = 0 ∧ Vec3.dot y n = 0 ∧ Vec3.dot z n = 0) ∧
    Sym3.mulVec B n = Vec3.scale (Vec3.dot b n) x ∧
    Sym3.mulVec C n = Vec3.add (Vec3.scale (Vec3.dot a n) (Vec3.add a x))
                               (Vec3.scale (Vec3.dot b n) (Vec3.add b y)) := by
  have hquad : ∀ u : Vec3, Vec3.dot n (Sym3.mulVec (outerSelf3 u) n) = Vec3.dot u n * Vec3.dot u n := by
    intro u; rw [outerSelf3_mulVec]
    cases u with | mk u0 u1 u2 =>
    cases n with | mk n0 n1 n2 =>
      simp only [Vec3.dot, Vec3.scale, Int.mul_add]
      have c0 : n0 * ((u0 * n0 + u1 * n1 + u2 * n2) * u0) = (u0 * n0 + u1 * n1 + u2 * n2) * (u0 * n0) := by
        rw [Int.mul_comm n0, Int.mul_assoc, Int.mul_comm u0 n0]
      have c1 : n1 * ((u0 * n0 + u1 * n1 + u2 * n2) * u1) = (u0 * n0 + u1 * n1 + u2 * n2) * (u1 * n1) := by
        rw [Int.mul_comm n1, Int.mul_assoc, Int.mul_comm u1 n1]
      have c2 : n2 * ((u0 * n0 + u1 * n1 + u2 * n2) * u2) = (u0 * n0 + u1 * n1 + u2 * n2) * (u2 * n2) := by
        rw [Int.mul_comm n2, Int.mul_assoc, Int.mul_comm u2 n2]
      rw [c0, c1, c2]
  rw [sym3_add_mulVec, sym3_add_mulVec] at hAn
  have hdot_add_r : ∀ u v w : Vec3, Vec3.dot u (Vec3.add v w) = Vec3.dot u v + Vec3.dot u w := by
    intro u v w; cases u; cases v; cases w; simp only [Vec3.dot, Vec3.add, Int.mul_add]; omega
  rw [hdot_add_r, hdot_add_r, hquad x, hquad y, hquad z] at hAn
  have ⟨hx0, hy0, hz0⟩ := sum_three_sq_eq_zero (Vec3.dot x n) (Vec3.dot y n) (Vec3.dot z n) hAn
  have hzero_scale : ∀ u : Vec3, Vec3.scale 0 u = ⟨0, 0, 0⟩ := by
    intro u; cases u; simp [Vec3.scale]
  have hadd_zero_r : ∀ u : Vec3, Vec3.add u ⟨0, 0, 0⟩ = u := by
    intro u; cases u; simp [Vec3.add]
  have hadd_zero_l : ∀ u : Vec3, Vec3.add ⟨0, 0, 0⟩ u = u := by
    intro u; cases u; simp [Vec3.add]
  refine ⟨⟨hx0, hy0, hz0⟩, ?_, ?_⟩
  · simp only [sym3_add_mulVec, symOuterSum3_mulVec, hx0, hy0, hz0, hzero_scale, hadd_zero_r, hadd_zero_l]
  · simp only [sym3_add_mulVec, outerSelf3_mulVec, dot_add_left, hx0, hy0, hz0, Int.add_zero,
      hzero_scale, hadd_zero_r]


-- ============================================================================
-- PART 4: Universal Householder Rank-2 Commutator Identity (All n, All Sym T)
-- ============================================================================

/-- Finite integer sum over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_sub (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, Int.mul_add]

theorem sumFin_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, Int.add_mul]

theorem sumFin_zero (m : Nat) : sumFin m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ r ih => simp [sumFin, ih]

theorem sumFin_delta (n : Nat) (k : Fin n) (f : Fin n → Int) :
    sumFin n (fun i => (if k = i then 1 else 0) * f i) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFin]
    by_cases hk : k = Fin.last m
    · subst hk
      have hzero : sumFin m (fun i => (if Fin.last m = i.castSucc then (1 : Int) else 0) * f i.castSucc) = 0 := by
        have hne : ∀ i : Fin m, Fin.last m ≠ i.castSucc := by
          intro i heq
          have hval : m = i.val := congrArg Fin.val heq
          exact Nat.ne_of_gt i.isLt hval
        have : (fun i : Fin m => (if Fin.last m = i.castSucc then (1 : Int) else 0) * f i.castSucc) = (fun _ => 0) := by
          funext i; simp [hne i]
        rw [this]
        exact sumFin_zero m
      rw [hzero]
      simp
    · obtain ⟨k', rfl⟩ : ∃ k' : Fin m, k = k'.castSucc := by
        refine ⟨⟨k.val, ?_⟩, ?_⟩
        · have hlt : k.val < m + 1 := k.isLt
          have hne : k.val ≠ m := fun h => hk (Fin.ext h)
          omega
        · exact Fin.ext rfl
      have hneq_last : ¬ (k'.castSucc = Fin.last m) := hk
      have hcast_inj : ∀ i : Fin m, (k'.castSucc = i.castSucc) ↔ (k' = i) := by
        intro i; constructor <;> intro h
        · exact Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) h)
        · subst h; rfl
      simp only [hneq_last, ite_false, Int.zero_mul, Int.add_zero]
      have hfun : (fun i : Fin m => (if k'.castSucc = i.castSucc then (1 : Int) else 0) * f i.castSucc) =
                  (fun i : Fin m => (if k' = i then (1 : Int) else 0) * f i.castSucc) := by
        funext i; by_cases h : k' = i <;> simp [hcast_inj, h]
      rw [hfun]
      exact ih k' (fun i => f i.castSucc)

/-- Theorem 5 (Universal Householder Rank-2 Commutator Identity for ALL `n`, ALL symmetric `T`, ALL `w ∈ Z^n`):
    For `s = w^T w`, `q = w^T T w`, `Q̃_{ij} = s δ_{ij} - 2 w_i w_j`, and `r_k = q w_k - s (T w)_k`:
      `(Q̃ T Q̃^T)_{ij} - s^2 T_{ij} = 2 (w_i r_j + r_i w_j)`.
    Directly certifies both K=5 Householder counterexample families (including strictly positive `H > 0`)! -/
theorem householder_rank2_commutator_identity (n : Nat) (T : Fin n → Fin n → Int)
    (hTsym : ∀ a b, T a b = T b a) (w : Fin n → Int) (i j : Fin n) :
    let s := sumFin n (fun a => w a * w a)
    let Tw := fun a => sumFin n (fun b => T a b * w b)
    let q := sumFin n (fun a => w a * Tw a)
    let r := fun a => q * w a - s * Tw a
    let Qtilde := fun a b => s * (if a = b then 1 else 0) - 2 * w a * w b
    sumFin n (fun a => Qtilde i a * sumFin n (fun b => T a b * Qtilde j b)) - s * s * T i j =
    2 * (w i * r j + r i * w j) := by
  intro s Tw q r Qtilde
  -- First simplify the inner sum: sum_b T a b * (s δ_{jb} - 2 w_j w_b) = s * T a j - 2 * w_j * (Tw a)
  have hinner : ∀ a : Fin n,
      sumFin n (fun b => T a b * Qtilde j b) = s * T a j - 2 * w j * Tw a := by
    intro a
    have hsplit : (fun b => T a b * Qtilde j b) =
                  (fun b => s * ((if j = b then 1 else 0) * T a b) - (2 * w j) * (T a b * w b)) := by
      funext b
      simp only [Qtilde]
      rw [Int.mul_sub]
      congr 1
      · rw [← Int.mul_assoc, Int.mul_comm (T a b) s, Int.mul_assoc, Int.mul_comm (T a b)]
      · rw [Int.mul_comm (T a b) (2 * w j * w b), Int.mul_assoc (2 * w j) (w b) (T a b), Int.mul_comm (w b) (T a b)]
    rw [hsplit, sumFin_sub, sumFin_mul_left, sumFin_delta, sumFin_mul_left]
  have houter_fn :
      (fun a => Qtilde i a * sumFin n (fun b => T a b * Qtilde j b)) =
      (fun a =>
        (s * s) * ((if i = a then 1 else 0) * T a j)
        - (2 * s * w j) * ((if i = a then 1 else 0) * Tw a)
        - ((2 * s * w i) * (T j a * w a)
           - (4 * w i * w j) * (w a * Tw a))) := by
    funext a
    rw [hinner a]
    simp only [Qtilde]
    have hTja : T a j = T j a := hTsym a j
    have h1 : (s * (if i = a then (1 : Int) else 0) - 2 * w i * w a) * (s * T a j - 2 * w j * Tw a) =
              s * (if i = a then 1 else 0) * (s * T a j)
              - s * (if i = a then 1 else 0) * (2 * w j * Tw a)
              - (2 * w i * w a * (s * T a j) - 2 * w i * w a * (2 * w j * Tw a)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [h1]
    have p1 : s * (if i = a then (1 : Int) else 0) * (s * T a j) =
              (s * s) * ((if i = a then 1 else 0) * T a j) := by
      by_cases h : i = a <;> simp [h, Int.mul_assoc]
    have p2 : s * (if i = a then (1 : Int) else 0) * (2 * w j * Tw a) =
              (2 * s * w j) * ((if i = a then 1 else 0) * Tw a) := by
      by_cases h : i = a
      · simp only [h, ite_true, Int.mul_one, Int.one_mul]
        rw [← Int.mul_assoc, ← Int.mul_assoc s 2 (w j), Int.mul_comm s 2]
      · simp [h]
    have p3 : 2 * w i * w a * (s * T a j) = (2 * s * w i) * (T j a * w a) := by
      rw [hTja]
      calc 2 * w i * w a * (s * T j a)
          = (2 * w i) * (w a * (s * T j a)) := by rw [Int.mul_assoc]
        _ = (2 * w i) * (s * (T j a * w a)) := by
            congr 1; rw [Int.mul_comm (w a), Int.mul_assoc, Int.mul_comm (T j a) (w a)]
        _ = (2 * w i * s) * (T j a * w a) := by rw [← Int.mul_assoc]
        _ = (2 * s * w i) * (T j a * w a) := by
            congr 1; rw [Int.mul_assoc 2 (w i) s, Int.mul_comm (w i) s, ← Int.mul_assoc]
    have p4 : 2 * w i * w a * (2 * w j * Tw a) = (4 * w i * w j) * (w a * Tw a) := by
      calc 2 * w i * w a * (2 * w j * Tw a)
          = (2 * w i) * (w a * ((2 * w j) * Tw a)) := by rw [Int.mul_assoc]
        _ = (2 * w i) * ((2 * w j) * (w a * Tw a)) := by
            congr 1; rw [← Int.mul_assoc, Int.mul_comm (w a) (2 * w j), Int.mul_assoc]
        _ = ((2 * w i) * (2 * w j)) * (w a * Tw a) := by rw [← Int.mul_assoc]
        _ = (4 * w i * w j) * (w a * Tw a) := by
            congr 1
            calc (2 * w i) * (2 * w j)
                = 2 * (w i * (2 * w j)) := by rw [Int.mul_assoc]
              _ = 2 * ((2 * w i) * w j) := by
                  congr 1; rw [← Int.mul_assoc, Int.mul_comm (w i) 2]
              _ = (2 * 2 * w i) * w j := by rw [← Int.mul_assoc, ← Int.mul_assoc]
              _ = 4 * w i * w j := rfl
    rw [p1, p2, p3, p4]
  rw [houter_fn, sumFin_sub, sumFin_sub, sumFin_sub,
      sumFin_mul_left, sumFin_delta,
      sumFin_mul_left, sumFin_delta,
      sumFin_mul_left, sumFin_mul_left]
  -- Now LHS = s*s*T i j - 2*s*w j*Tw i - (2*s*w i*Tw j - 4*w i*w j*q) - s*s*T i j
  --     RHS = 2 * (w i * (q*w j - s*Tw j) + (q*w i - s*Tw i) * w j)
  change s * s * T i j - 2 * s * w j * Tw i - (2 * s * w i * Tw j - 4 * w i * w j * q) - s * s * T i j =
         2 * (w i * (q * w j - s * Tw j) + (q * w i - s * Tw i) * w j)
  have e1 : w i * (q * w j - s * Tw j) = w i * w j * q - s * w i * Tw j := by
    rw [Int.mul_sub]
    congr 1
    · rw [← Int.mul_assoc, Int.mul_comm (w i) q, Int.mul_assoc, Int.mul_comm q (w i * w j)]
    · rw [← Int.mul_assoc, Int.mul_comm (w i) s]
  have e2 : (q * w i - s * Tw i) * w j = w i * w j * q - s * w j * Tw i := by
    rw [Int.sub_mul]
    congr 1
    · rw [Int.mul_assoc, Int.mul_comm q (w i * w j)]
    · rw [Int.mul_assoc, Int.mul_comm (Tw i) (w j), ← Int.mul_assoc]
  rw [e1, e2]
  have a1 : 2 * s * w j * Tw i = 2 * (s * w j * Tw i) := by rw [Int.mul_assoc 2, Int.mul_assoc 2]
  have a2 : 2 * s * w i * Tw j = 2 * (s * w i * Tw j) := by rw [Int.mul_assoc 2, Int.mul_assoc 2]
  have a3 : 4 * w i * w j * q = 4 * (w i * w j * q) := by rw [Int.mul_assoc 4, Int.mul_assoc 4]
  rw [a1, a2, a3]
  omega


-- ============================================================================
-- PART 5: Broken Chain (W_5 - W_6 Absent) — T_2^2 = I_2 & Klein V_4 Invariance
-- ============================================================================

structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq, Repr

def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10, A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10, A.a10 * B.a01 + A.a11 * B.a11⟩

def I2 : Mat2 := ⟨1, 0, 0, 1⟩
def T2 : Mat2 := ⟨0, 1, 1, 0⟩

def Mat2.pow (A : Mat2) : Nat → Mat2
  | 0 => I2
  | k + 1 => Mat2.mul (Mat2.pow A k) A

/-- Theorem 6a: `T_2^2 = I_2` and every power `T_2^k` collapses to `I_2` (even) or `T_2` (odd). -/
theorem broken_chain_T2_involution : Mat2.mul T2 T2 = I2 := rfl

theorem broken_chain_T2_pow (m : Nat) :
    Mat2.pow T2 (2 * m) = I2 ∧ Mat2.pow T2 (2 * m + 1) = T2 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have h2 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by omega
    have heven : Mat2.pow T2 (2 * (k + 1)) = I2 := by
      rw [h1, Mat2.pow, ih.2]; rfl
    have hodd : Mat2.pow T2 (2 * (k + 1) + 1) = T2 := by
      rw [h2, Mat2.pow, heven]; rfl
    exact ⟨heven, hodd⟩

/-- Theorem 6b: All 4 Klein four-group `V_4 = {±I_2, ±P_67}` transformations leave
    BOTH `A_iso = h6 h6^T + h7 h7^T` AND `B_iso = h6 h7^T + h7 h6^T` strictly identical
    for ALL `h6, h7 ∈ Z^3`! -/
theorem broken_chain_klein_V4_invariance (h6 h7 : Vec3) :
    let Aiso (u v : Vec3) := Sym3.add (outerSelf3 u) (outerSelf3 v)
    let Biso (u v : Vec3) := symOuterSum3Direct u v
    (Aiso h7 h6 = Aiso h6 h7 ∧ Biso h7 h6 = Biso h6 h7) ∧
    (Aiso (Vec3.neg h6) (Vec3.neg h7) = Aiso h6 h7 ∧ Biso (Vec3.neg h6) (Vec3.neg h7) = Biso h6 h7) ∧
    (Aiso (Vec3.neg h7) (Vec3.neg h6) = Aiso h6 h7 ∧ Biso (Vec3.neg h7) (Vec3.neg h6) = Biso h6 h7) := by
  cases h6 with | mk a0 a1 a2 =>
  cases h7 with | mk b0 b1 b2 =>
    simp only [Sym3.add, outerSelf3, symOuterSum3Direct, Vec3.neg, Sym3.mk.injEq, Int.neg_mul_neg]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · omega
    · have h01 : b0 * a1 = a1 * b0 := Int.mul_comm b0 a1
      have h02 : b0 * a2 = a2 * b0 := Int.mul_comm b0 a2
      have h12 : b1 * a2 = a2 * b1 := Int.mul_comm b1 a2
      have h10 : a0 * b1 = b1 * a0 := Int.mul_comm a0 b1
      have h20 : a0 * b2 = b2 * a0 := Int.mul_comm a0 b2
      have h21 : a1 * b2 = b2 * a1 := Int.mul_comm a1 b2
      omega
    · trivial
    · trivial
    · omega
    · have h01 : b0 * a1 = a1 * b0 := Int.mul_comm b0 a1
      have h02 : b0 * a2 = a2 * b0 := Int.mul_comm b0 a2
      have h12 : b1 * a2 = a2 * b1 := Int.mul_comm b1 a2
      have h10 : a0 * b1 = b1 * a0 := Int.mul_comm a0 b1
      have h20 : a0 * b2 = b2 * a0 := Int.mul_comm a0 b2
      have h21 : a1 * b2 = b2 * a1 := Int.mul_comm a1 b2
      omega


-- ============================================================================
-- PART 6: Exact 14D Symmetric Operator M(H), Readings R_k, & Verified Witnesses
-- ============================================================================

/-- 14D state vector in exact frozen basis order: S1..S4 | U1..U3 | W1..W7. -/
structure Vec14 where
  s1 : Int
  s2 : Int
  s3 : Int
  s4 : Int
  u1 : Int
  u2 : Int
  u3 : Int
  w1 : Int
  w2 : Int
  w3 : Int
  w4 : Int
  w5 : Int
  w6 : Int
  w7 : Int
  deriving DecidableEq, Repr

/-- 3x7 hidden-link matrix `H` stored by its 7 columns `h1 .. h7 ∈ Z^3`. -/
structure H3x7 where
  c1 : Vec3
  c2 : Vec3
  c3 : Vec3
  c4 : Vec3
  c5 : Vec3
  c6 : Vec3
  c7 : Vec3
  deriving DecidableEq, Repr

/-- 4x4 shared-axis reading block `R_k = P M^k P^T` stored as 4 columns of length 4. -/
structure Block4x4 where
  col1 : Int × Int × Int × Int
  col2 : Int × Int × Int × Int
  col3 : Int × Int × Int × Int
  col4 : Int × Int × Int × Int
  deriving DecidableEq, Repr

/-- Exact 14x14 symmetric operator action `v ↦ M(H) * v` (with optional `broken56` edge removal). -/
def applyM (H : H3x7) (broken56 : Bool) (v : Vec14) : Vec14 :=
  let hw1 := H.c1.x0 * v.w1 + H.c2.x0 * v.w2 + H.c3.x0 * v.w3 + H.c4.x0 * v.w4 +
             H.c5.x0 * v.w5 + H.c6.x0 * v.w6 + H.c7.x0 * v.w7
  let hw2 := H.c1.x1 * v.w1 + H.c2.x1 * v.w2 + H.c3.x1 * v.w3 + H.c4.x1 * v.w4 +
             H.c5.x1 * v.w5 + H.c6.x1 * v.w6 + H.c7.x1 * v.w7
  let hw3 := H.c1.x2 * v.w1 + H.c2.x2 * v.w2 + H.c3.x2 * v.w3 + H.c4.x2 * v.w4 +
             H.c5.x2 * v.w5 + H.c6.x2 * v.w6 + H.c7.x2 * v.w7
  let htu (c : Vec3) := c.x0 * v.u1 + c.x1 * v.u2 + c.x2 * v.u3
  let e56 : Int := if broken56 then 0 else 1
  { s1 := v.u1
    s2 := v.u2
    s3 := v.u3
    s4 := v.w1
    u1 := v.s1 + hw1
    u2 := v.s2 + hw2
    u3 := v.s3 + hw3
    w1 := v.s4 + htu H.c1 + v.w2
    w2 := htu H.c2 + v.w1 + v.w3
    w3 := htu H.c3 + v.w2 + v.w4
    w4 := htu H.c4 + v.w3 + v.w5
    w5 := htu H.c5 + v.w4 + e56 * v.w6
    w6 := htu H.c6 + e56 * v.w5 + v.w7
    w7 := htu H.c7 + v.w6 }

def Vec14.dot (a b : Vec14) : Int :=
  a.s1 * b.s1 + a.s2 * b.s2 + a.s3 * b.s3 + a.s4 * b.s4 +
  a.u1 * b.u1 + a.u2 * b.u2 + a.u3 * b.u3 +
  a.w1 * b.w1 + a.w2 * b.w2 + a.w3 * b.w3 + a.w4 * b.w4 + a.w5 * b.w5 + a.w6 * b.w6 + a.w7 * b.w7

/-- Proof that `applyM H broken56` is strictly symmetric (`<a, M b> = <M a, b>`) for ALL `H, a, b`! -/
theorem applyM_symmetric (H : H3x7) (broken56 : Bool) (a b : Vec14) :
    Vec14.dot a (applyM H broken56 b) = Vec14.dot (applyM H broken56 a) b := by
  cases H; cases a; cases b
  have swap3 : ∀ p c q : Int, p * (c * q) = c * p * q := fun p c q => by
    rw [← Int.mul_assoc, Int.mul_comm p c]
  dsimp only [Vec14.dot, applyM]
  simp only [Int.mul_add, Int.add_mul, swap3]
  omega

def iterM (H : H3x7) (broken56 : Bool) : Nat → Vec14 → Vec14
  | 0, v => v
  | k + 1, v => applyM H broken56 (iterM H broken56 k v)

/-- Linear-time step-by-step trace verifier (avoids lazy WHNF tree blowup; pure kernel `rfl`, zero `native_decide`). -/
def traceValid (H : H3x7) (b : Bool) : Vec14 → List Vec14 → Bool
  | _, [] => true
  | cur, nxt :: rest => (applyM H b cur == nxt) && traceValid H b nxt rest

theorem iterM_of_traceValid (H : H3x7) (b : Bool) :
    ∀ (tr : List Vec14) (k : Nat) (v0 cur : Vec14),
      iterM H b k v0 = cur →
      traceValid H b cur tr = true →
      ∀ (j : Nat) (hj : j < tr.length),
        iterM H b (k + j + 1) v0 = tr[j]
  | [], _, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | nxt :: rest, k, v0, cur, hcur, hval, 0, _ => by
    simp only [traceValid, Bool.and_eq_true, beq_iff_eq] at hval
    simp only [iterM, hcur, hval.1, List.getElem_cons_zero]
  | nxt :: rest, k, v0, cur, hcur, hval, j + 1, hj => by
    simp only [traceValid, Bool.and_eq_true, beq_iff_eq] at hval
    have hstep : iterM H b (k + 1) v0 = nxt := by simp only [iterM, hcur, hval.1]
    have hidx : k + (j + 1) + 1 = (k + 1) + j + 1 := by omega
    rw [hidx]
    exact iterM_of_traceValid H b rest (k + 1) v0 nxt hstep hval.2 j (Nat.lt_of_succ_lt_succ hj)

def projS (v : Vec14) : Int × Int × Int × Int := (v.s1, v.s2, v.s3, v.s4)

def eS1 : Vec14 := ⟨1,0,0,0, 0,0,0, 0,0,0,0,0,0,0⟩
def eS2 : Vec14 := ⟨0,1,0,0, 0,0,0, 0,0,0,0,0,0,0⟩
def eS3 : Vec14 := ⟨0,0,1,0, 0,0,0, 0,0,0,0,0,0,0⟩
def eS4 : Vec14 := ⟨0,0,0,1, 0,0,0, 0,0,0,0,0,0,0⟩

def observeRk (H : H3x7) (broken56 : Bool) (k : Nat) : Block4x4 :=
  { col1 := projS (iterM H broken56 k eS1)
    col2 := projS (iterM H broken56 k eS2)
    col3 := projS (iterM H broken56 k eS3)
    col4 := projS (iterM H broken56 k eS4) }

-- Witness 1: Sharpness Lower Bound H_+ = +E_{1,7} vs H_- = -E_{1,7}
def zVec3 : Vec3 := ⟨0, 0, 0⟩
def H_lb_plus  : H3x7 := ⟨zVec3, zVec3, zVec3, zVec3, zVec3, zVec3, ⟨1, 0, 0⟩⟩
def H_lb_minus : H3x7 := ⟨zVec3, zVec3, zVec3, zVec3, zVec3, zVec3, ⟨-1, 0, 0⟩⟩

private def tr_lbp_c1 : List Vec14 := [
  ⟨0,0,0,0,1,0,0,0,0,0,0,0,0,0⟩,
  ⟨1,0,0,0,0,0,0,0,0,0,0,0,0,1⟩,
  ⟨0,0,0,0,2,0,0,0,0,0,0,0,1,0⟩,
  ⟨2,0,0,0,0,0,0,0,0,0,0,1,0,3⟩,
  ⟨0,0,0,0,5,0,0,0,0,0,1,0,4,0⟩,
  ⟨5,0,0,0,0,0,0,0,0,1,0,5,0,9⟩,
  ⟨0,0,0,0,14,0,0,0,1,0,6,0,14,0⟩,
  ⟨14,0,0,0,0,0,0,1,0,7,0,20,0,28⟩,
  ⟨0,0,0,1,42,0,0,0,8,0,27,0,48,0⟩
]
private def tr_lbp_c2 : List Vec14 := [
  ⟨0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩,
  ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩,
  ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩,
  ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩,
  ⟨0,1,0,0,0,0,0,0,0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩
]
private def tr_lbp_c3 : List Vec14 := [
  ⟨0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩,
  ⟨0,0,1,0,0,0,0,0,0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩,
  ⟨0,0,1,0,0,0,0,0,0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩,
  ⟨0,0,1,0,0,0,0,0,0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩,
  ⟨0,0,1,0,0,0,0,0,0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩
]
private def tr_lbp_c4 : List Vec14 := [
  ⟨0,0,0,0,0,0,0,1,0,0,0,0,0,0⟩,
  ⟨0,0,0,1,0,0,0,0,1,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0,0,2,0,1,0,0,0,0⟩,
  ⟨0,0,0,2,0,0,0,0,3,0,1,0,0,0⟩,
  ⟨0,0,0,0,0,0,0,5,0,4,0,1,0,0⟩,
  ⟨0,0,0,5,0,0,0,0,9,0,5,0,1,0⟩,
  ⟨0,0,0,0,0,0,0,14,0,14,0,6,0,1⟩,
  ⟨0,0,0,14,1,0,0,0,28,0,20,0,7,0⟩,
  ⟨1,0,0,0,0,0,0,42,0,48,0,27,0,8⟩
]
private def tr_lbm_c1 : List Vec14 := [
  ⟨0,0,0,0,1,0,0,0,0,0,0,0,0,0⟩,
  ⟨1,0,0,0,0,0,0,0,0,0,0,0,0,-1⟩,
  ⟨0,0,0,0,2,0,0,0,0,0,0,0,-1,0⟩,
  ⟨2,0,0,0,0,0,0,0,0,0,0,-1,0,-3⟩,
  ⟨0,0,0,0,5,0,0,0,0,0,-1,0,-4,0⟩,
  ⟨5,0,0,0,0,0,0,0,0,-1,0,-5,0,-9⟩,
  ⟨0,0,0,0,14,0,0,0,-1,0,-6,0,-14,0⟩,
  ⟨14,0,0,0,0,0,0,-1,0,-7,0,-20,0,-28⟩,
  ⟨0,0,0,-1,42,0,0,0,-8,0,-27,0,-48,0⟩
]
private def tr_lbm_c4 : List Vec14 := [
  ⟨0,0,0,0,0,0,0,1,0,0,0,0,0,0⟩,
  ⟨0,0,0,1,0,0,0,0,1,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0,0,2,0,1,0,0,0,0⟩,
  ⟨0,0,0,2,0,0,0,0,3,0,1,0,0,0⟩,
  ⟨0,0,0,0,0,0,0,5,0,4,0,1,0,0⟩,
  ⟨0,0,0,5,0,0,0,0,9,0,5,0,1,0⟩,
  ⟨0,0,0,0,0,0,0,14,0,14,0,6,0,1⟩,
  ⟨0,0,0,14,-1,0,0,0,28,0,20,0,7,0⟩,
  ⟨-1,0,0,0,0,0,0,42,0,48,0,27,0,8⟩
]

/-- Theorem 7 (Sharp Worst-Case Lower Bound `K >= 9`):
    `H_+ = +E_{1,7}` and `H_- = -E_{1,7}` produce IDENTICAL `4 × 4` readings `R_0 .. R_8`,
    while `R_9[0,3]` diverges (`+1` vs `-1`). Proved purely by kernel reduction (zero `native_decide`). -/
theorem sharpness_distance_9_witness :
    H_lb_plus ≠ H_lb_minus ∧
    (∀ k : Fin 9, observeRk H_lb_plus false k.val = observeRk H_lb_minus false k.val) ∧
    (observeRk H_lb_plus false 9).col4.1 = 1 ∧
    (observeRk H_lb_minus false 9).col4.1 = -1 := by
  have hp1 := iterM_of_traceValid H_lb_plus  false tr_lbp_c1 0 eS1 eS1 rfl rfl
  have hp2 := iterM_of_traceValid H_lb_plus  false tr_lbp_c2 0 eS2 eS2 rfl rfl
  have hp3 := iterM_of_traceValid H_lb_plus  false tr_lbp_c3 0 eS3 eS3 rfl rfl
  have hp4 := iterM_of_traceValid H_lb_plus  false tr_lbp_c4 0 eS4 eS4 rfl rfl
  have hm1 := iterM_of_traceValid H_lb_minus false tr_lbm_c1 0 eS1 eS1 rfl rfl
  have hm2 := iterM_of_traceValid H_lb_minus false tr_lbp_c2 0 eS2 eS2 rfl rfl
  have hm3 := iterM_of_traceValid H_lb_minus false tr_lbp_c3 0 eS3 eS3 rfl rfl
  have hm4 := iterM_of_traceValid H_lb_minus false tr_lbm_c4 0 eS4 eS4 rfl rfl
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => simp only [observeRk, hp1 0 (by decide), hp2 0 (by decide), hp3 0 (by decide), hp4 0 (by decide),
                      hm1 0 (by decide), hm2 0 (by decide), hm3 0 (by decide), hm4 0 (by decide)]; rfl
    | 2 => simp only [observeRk, hp1 1 (by decide), hp2 1 (by decide), hp3 1 (by decide), hp4 1 (by decide),
                      hm1 1 (by decide), hm2 1 (by decide), hm3 1 (by decide), hm4 1 (by decide)]; rfl
    | 3 => simp only [observeRk, hp1 2 (by decide), hp2 2 (by decide), hp3 2 (by decide), hp4 2 (by decide),
                      hm1 2 (by decide), hm2 2 (by decide), hm3 2 (by decide), hm4 2 (by decide)]; rfl
    | 4 => simp only [observeRk, hp1 3 (by decide), hp2 3 (by decide), hp3 3 (by decide), hp4 3 (by decide),
                      hm1 3 (by decide), hm2 3 (by decide), hm3 3 (by decide), hm4 3 (by decide)]; rfl
    | 5 => simp only [observeRk, hp1 4 (by decide), hp2 4 (by decide), hp3 4 (by decide), hp4 4 (by decide),
                      hm1 4 (by decide), hm2 4 (by decide), hm3 4 (by decide), hm4 4 (by decide)]; rfl
    | 6 => simp only [observeRk, hp1 5 (by decide), hp2 5 (by decide), hp3 5 (by decide), hp4 5 (by decide),
                      hm1 5 (by decide), hm2 5 (by decide), hm3 5 (by decide), hm4 5 (by decide)]; rfl
    | 7 => simp only [observeRk, hp1 6 (by decide), hp2 6 (by decide), hp3 6 (by decide), hp4 6 (by decide),
                      hm1 6 (by decide), hm2 6 (by decide), hm3 6 (by decide), hm4 6 (by decide)]; rfl
    | 8 => simp only [observeRk, hp1 7 (by decide), hp2 7 (by decide), hp3 7 (by decide), hp4 7 (by decide),
                      hm1 7 (by decide), hm2 7 (by decide), hm3 7 (by decide), hm4 7 (by decide)]; rfl
    | k + 9 => omega
  · have h9 : iterM H_lb_plus false 9 eS4 = tr_lbp_c4[8] := hp4 8 (by decide)
    simp only [observeRk, h9]; rfl
  · have h9 : iterM H_lb_minus false 9 eS4 = tr_lbm_c4[8] := hm4 8 (by decide)
    simp only [observeRk, h9]; rfl

-- Witness 2: Strictly Positive H > 0 K=5 Householder Collision Pair
def H_pos1 : H3x7 :=
  ⟨⟨1, 2, 3⟩, ⟨2, 1, 2⟩, ⟨3, 2, 1⟩, ⟨12, 10, 10⟩, ⟨8, 5, 4⟩, ⟨5, 4, 6⟩, ⟨5, 6, 5⟩⟩

def H_pos2 : H3x7 :=
  ⟨⟨1, 2, 3⟩, ⟨2, 1, 2⟩, ⟨3, 2, 1⟩, ⟨12, 10, 10⟩, ⟨7, 4, 5⟩, ⟨7, 6, 4⟩, ⟨4, 5, 6⟩⟩

def allEntriesPositive (H : H3x7) : Prop :=
  let posV (v : Vec3) := 0 < v.x0 ∧ 0 < v.x1 ∧ 0 < v.x2
  posV H.c1 ∧ posV H.c2 ∧ posV H.c3 ∧ posV H.c4 ∧ posV H.c5 ∧ posV H.c6 ∧ posV H.c7

private def tr_pos1_c1 : List Vec14 := [
  ⟨0,0,0,0,1,0,0,0,0,0,0,0,0,0⟩,
  ⟨1,0,0,0,0,0,0,1,2,3,12,8,5,5⟩,
  ⟨0,0,0,1,273,220,217,2,4,14,11,17,13,5⟩,
  ⟨273,220,217,2,410,313,309,1369,1216,1491,7677,4176,3569,3783⟩,
  ⟨410,313,309,1369,170839,141780,142050,3181,4611,11058,16807,17327,13115,9042⟩,
  ⟨170839,141780,142050,3181,497072,394819,391410,886529,781797,959545,4916753,2673734,2299984,2428240⟩
]
private def tr_pos1_c2 : List Vec14 := [
  ⟨0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩,
  ⟨0,1,0,0,0,0,0,2,1,2,10,5,4,6⟩,
  ⟨0,0,0,2,220,187,184,1,4,11,7,14,11,4⟩,
  ⟨220,187,184,1,313,236,234,1152,1007,1229,6375,3449,2970,3153⟩,
  ⟨313,236,234,1152,141780,117749,118014,2495,3711,9027,13134,13965,10515,7121⟩,
  ⟨141780,117749,118014,2495,394819,312942,310063,736183,648859,795697,4081982,2218690,1909066,2015979⟩
]
private def tr_pos1_c3 : List Vec14 := [
  ⟨0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩,
  ⟨0,0,1,0,0,0,0,3,2,1,10,4,6,5⟩,
  ⟨0,0,0,3,217,184,192,2,4,12,5,16,9,6⟩,
  ⟨217,184,192,2,309,234,224,1168,1016,1220,6392,3438,2995,3158⟩,
  ⟨309,234,224,1168,142050,118014,118380,2467,3688,9027,12946,13925,10421,7064⟩,
  ⟨142050,118014,118380,2467,391410,310063,307034,738074,650368,797192,4091492,2223357,1913575,2020655⟩
]
private def tr_pos1_c4 : List Vec14 := [
  ⟨0,0,0,0,0,0,0,1,0,0,0,0,0,0⟩,
  ⟨0,0,0,1,1,2,3,0,1,0,0,0,0,0⟩,
  ⟨1,2,3,0,2,1,2,16,10,11,62,30,31,32⟩,
  ⟨2,1,2,16,1369,1152,1168,20,36,82,95,122,88,57⟩,
  ⟨1369,1152,1168,20,3181,2495,2467,7229,6328,7710,39832,21567,18640,19685⟩,
  ⟨3181,2495,2467,7229,886529,736183,738074,21920,28730,63160,117069,106263,81939,61850⟩
]
private def tr_pos2_c1 : List Vec14 := [
  ⟨0,0,0,0,1,0,0,0,0,0,0,0,0,0⟩,
  ⟨1,0,0,0,0,0,0,1,2,3,12,7,7,4⟩,
  ⟨0,0,0,1,273,220,217,2,4,14,10,19,11,7⟩,
  ⟨273,220,217,2,410,313,309,1369,1216,1490,7679,3897,4125,3505⟩,
  ⟨410,313,309,1369,170866,141807,142051,3181,4610,11060,16527,17471,13386,9184⟩,
  ⟨170866,141807,142051,3181,497050,394795,391405,886612,781882,959400,4917503,2503458,2641763,2258191⟩
]
private def tr_pos2_c2 : List Vec14 := [
  ⟨0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩,
  ⟨0,1,0,0,0,0,0,2,1,2,10,4,6,5⟩,
  ⟨0,0,0,2,220,187,184,1,4,11,6,16,9,6⟩,
  ⟨220,187,184,1,313,236,234,1152,1007,1228,6377,3223,3420,2928⟩,
  ⟨313,236,234,1152,141807,117776,118015,2495,3710,9029,12907,14102,10694,7256⟩,
  ⟨141807,117776,118015,2495,394795,312916,310060,736266,648944,795605,4082725,2077429,2192723,1874892⟩
]
private def tr_pos2_c3 : List Vec14 := [
  ⟨0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩,
  ⟨0,0,1,0,0,0,0,3,2,1,10,5,4,6⟩,
  ⟨0,0,0,3,217,184,192,2,4,12,6,14,11,4⟩,
  ⟨217,184,192,2,309,234,224,1168,1016,1221,6390,3232,3409,2951⟩,
  ⟨309,234,224,1168,142051,118015,118351,2467,3689,9025,12741,14018,10646,7159⟩,
  ⟨142051,118015,118351,2467,391405,310060,307066,737991,650311,796964,4091315,2081559,2197028,1879031⟩
]
private def tr_pos2_c4 : List Vec14 := [
  ⟨0,0,0,0,0,0,0,1,0,0,0,0,0,0⟩,
  ⟨0,0,0,1,1,2,3,0,1,0,0,0,0,0⟩,
  ⟨1,2,3,0,2,1,2,16,10,11,62,30,31,32⟩,
  ⟨2,1,2,16,1369,1152,1168,20,36,82,95,121,90,56⟩,
  ⟨1369,1152,1168,20,3181,2495,2467,7229,6328,7710,39831,20216,21344,18334⟩,
  ⟨3181,2495,2467,7229,886612,736266,737991,21920,28730,63159,115718,105757,85655,61345⟩
]

/-- Theorem 8 (Strictly Positive `H > 0` `K = 5` Impossibility Witness):
    `H_pos1` and `H_pos2` are distinct, strictly positive integer matrices (`H_ij > 0` for all 21 entries)
    whose 14D shared readings agree IDENTICALLY on `R_0 .. R_5` AND on `m_6` (`col4` of `R_6`),
    diverging only at `L_6` (`col1..col3` of `R_6`). -/
theorem k5_strictly_positive_collision_witness :
    H_pos1 ≠ H_pos2 ∧
    allEntriesPositive H_pos1 ∧
    allEntriesPositive H_pos2 ∧
    (∀ k : Fin 6, observeRk H_pos1 false k.val = observeRk H_pos2 false k.val) ∧
    (observeRk H_pos1 false 6).col4 = (observeRk H_pos2 false 6).col4 ∧
    observeRk H_pos1 false 6 ≠ observeRk H_pos2 false 6 := by
  have ha1 := iterM_of_traceValid H_pos1 false tr_pos1_c1 0 eS1 eS1 rfl rfl
  have ha2 := iterM_of_traceValid H_pos1 false tr_pos1_c2 0 eS2 eS2 rfl rfl
  have ha3 := iterM_of_traceValid H_pos1 false tr_pos1_c3 0 eS3 eS3 rfl rfl
  have ha4 := iterM_of_traceValid H_pos1 false tr_pos1_c4 0 eS4 eS4 rfl rfl
  have hb1 := iterM_of_traceValid H_pos2 false tr_pos2_c1 0 eS1 eS1 rfl rfl
  have hb2 := iterM_of_traceValid H_pos2 false tr_pos2_c2 0 eS2 eS2 rfl rfl
  have hb3 := iterM_of_traceValid H_pos2 false tr_pos2_c3 0 eS3 eS3 rfl rfl
  have hb4 := iterM_of_traceValid H_pos2 false tr_pos2_c4 0 eS4 eS4 rfl rfl
  refine ⟨by decide, by unfold allEntriesPositive H_pos1; decide, by unfold allEntriesPositive H_pos2; decide, ?_, ?_, ?_⟩
  · intro ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => simp only [observeRk, ha1 0 (by decide), ha2 0 (by decide), ha3 0 (by decide), ha4 0 (by decide),
                      hb1 0 (by decide), hb2 0 (by decide), hb3 0 (by decide), hb4 0 (by decide)]; rfl
    | 2 => simp only [observeRk, ha1 1 (by decide), ha2 1 (by decide), ha3 1 (by decide), ha4 1 (by decide),
                      hb1 1 (by decide), hb2 1 (by decide), hb3 1 (by decide), hb4 1 (by decide)]; rfl
    | 3 => simp only [observeRk, ha1 2 (by decide), ha2 2 (by decide), ha3 2 (by decide), ha4 2 (by decide),
                      hb1 2 (by decide), hb2 2 (by decide), hb3 2 (by decide), hb4 2 (by decide)]; rfl
    | 4 => simp only [observeRk, ha1 3 (by decide), ha2 3 (by decide), ha3 3 (by decide), ha4 3 (by decide),
                      hb1 3 (by decide), hb2 3 (by decide), hb3 3 (by decide), hb4 3 (by decide)]; rfl
    | 5 => simp only [observeRk, ha1 4 (by decide), ha2 4 (by decide), ha3 4 (by decide), ha4 4 (by decide),
                      hb1 4 (by decide), hb2 4 (by decide), hb3 4 (by decide), hb4 4 (by decide)]; rfl
    | k + 6 => omega
  · have h6a : iterM H_pos1 false 6 eS4 = tr_pos1_c4[5] := ha4 5 (by decide)
    have h6b : iterM H_pos2 false 6 eS4 = tr_pos2_c4[5] := hb4 5 (by decide)
    simp only [observeRk, h6a, h6b]; rfl
  · intro heq
    have h6a : iterM H_pos1 false 6 eS1 = tr_pos1_c1[5] := ha1 5 (by decide)
    have h6b : iterM H_pos2 false 6 eS1 = tr_pos2_c1[5] := hb1 5 (by decide)
    have hcol : (observeRk H_pos1 false 6).col1 = (observeRk H_pos2 false 6).col1 :=
      congrArg Block4x4.col1 heq
    simp only [observeRk, h6a, h6b] at hcol
    exact absurd hcol (by decide)

-- Theorem 6c (UNIVERSAL Infinite-Depth 14D Broken-Chain Klein V_4 Invariance for ALL H and ALL k ∈ N!)
def H3x7.swap67 (H : H3x7) : H3x7 :=
  ⟨H.c1, H.c2, H.c3, H.c4, H.c5, H.c7, H.c6⟩

def H3x7.neg67 (H : H3x7) : H3x7 :=
  ⟨H.c1, H.c2, H.c3, H.c4, H.c5, Vec3.neg H.c6, Vec3.neg H.c7⟩

def H3x7.swapNeg67 (H : H3x7) : H3x7 :=
  ⟨H.c1, H.c2, H.c3, H.c4, H.c5, Vec3.neg H.c7, Vec3.neg H.c6⟩

def Vec14.swapW67 (v : Vec14) : Vec14 := { v with w6 := v.w7, w7 := v.w6 }
def Vec14.negW67 (v : Vec14) : Vec14 := { v with w6 := -v.w6, w7 := -v.w7 }
def Vec14.swapNegW67 (v : Vec14) : Vec14 := { v with w6 := -v.w7, w7 := -v.w6 }

theorem applyM_broken_swapW67 (H : H3x7) (v : Vec14) :
    applyM H.swap67 true v.swapW67 = (applyM H true v).swapW67 := by
  cases H; cases v
  simp only [applyM, H3x7.swap67, Vec14.swapW67, ite_true, Int.zero_mul, Int.add_zero,
             Vec14.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · omega

theorem applyM_broken_negW67 (H : H3x7) (v : Vec14) :
    applyM H.neg67 true v.negW67 = (applyM H true v).negW67 := by
  cases H with | mk c1 c2 c3 c4 c5 c6 c7 =>
  cases c6; cases c7; cases v
  simp only [applyM, H3x7.neg67, Vec3.neg, Vec14.negW67, ite_true, Int.zero_mul, Int.add_zero,
             Int.neg_mul, Int.mul_neg, Int.neg_neg, Vec14.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · omega
  · omega

theorem applyM_broken_swapNegW67 (H : H3x7) (v : Vec14) :
    applyM H.swapNeg67 true v.swapNegW67 = (applyM H true v).swapNegW67 := by
  cases H with | mk c1 c2 c3 c4 c5 c6 c7 =>
  cases c6; cases c7; cases v
  simp only [applyM, H3x7.swapNeg67, Vec3.neg, Vec14.swapNegW67, ite_true, Int.zero_mul, Int.add_zero,
             Int.neg_mul, Int.mul_neg, Int.neg_neg, Vec14.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega

theorem iterM_equivariant (H1 H2 : H3x7) (f : Vec14 → Vec14)
    (heq : ∀ v, applyM H2 true (f v) = f (applyM H1 true v))
    (k : Nat) (v : Vec14) :
    iterM H2 true k (f v) = f (iterM H1 true k v) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [iterM]
    rw [ih, heq]

/-- Theorem 6c (Universal Infinite-Depth Broken-Chain Klein V_4 Theorem):
    When the edge `W_5 - W_6` is absent, ALL FOUR Klein `V_4 = {±I_2, ±P_67}` transforms
    produce IDENTICAL `4 × 4` shared readings `R_k` for EVERY `H : H3x7` and EVERY `k : Nat`! -/
theorem broken_chain_V4_all_k_invariant (H : H3x7) (k : Nat) :
    observeRk H.swap67 true k = observeRk H true k ∧
    observeRk H.neg67 true k = observeRk H true k ∧
    observeRk H.swapNeg67 true k = observeRk H true k := by
  have h1 : ∀ v : Vec14, v.swapW67 = v → projS (iterM H.swap67 true k v) = projS (iterM H true k v) := by
    intro v hv
    calc projS (iterM H.swap67 true k v)
        = projS (iterM H.swap67 true k v.swapW67) := by rw [hv]
      _ = projS (iterM H true k v).swapW67 := by rw [iterM_equivariant H H.swap67 Vec14.swapW67 (applyM_broken_swapW67 H)]
      _ = projS (iterM H true k v) := rfl
  have h2 : ∀ v : Vec14, v.negW67 = v → projS (iterM H.neg67 true k v) = projS (iterM H true k v) := by
    intro v hv
    calc projS (iterM H.neg67 true k v)
        = projS (iterM H.neg67 true k v.negW67) := by rw [hv]
      _ = projS (iterM H true k v).negW67 := by rw [iterM_equivariant H H.neg67 Vec14.negW67 (applyM_broken_negW67 H)]
      _ = projS (iterM H true k v) := rfl
  have h3 : ∀ v : Vec14, v.swapNegW67 = v → projS (iterM H.swapNeg67 true k v) = projS (iterM H true k v) := by
    intro v hv
    calc projS (iterM H.swapNeg67 true k v)
        = projS (iterM H.swapNeg67 true k v.swapNegW67) := by rw [hv]
      _ = projS (iterM H true k v).swapNegW67 := by rw [iterM_equivariant H H.swapNeg67 Vec14.swapNegW67 (applyM_broken_swapNegW67 H)]
      _ = projS (iterM H true k v) := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [observeRk, Block4x4.mk.injEq]
    exact ⟨h1 eS1 rfl, h1 eS2 rfl, h1 eS3 rfl, h1 eS4 rfl⟩
  · simp only [observeRk, Block4x4.mk.injEq]
    exact ⟨h2 eS1 rfl, h2 eS2 rfl, h2 eS3 rfl, h2 eS4 rfl⟩
  · simp only [observeRk, Block4x4.mk.injEq]
    exact ⟨h3 eS1 rfl, h3 eS2 rfl, h3 eS3 rfl, h3 eS4 rfl⟩

-- Witness 3: Mixed Example Broken-Chain Klein V_4 Orbit Has Exact Cardinality 4 (all pairwise distinct)
def H_mixed : H3x7 :=
  ⟨⟨1, -2, 1⟩, ⟨-1, 1, 2⟩, ⟨2, 1, -1⟩, ⟨1, -1, 2⟩, ⟨-2, 2, 1⟩, ⟨1, -2, 1⟩, ⟨2, 1, -2⟩⟩

theorem broken_chain_mixed_V4_orbit_distinct :
    H_mixed ≠ H_mixed.swap67 ∧
    H_mixed ≠ H_mixed.neg67 ∧
    H_mixed ≠ H_mixed.swapNeg67 ∧
    H_mixed.swap67 ≠ H_mixed.neg67 ∧
    H_mixed.swap67 ≠ H_mixed.swapNeg67 ∧
    H_mixed.neg67 ≠ H_mixed.swapNeg67 ∧
    (∀ k : Nat,
      observeRk H_mixed.swap67 true k = observeRk H_mixed true k ∧
      observeRk H_mixed.neg67 true k = observeRk H_mixed true k ∧
      observeRk H_mixed.swapNeg67 true k = observeRk H_mixed true k) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   fun k => broken_chain_V4_all_k_invariant H_mixed k⟩

-- Axiom cleanliness audit (must print only standard Lean axioms: propext / Quot.sound / Classical.choice)
#print axioms sym_outer_sum_3d_rank6_exact
#print axioms factored_B_known_exact
#print axioms gamma_vanishing_beta_identity
#print axioms kernel_annihilation_Bn_Cn
#print axioms householder_rank2_commutator_identity
#print axioms broken_chain_T2_pow
#print axioms broken_chain_klein_V4_invariance
#print axioms broken_chain_V4_all_k_invariant
#print axioms broken_chain_mixed_V4_orbit_distinct
#print axioms applyM_symmetric
#print axioms sharpness_distance_9_witness
#print axioms k5_strictly_positive_collision_witness

end SharedAxis
