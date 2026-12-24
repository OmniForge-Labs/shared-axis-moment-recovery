/-!
# Universal All-(u, L) Square-Tail Algebraic Recovery — Standalone Core Lean 4 Formalization

Strictly standalone Core Lean 4 (v4.36.0):
  - ZERO Mathlib
  - ZERO `sorry` / `admit`
  - ZERO `native_decide`
  - ZERO custom axioms (verified by `#print axioms` and `lake env leanchecker --fresh`)

Formally certifies the general all-(u, L) mathematical theory over arbitrary commutative rings
and fields of characteristic != 2 (and ordered domains for singular-tail kernel annihilation):
  1. General (u, L) coupled-chain operator `M(H)` symmetry (`applyM_sym_general`).
  2. Exact moment identities `L_4 = I + H H^T`, `L_5 = H T_L H^T`, `L_6 = L_4^2 + h_1 h_1^T + H T_L^2 H^T`
     for all `u, L >= 1` (`L4_eq`, `L5_eq`, `L6_eq`).
  3. Unconditional Krylov prefix peeling from `R_0 .. R_{j+2}` for all `u, L >= 1`
     (`worst_case_recovery_general`, `prefix_uniqueness_general`).
  4. Prefix-to-tail residual identities `(A, B, C)` for all `u >= 2, p >= 4, L = p + u`.
  5. Universal Square-Tail core identities: `J = v v^T`, `beta = v^T Q b`, `gamma = c^T Q v`,
     three-term recurrence `K_op X = Y`, closed-form recovery, and end-to-end uniqueness from
     `R_0 .. R_{L - u + 2}` (`universal_square_tail_uniqueness`).
  6. Constructive all-(u, L) Zariski-genericity witness (`constructive_all_u_L_genericity_witness`).
  7. General-u ordered-domain singular-tail kernel annihilation (`general_u_kernel_annihilation`).
-/

namespace SharedAxisGeneral

-- ============================================================================
-- PART 1: Minimal Commutative Ring / Field Interfaces & Finite Sums
-- ============================================================================

class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

class CField (F : Type) extends CRing F where
  inv : F → F
  one_ne_zero : one ≠ zero
  two_ne_zero : add one one ≠ zero
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

namespace CRing

variable {R : Type} [CRing R]

def sub (a b : R) : R := CRing.add a (CRing.neg b)
def two : R := CRing.add CRing.one CRing.one

theorem add_zero (a : R) : CRing.add a CRing.zero = a := by
  rw [CRing.add_comm, CRing.zero_add]

theorem neg_add_cancel (a : R) : CRing.add (CRing.neg a) a = CRing.zero := by
  rw [CRing.add_comm, CRing.add_neg_cancel]

theorem mul_one (a : R) : CRing.mul a CRing.one = a := by
  rw [CRing.mul_comm, CRing.one_mul]

theorem right_distrib (a b c : R) :
    CRing.mul (CRing.add a b) c = CRing.add (CRing.mul a c) (CRing.mul b c) := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CRing.add a b = CRing.add a c) : b = c := by
  have h1 := congrArg (CRing.add (CRing.neg a)) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, neg_add_cancel, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : CRing.add b a = CRing.add c a) : b = c := by
  rw [CRing.add_comm b a, CRing.add_comm c a] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : R} (h : CRing.add a b = CRing.zero) : b = CRing.neg a := by
  apply add_left_cancel (a := a)
  rw [h, CRing.add_neg_cancel]

theorem neg_zero : CRing.neg (CRing.zero : R) = CRing.zero := by
  symm; apply neg_eq_of_add_eq_zero; exact CRing.zero_add _

theorem neg_neg (a : R) : CRing.neg (CRing.neg a) = a := by
  symm; apply neg_eq_of_add_eq_zero; exact neg_add_cancel a

theorem neg_add (a b : R) : CRing.neg (CRing.add a b) = CRing.add (CRing.neg a) (CRing.neg b) := by
  symm; apply neg_eq_of_add_eq_zero
  calc CRing.add (CRing.add a b) (CRing.add (CRing.neg a) (CRing.neg b))
      = CRing.add (CRing.add a (CRing.neg a)) (CRing.add b (CRing.neg b)) := by
          rw [CRing.add_assoc, ← CRing.add_assoc b, CRing.add_comm b (CRing.neg a),
              CRing.add_assoc (CRing.neg a), ← CRing.add_assoc a]
    _ = CRing.add CRing.zero CRing.zero := by rw [CRing.add_neg_cancel, CRing.add_neg_cancel]
    _ = CRing.zero := CRing.zero_add _

theorem mul_zero (a : R) : CRing.mul a CRing.zero = CRing.zero := by
  have h : CRing.add (CRing.mul a CRing.zero) (CRing.mul a CRing.zero) =
           CRing.add (CRing.mul a CRing.zero) CRing.zero := by
    rw [← CRing.left_distrib, CRing.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : CRing.mul CRing.zero a = CRing.zero := by
  rw [CRing.mul_comm, mul_zero]

theorem mul_neg (a b : R) : CRing.mul a (CRing.neg b) = CRing.neg (CRing.mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← CRing.left_distrib, CRing.add_neg_cancel, mul_zero]

theorem neg_mul (a b : R) : CRing.mul (CRing.neg a) b = CRing.neg (CRing.mul a b) := by
  rw [CRing.mul_comm, mul_neg, CRing.mul_comm]

theorem neg_mul_neg (a b : R) : CRing.mul (CRing.neg a) (CRing.neg b) = CRing.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : R) : sub a a = CRing.zero := CRing.add_neg_cancel a

theorem sub_zero (a : R) : sub a CRing.zero = a := by
  simp only [sub, neg_zero, add_zero]

theorem zero_sub (a : R) : sub CRing.zero a = CRing.neg a := by
  simp only [sub, CRing.zero_add]

theorem add_sub_cancel (a b : R) : sub (CRing.add a b) b = a := by
  simp only [sub, CRing.add_assoc, CRing.add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : R) : CRing.add (sub a b) b = a := by
  simp only [sub, CRing.add_assoc, neg_add_cancel, add_zero]

theorem mul_sub (a b c : R) : CRing.mul a (sub b c) = sub (CRing.mul a b) (CRing.mul a c) := by
  simp only [sub, CRing.left_distrib, mul_neg]

theorem sub_mul (a b c : R) : CRing.mul (sub a b) c = sub (CRing.mul a c) (CRing.mul b c) := by
  simp only [sub, right_distrib, neg_mul]

theorem sub_eq_zero_iff {a b : R} : sub a b = CRing.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => CRing.add x b) h
    simp only [sub_add_cancel, CRing.zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self a

theorem add_four_swap (a b c d : R) :
    CRing.add (CRing.add a b) (CRing.add c d) = CRing.add (CRing.add a c) (CRing.add b d) := by
  rw [CRing.add_assoc a b, ← CRing.add_assoc b c d, CRing.add_comm b c,
      CRing.add_assoc c b d, ← CRing.add_assoc a c]

theorem two_mul (a : R) : CRing.mul two a = CRing.add a a := by
  simp only [two, right_distrib, CRing.one_mul]

theorem mul_two (a : R) : CRing.mul a two = CRing.add a a := by
  rw [CRing.mul_comm, two_mul]

end CRing

theorem ite_T {c : Prop} [Decidable c] {α : Type} (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]

theorem ite_F {c : Prop} [Decidable c] {α : Type} (h : ¬ c) {a b : α} : (if c then a else b) = b := by
  simp [h]

theorem dite_T {c : Prop} [Decidable c] {α : Type} (h : c) {a : c → α} {b : ¬ c → α} :
    (if hc : c then a hc else b hc) = a h := by
  simp [h]

theorem dite_F {c : Prop} [Decidable c] {α : Type} (h : ¬ c) {a : c → α} {b : ¬ c → α} :
    (if hc : c then a hc else b hc) = b h := by
  simp [h]

namespace CField

variable {F : Type} [CField F]

theorem inv_mul_cancel (a : F) (ha : a ≠ CRing.zero) : CRing.mul (CField.inv a) a = CRing.one := by
  rw [CRing.mul_comm]; exact CField.mul_inv_cancel a ha

theorem mul_left_cancel {a b c : F} (ha : a ≠ CRing.zero)
    (h : CRing.mul a b = CRing.mul a c) : b = c := by
  have h1 := congrArg (CRing.mul (CField.inv a)) h
  rw [← CRing.mul_assoc, ← CRing.mul_assoc, inv_mul_cancel a ha, CRing.one_mul, CRing.one_mul] at h1
  exact h1

theorem mul_eq_zero_iff {a b : F} :
    CRing.mul a b = CRing.zero ↔ a = CRing.zero ∨ b = CRing.zero := by
  constructor
  · intro h
    by_cases ha : a = CRing.zero
    · exact Or.inl ha
    · right
      apply mul_left_cancel ha
      rw [h, CRing.mul_zero]
  · intro h
    rcases h with rfl | rfl
    · exact CRing.zero_mul b
    · exact CRing.mul_zero a

end CField

-- Finite sums over Fin n in any CRing R
def sumFin {R : Type} [CRing R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => CRing.zero
  | n + 1, f => CRing.add (sumFin n (fun i => f i.castSucc)) (f (Fin.last n))

section SumFinLemmas

variable {R : Type} [CRing R]

theorem sumFin_congr (n : Nat) {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  have : f = g := funext h
  rw [this]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (CRing.zero : R)) = CRing.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih, CRing.zero_add]

theorem sumFin_add (n : Nat) (f g : Fin n → R) :
    sumFin n (fun i => CRing.add (f i) (g i)) = CRing.add (sumFin n f) (sumFin n g) := by
  induction n with
  | zero => simp only [sumFin, CRing.zero_add]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, CRing.add_four_swap]

theorem sumFin_neg (n : Nat) (f : Fin n → R) :
    sumFin n (fun i => CRing.neg (f i)) = CRing.neg (sumFin n f) := by
  induction n with
  | zero => simp only [sumFin, CRing.neg_zero]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, CRing.neg_add]

theorem sumFin_sub (n : Nat) (f g : Fin n → R) :
    sumFin n (fun i => CRing.sub (f i) (g i)) = CRing.sub (sumFin n f) (sumFin n g) := by
  simp only [CRing.sub, sumFin_add, sumFin_neg]

theorem sumFin_mul_left (n : Nat) (c : R) (f : Fin n → R) :
    sumFin n (fun i => CRing.mul c (f i)) = CRing.mul c (sumFin n f) := by
  induction n with
  | zero => simp only [sumFin, CRing.mul_zero]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, CRing.left_distrib]

theorem sumFin_mul_right (n : Nat) (f : Fin n → R) (c : R) :
    sumFin n (fun i => CRing.mul (f i) c) = CRing.mul (sumFin n f) c := by
  induction n with
  | zero => simp only [sumFin, CRing.zero_mul]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, CRing.right_distrib]

theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → R) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm; exact sumFin_zero n
  | succ k ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

theorem sumFin_ite_eq (n : Nat) (k : Fin n) (f : Fin n → R) :
    sumFin n (fun i => if k = i then f i else CRing.zero) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFin]
    by_cases hk : k = Fin.last m
    · subst hk
      have hzero : sumFin m (fun i => if Fin.last m = i.castSucc then f i.castSucc else CRing.zero) = CRing.zero := by
        rw [sumFin_congr m (g := fun _ => CRing.zero)]
        · exact sumFin_zero m
        · intro i
          have hne : Fin.last m ≠ i.castSucc := by
            intro heq; exact Nat.ne_of_gt i.isLt (congrArg Fin.val heq)
          simp [hne]
      rw [hzero, CRing.zero_add]; simp
    · obtain ⟨k', rfl⟩ : ∃ k' : Fin m, k = k'.castSucc := by
        refine ⟨⟨k.val, ?_⟩, Fin.ext rfl⟩
        have hlt : k.val < m + 1 := k.isLt
        have hne : k.val ≠ m := fun h => hk (Fin.ext h)
        omega
      have hneq_last : ¬ (k'.castSucc = Fin.last m) := hk
      simp only [hneq_last, ite_false, CRing.add_zero]
      have hcongr : ∀ i : Fin m,
          (if k'.castSucc = i.castSucc then f i.castSucc else CRing.zero) =
          (if k' = i then f i.castSucc else CRing.zero) := by
        intro i
        have hiff : (k'.castSucc = i.castSucc) ↔ (k' = i) := by
          constructor
          · intro h; exact Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) h)
          · intro h; subst h; rfl
        by_cases h : k' = i <;> simp [hiff, h]
      rw [sumFin_congr m hcongr]
      exact ih k' (fun i => f i.castSucc)

theorem sumFin_ite_eq' (n : Nat) (k : Fin n) (f : Fin n → R) :
    sumFin n (fun i => if i = k then f i else CRing.zero) = f k := by
  rw [sumFin_congr n (g := fun i => if k = i then f i else CRing.zero)]
  · exact sumFin_ite_eq n k f
  · intro i; by_cases h : i = k
    · subst h; simp
    · have h' : k ≠ i := fun hc => h hc.symm
      simp [h, h']

theorem sumFin_delta_mul (n : Nat) (k : Fin n) (f : Fin n → R) :
    sumFin n (fun i => CRing.mul (if k = i then CRing.one else CRing.zero) (f i)) = f k := by
  rw [sumFin_congr n (g := fun i => if k = i then f i else CRing.zero)]
  · exact sumFin_ite_eq n k f
  · intro i; by_cases h : k = i <;> simp [h, CRing.one_mul, CRing.zero_mul]

theorem sumFin_mul_delta (n : Nat) (k : Fin n) (f : Fin n → R) :
    sumFin n (fun i => CRing.mul (f i) (if i = k then CRing.one else CRing.zero)) = f k := by
  rw [sumFin_congr n (g := fun i => if i = k then f i else CRing.zero)]
  · exact sumFin_ite_eq' n k f
  · intro i; by_cases h : i = k <;> simp [h, CRing.mul_one, CRing.mul_zero]

/-- Split a sum over `Fin (p + u)` into the prefix `Fin p` and tail `Fin u`. -/
theorem sumFin_add_split (p u : Nat) (f : Fin (p + u) → R) :
    sumFin (p + u) f =
    CRing.add
      (sumFin p (fun j => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right p u)⟩))
      (sumFin u (fun t => f ⟨p + t.val, Nat.add_lt_add_left t.isLt p⟩)) := by
  induction u with
  | zero =>
    simp only [Nat.add_zero, sumFin, CRing.add_zero]
    rfl
  | succ k ih =>
    have hstep : sumFin (p + (k + 1)) f =
        CRing.add (sumFin (p + k) (fun i => f i.castSucc)) (f (Fin.last (p + k))) := rfl
    rw [hstep, ih (fun i => f i.castSucc)]
    simp only [sumFin, CRing.add_assoc]
    rfl

end SumFinLemmas


-- ============================================================================
-- PART 2: General Fin-Indexed Matrix & Vector Algebra over CRing R
-- ============================================================================

abbrev Vec (n : Nat) (R : Type) := Fin n → R
abbrev Mat (m n : Nat) (R : Type) := Fin m → Fin n → R

section MatrixOps

variable {R : Type} [CRing R]

def vecZero (n : Nat) : Vec n R := fun _ => CRing.zero
def vecAdd {n : Nat} (u v : Vec n R) : Vec n R := fun i => CRing.add (u i) (v i)
def vecSub {n : Nat} (u v : Vec n R) : Vec n R := fun i => CRing.sub (u i) (v i)
def vecNeg {n : Nat} (u : Vec n R) : Vec n R := fun i => CRing.neg (u i)
def vecScale {n : Nat} (s : R) (u : Vec n R) : Vec n R := fun i => CRing.mul s (u i)
def vecDot {n : Nat} (u v : Vec n R) : R := sumFin n (fun i => CRing.mul (u i) (v i))
def stdBasis (n : Nat) (k : Fin n) : Vec n R := fun i => if i = k then CRing.one else CRing.zero

def matZero (m n : Nat) : Mat m n R := fun _ _ => CRing.zero
def matId (n : Nat) : Mat n n R := fun i j => if i = j then CRing.one else CRing.zero
def matAdd {m n : Nat} (A B : Mat m n R) : Mat m n R := fun i j => CRing.add (A i j) (B i j)
def matSub {m n : Nat} (A B : Mat m n R) : Mat m n R := fun i j => CRing.sub (A i j) (B i j)
def matScale {m n : Nat} (s : R) (A : Mat m n R) : Mat m n R := fun i j => CRing.mul s (A i j)
def matTrans {m n : Nat} (A : Mat m n R) : Mat n m R := fun i j => A j i
def matMul {m k n : Nat} (A : Mat m k R) (B : Mat k n R) : Mat m n R :=
  fun i j => sumFin k (fun t => CRing.mul (A i t) (B t j))
def matVec {m n : Nat} (A : Mat m n R) (v : Vec n R) : Vec m R :=
  fun i => sumFin n (fun j => CRing.mul (A i j) (v j))
def outer {m n : Nat} (u : Vec m R) (v : Vec n R) : Mat m n R :=
  fun i j => CRing.mul (u i) (v j)
def matTrace {n : Nat} (A : Mat n n R) : R := sumFin n (fun i => A i i)
def matCol {m n : Nat} (A : Mat m n R) (j : Fin n) : Vec m R := fun i => A i j

/-- Unit path adjacency matrix `T_n` with `(T_n)_{i,j} = 1` iff `|i - j| = 1`. -/
def pathAdj (n : Nat) : Mat n n R :=
  fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then CRing.one else CRing.zero

theorem pathAdj_sym (n : Nat) : matTrans (pathAdj (R := R) n) = pathAdj n := by
  funext i j
  simp only [matTrans, pathAdj]
  by_cases h : j.val + 1 = i.val ∨ i.val + 1 = j.val
  · have h' : i.val + 1 = j.val ∨ j.val + 1 = i.val := h.symm
    simp [h, h']
  · have h' : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := fun hc => h hc.symm
    simp [h, h']

theorem pathAdj_diag_zero (n : Nat) (i : Fin n) : pathAdj (R := R) n i i = CRing.zero := by
  simp only [pathAdj]
  have h : ¬ (i.val + 1 = i.val ∨ i.val + 1 = i.val) := by omega
  simp only [h, ite_false]

theorem matTrace_pathAdj (n : Nat) : matTrace (pathAdj (R := R) n) = CRing.zero := by
  unfold matTrace
  rw [sumFin_congr n (g := fun _ => CRing.zero) (fun i => pathAdj_diag_zero n i)]
  exact sumFin_zero n

theorem vecDot_comm {n : Nat} (u v : Vec n R) : vecDot u v = vecDot v u := by
  unfold vecDot
  exact sumFin_congr n (fun i => CRing.mul_comm (u i) (v i))

theorem vecDot_add_left {n : Nat} (u1 u2 v : Vec n R) :
    vecDot (vecAdd u1 u2) v = CRing.add (vecDot u1 v) (vecDot u2 v) := by
  unfold vecDot vecAdd
  rw [← sumFin_add]
  exact sumFin_congr n (fun i => CRing.right_distrib (u1 i) (u2 i) (v i))

theorem vecDot_add_right {n : Nat} (u v1 v2 : Vec n R) :
    vecDot u (vecAdd v1 v2) = CRing.add (vecDot u v1) (vecDot u v2) := by
  rw [vecDot_comm, vecDot_add_left, vecDot_comm v1 u, vecDot_comm v2 u]

theorem vecDot_scale_left {n : Nat} (s : R) (u v : Vec n R) :
    vecDot (vecScale s u) v = CRing.mul s (vecDot u v) := by
  unfold vecDot vecScale
  rw [← sumFin_mul_left]
  exact sumFin_congr n (fun i => CRing.mul_assoc s (u i) (v i))

theorem vecDot_scale_right {n : Nat} (s : R) (u v : Vec n R) :
    vecDot u (vecScale s v) = CRing.mul s (vecDot u v) := by
  rw [vecDot_comm, vecDot_scale_left, vecDot_comm]

theorem vecDot_matVec {m n : Nat} (u : Vec m R) (A : Mat m n R) (v : Vec n R) :
    vecDot u (matVec A v) = vecDot (matVec (matTrans A) u) v := by
  unfold vecDot matVec matTrans
  have hL : sumFin m (fun i => CRing.mul (u i) (sumFin n (fun j => CRing.mul (A i j) (v j)))) =
            sumFin m (fun i => sumFin n (fun j => CRing.mul (u i) (CRing.mul (A i j) (v j)))) :=
    sumFin_congr m (fun i => (sumFin_mul_left n (u i) _).symm)
  have hR : sumFin n (fun j => CRing.mul (sumFin m (fun i => CRing.mul (A i j) (u i))) (v j)) =
            sumFin n (fun j => sumFin m (fun i => CRing.mul (CRing.mul (A i j) (u i)) (v j))) :=
    sumFin_congr n (fun j => (sumFin_mul_right m _ (v j)).symm)
  rw [hL, hR, sumFin_comm]
  refine sumFin_congr n (fun j => sumFin_congr m (fun i => ?_))
  rw [CRing.mul_comm (A i j) (u i), CRing.mul_assoc]

theorem matMul_assoc {m k l n : Nat} (A : Mat m k R) (B : Mat k l R) (C : Mat l n R) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have hL : sumFin l (fun t => CRing.mul (sumFin k (fun r => CRing.mul (A i r) (B r t))) (C t j)) =
            sumFin l (fun t => sumFin k (fun r => CRing.mul (CRing.mul (A i r) (B r t)) (C t j))) :=
    sumFin_congr l (fun t => (sumFin_mul_right k _ (C t j)).symm)
  have hR : sumFin k (fun r => CRing.mul (A i r) (sumFin l (fun t => CRing.mul (B r t) (C t j)))) =
            sumFin k (fun r => sumFin l (fun t => CRing.mul (A i r) (CRing.mul (B r t) (C t j)))) :=
    sumFin_congr k (fun r => (sumFin_mul_left l (A i r) _).symm)
  rw [hL, hR, sumFin_comm]
  exact sumFin_congr k (fun r => sumFin_congr l (fun t => CRing.mul_assoc (A i r) (B r t) (C t j)))

theorem matMul_id_left {m n : Nat} (A : Mat m n R) : matMul (matId m) A = A := by
  funext i j
  unfold matMul matId
  exact sumFin_delta_mul m i (fun t => A t j)

theorem matMul_id_right {m n : Nat} (A : Mat m n R) : matMul A (matId n) = A := by
  funext i j
  unfold matMul matId
  exact sumFin_mul_delta n j (fun t => A i t)

theorem matTrans_mul {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  unfold matTrans matMul
  exact sumFin_congr k (fun t => CRing.mul_comm (A j t) (B t i))

omit [CRing R] in
theorem matTrans_trans {m n : Nat} (A : Mat m n R) : matTrans (matTrans A) = A := rfl

theorem matTrans_outer {m n : Nat} (u : Vec m R) (v : Vec n R) :
    matTrans (outer u v) = outer v u := by
  funext i j; exact CRing.mul_comm (u j) (v i)

theorem matMul_add_left {m k n : Nat} (A B : Mat m k R) (C : Mat k n R) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; unfold matMul matAdd
  rw [← sumFin_add]
  exact sumFin_congr k (fun t => CRing.right_distrib (A i t) (B i t) (C t j))

theorem matMul_add_right {m k n : Nat} (A : Mat m k R) (B C : Mat k n R) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; unfold matMul matAdd
  rw [← sumFin_add]
  exact sumFin_congr k (fun t => CRing.left_distrib (A i t) (B t j) (C t j))

theorem matMul_sub_left {m k n : Nat} (A B : Mat m k R) (C : Mat k n R) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j; unfold matMul matSub
  rw [← sumFin_sub]
  exact sumFin_congr k (fun t => CRing.sub_mul (A i t) (B i t) (C t j))

theorem matMul_sub_right {m k n : Nat} (A : Mat m k R) (B C : Mat k n R) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j; unfold matMul matSub
  rw [← sumFin_sub]
  exact sumFin_congr k (fun t => CRing.mul_sub (A i t) (B t j) (C t j))

theorem matMul_vec {m k n : Nat} (A : Mat m k R) (B : Mat k n R) (v : Vec n R) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i; unfold matMul matVec
  have hL : sumFin n (fun j => CRing.mul (sumFin k (fun t => CRing.mul (A i t) (B t j))) (v j)) =
            sumFin n (fun j => sumFin k (fun t => CRing.mul (CRing.mul (A i t) (B t j)) (v j))) :=
    sumFin_congr n (fun j => (sumFin_mul_right k _ (v j)).symm)
  have hR : sumFin k (fun t => CRing.mul (A i t) (sumFin n (fun j => CRing.mul (B t j) (v j)))) =
            sumFin k (fun t => sumFin n (fun j => CRing.mul (A i t) (CRing.mul (B t j) (v j)))) :=
    sumFin_congr k (fun t => (sumFin_mul_left n (A i t) _).symm)
  rw [hL, hR, sumFin_comm]
  exact sumFin_congr k (fun t => sumFin_congr n (fun j => CRing.mul_assoc (A i t) (B t j) (v j)))

theorem matVec_id {n : Nat} (v : Vec n R) : matVec (matId n) v = v := by
  funext i; unfold matVec matId; exact sumFin_delta_mul n i v

theorem matVec_add {m n : Nat} (A : Mat m n R) (u v : Vec n R) :
    matVec A (vecAdd u v) = vecAdd (matVec A u) (matVec A v) := by
  funext i; unfold matVec vecAdd; rw [← sumFin_add]
  exact sumFin_congr n (fun j => CRing.left_distrib (A i j) (u j) (v j))

theorem matVec_matAdd {m n : Nat} (A B : Mat m n R) (v : Vec n R) :
    matVec (matAdd A B) v = vecAdd (matVec A v) (matVec B v) := by
  funext i; unfold matVec matAdd vecAdd; rw [← sumFin_add]
  exact sumFin_congr n (fun j => CRing.right_distrib (A i j) (B i j) (v j))

theorem matVec_sub {m n : Nat} (A : Mat m n R) (u v : Vec n R) :
    matVec A (vecSub u v) = vecSub (matVec A u) (matVec A v) := by
  funext i; unfold matVec vecSub; rw [← sumFin_sub]
  exact sumFin_congr n (fun j => CRing.mul_sub (A i j) (u j) (v j))

theorem matVec_scale {m n : Nat} (A : Mat m n R) (s : R) (v : Vec n R) :
    matVec A (vecScale s v) = vecScale s (matVec A v) := by
  funext i; unfold matVec vecScale; rw [← sumFin_mul_left]
  refine sumFin_congr n (fun j => ?_)
  rw [CRing.mul_comm (A i j), CRing.mul_assoc, CRing.mul_comm (v j)]

theorem matVec_outer {m n : Nat} (u : Vec m R) (v w : Vec n R) :
    matVec (outer u v) w = vecScale (vecDot v w) u := by
  funext i; unfold matVec outer vecScale vecDot
  rw [CRing.mul_comm, ← sumFin_mul_left]
  exact sumFin_congr n (fun j => CRing.mul_assoc (u i) (v j) (w j))

theorem matMul_outer_left {m k n : Nat} (u : Vec m R) (v : Vec k R) (B : Mat k n R) :
    matMul (outer u v) B = outer u (matVec (matTrans B) v) := by
  funext i j; unfold matMul outer matVec matTrans
  rw [← sumFin_mul_left]
  refine sumFin_congr k (fun t => ?_)
  rw [CRing.mul_assoc, CRing.mul_comm (v t) (B t j)]

theorem matMul_outer_right {m k n : Nat} (A : Mat m k R) (u : Vec k R) (v : Vec n R) :
    matMul A (outer u v) = outer (matVec A u) v := by
  funext i j; unfold matMul outer matVec
  rw [← sumFin_mul_right]
  exact sumFin_congr k (fun t => (CRing.mul_assoc (A i t) (u t) (v j)).symm)

theorem outer_mul_outer {m k n : Nat} (u : Vec m R) (v w : Vec k R) (z : Vec n R) :
    matMul (outer u v) (outer w z) = matScale (vecDot v w) (outer u z) := by
  funext i j; unfold matMul outer matScale vecDot
  rw [CRing.mul_comm, ← sumFin_mul_left]
  refine sumFin_congr k (fun t => ?_)
  calc CRing.mul (CRing.mul (u i) (v t)) (CRing.mul (w t) (z j))
      = CRing.mul (u i) (CRing.mul (v t) (CRing.mul (w t) (z j))) := CRing.mul_assoc _ _ _
    _ = CRing.mul (u i) (CRing.mul (CRing.mul (v t) (w t)) (z j)) := by rw [← CRing.mul_assoc (v t)]
    _ = CRing.mul (u i) (CRing.mul (z j) (CRing.mul (v t) (w t))) := by rw [CRing.mul_comm (CRing.mul (v t) (w t))]
    _ = CRing.mul (CRing.mul (u i) (z j)) (CRing.mul (v t) (w t)) := (CRing.mul_assoc _ _ _).symm

theorem matTrace_add {n : Nat} (A B : Mat n n R) :
    matTrace (matAdd A B) = CRing.add (matTrace A) (matTrace B) := by
  unfold matTrace matAdd; exact sumFin_add n _ _

theorem matTrace_mul_comm {m n : Nat} (A : Mat m n R) (B : Mat n m R) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [sumFin_comm]
  exact sumFin_congr n (fun j => sumFin_congr m (fun i => CRing.mul_comm (A i j) (B j i)))

theorem matTrace_outer {n : Nat} (Q : Mat n n R) (u v : Vec n R) :
    matTrace (matMul Q (outer u v)) = vecDot v (matVec Q u) := by
  rw [matMul_outer_right]
  unfold matTrace outer vecDot
  exact sumFin_congr n (fun i => CRing.mul_comm (matVec Q u i) (v i))

theorem matCol_mul {m k n : Nat} (A : Mat m k R) (B : Mat k n R) (j : Fin n) :
    matCol (matMul A B) j = matVec A (matCol B j) := rfl

theorem matVec_stdBasis {m n : Nat} (A : Mat m n R) (j : Fin n) :
    matVec A (stdBasis n j) = matCol A j := by
  funext i; unfold matVec stdBasis matCol
  exact sumFin_mul_delta n j (fun t => A i t)

end MatrixOps


-- ============================================================================
-- PART 3: General All-(u, L) Operator M(H), Symmetry, Moments L_4, L_5, L_6,
--         and Unconditional Krylov Prefix Peeling (K = L + 2)
-- ============================================================================

section OperatorGeneral

variable {R : Type} [CRing R]

/-- Block-structured state vector in `R^{2u + 1 + L}`: `(S_1..S_u | S_{u+1} | U_1..U_u | W_1..W_L)`. -/
structure State (u L : Nat) (R : Type) where
  s : Vec u R
  sLast : R
  uVec : Vec u R
  w : Vec L R

def State.zero (u L : Nat) : State u L R :=
  ⟨vecZero u, CRing.zero, vecZero u, vecZero L⟩

def State.add {u L : Nat} (a b : State u L R) : State u L R :=
  ⟨vecAdd a.s b.s, CRing.add a.sLast b.sLast, vecAdd a.uVec b.uVec, vecAdd a.w b.w⟩

def State.sub {u L : Nat} (a b : State u L R) : State u L R :=
  ⟨vecSub a.s b.s, CRing.sub a.sLast b.sLast, vecSub a.uVec b.uVec, vecSub a.w b.w⟩

def State.scale {u L : Nat} (c : R) (a : State u L R) : State u L R :=
  ⟨vecScale c a.s, CRing.mul c a.sLast, vecScale c a.uVec, vecScale c a.w⟩

def State.dot {u L : Nat} (a b : State u L R) : R :=
  CRing.add
    (CRing.add (vecDot a.s b.s) (CRing.mul a.sLast b.sLast))
    (CRing.add (vecDot a.uVec b.uVec) (vecDot a.w b.w))

def eS {u L : Nat} (i : Fin u) : State u L R :=
  ⟨stdBasis u i, CRing.zero, vecZero u, vecZero L⟩

def eSLast {u L : Nat} : State u L R :=
  ⟨vecZero u, CRing.one, vecZero u, vecZero L⟩

def eU {u L : Nat} (i : Fin u) : State u L R :=
  ⟨vecZero u, CRing.zero, stdBasis u i, vecZero L⟩

def eW {u L : Nat} (j : Fin L) : State u L R :=
  ⟨vecZero u, CRing.zero, vecZero u, stdBasis L j⟩

/-- General `(2u+1+L) x (2u+1+L)` symmetric coupled-chain operator `M(H)` for any `u`, `L >= 1`. -/
def applyM {u L : Nat} (hL : 0 < L) (H : Mat u L R) (v : State u L R) : State u L R :=
  { s := v.uVec
    sLast := v.w ⟨0, hL⟩
    uVec := vecAdd v.s (matVec H v.w)
    w := vecAdd
      (vecAdd (fun j => if j.val = 0 then v.sLast else CRing.zero) (matVec (matTrans H) v.uVec))
      (matVec (pathAdj L) v.w) }

def iterM {u L : Nat} (hL : 0 < L) (H : Mat u L R) : Nat → State u L R → State u L R
  | 0, v => v
  | k + 1, v => applyM hL H (iterM hL H k v)

/-- Theorem (Universal Symmetry of `M(H)` for all `u, L >= 1` and all `H`):
    `<a, M(H) b> = <M(H) a, b>`. -/
theorem applyM_sym_general {u L : Nat} (hL : 0 < L) (H : Mat u L R) (a b : State u L R) :
    State.dot a (applyM hL H b) = State.dot (applyM hL H a) b := by
  unfold State.dot applyM
  dsimp only
  have h1 : vecDot a.uVec (vecAdd b.s (matVec H b.w)) =
            CRing.add (vecDot a.uVec b.s) (vecDot a.uVec (matVec H b.w)) := vecDot_add_right _ _ _
  have h2 : vecDot (vecAdd a.s (matVec H a.w)) b.uVec =
            CRing.add (vecDot a.s b.uVec) (vecDot (matVec H a.w) b.uVec) := vecDot_add_left _ _ _
  have h3 : vecDot a.w
      (vecAdd (vecAdd (fun j => if j.val = 0 then b.sLast else CRing.zero)
                      (matVec (matTrans H) b.uVec)) (matVec (pathAdj L) b.w)) =
            CRing.add (CRing.add (CRing.mul (a.w ⟨0, hL⟩) b.sLast) (vecDot a.w (matVec (matTrans H) b.uVec)))
                      (vecDot a.w (matVec (pathAdj L) b.w)) := by
    rw [vecDot_add_right, vecDot_add_right]
    congr 1; congr 1
    unfold vecDot
    have hcongr : ∀ j : Fin L,
        CRing.mul (a.w j) (if j.val = 0 then b.sLast else CRing.zero) =
        if j = ⟨0, hL⟩ then CRing.mul (a.w j) b.sLast else CRing.zero := by
      intro j
      by_cases hj : j.val = 0
      · have hjeq : j = ⟨0, hL⟩ := Fin.ext hj
        simp [hjeq]
      · have hjne : j ≠ ⟨0, hL⟩ := fun hc => hj (congrArg Fin.val hc)
        simp [hj, hjne, CRing.mul_zero]
    rw [sumFin_congr L hcongr, sumFin_ite_eq']
  have h4 : vecDot
      (vecAdd (vecAdd (fun j => if j.val = 0 then a.sLast else CRing.zero)
                      (matVec (matTrans H) a.uVec)) (matVec (pathAdj L) a.w)) b.w =
            CRing.add (CRing.add (CRing.mul a.sLast (b.w ⟨0, hL⟩)) (vecDot (matVec (matTrans H) a.uVec) b.w))
                      (vecDot (matVec (pathAdj L) a.w) b.w) := by
    rw [vecDot_add_left, vecDot_add_left]
    congr 1; congr 1
    unfold vecDot
    have hcongr : ∀ j : Fin L,
        CRing.mul (if j.val = 0 then a.sLast else CRing.zero) (b.w j) =
        if j = ⟨0, hL⟩ then CRing.mul a.sLast (b.w j) else CRing.zero := by
      intro j
      by_cases hj : j.val = 0
      · have hjeq : j = ⟨0, hL⟩ := Fin.ext hj
        simp [hjeq]
      · have hjne : j ≠ ⟨0, hL⟩ := fun hc => hj (congrArg Fin.val hc)
        simp [hj, hjne, CRing.zero_mul]
    rw [sumFin_congr L hcongr, sumFin_ite_eq']
  have hH1 : vecDot a.uVec (matVec H b.w) = vecDot (matVec (matTrans H) a.uVec) b.w := vecDot_matVec _ _ _
  have hH2 : vecDot a.w (matVec (matTrans H) b.uVec) = vecDot (matVec H a.w) b.uVec := by
    rw [vecDot_matVec, matTrans_trans]
  have hT : vecDot a.w (matVec (pathAdj L) b.w) = vecDot (matVec (pathAdj L) a.w) b.w := by
    rw [vecDot_matVec, pathAdj_sym]
  rw [h1, h2, h3, h4, hH1, hH2, hT]
  -- Now both sides are sums of the exact same 6 terms!
  -- LHS: ((p + q) + ((r + s) + ((t + x) + y))) where
  --   p = a.s·b.u, q = a.sLast·b.w0, r = a.u·b.s, s = (H^T a.u)·b.w, t = a.w0·b.sLast, x = (H a.w)·b.u, y = (T a.w)·b.w
  -- RHS: ((r + t) + ((p + x) + ((q + s) + y)))
  -- Rearrange symmetrically using add_assoc, add_comm, add_four_swap:
  generalize vecDot a.s b.uVec = p
  generalize CRing.mul a.sLast (b.w ⟨0, hL⟩) = q
  generalize vecDot a.uVec b.s = r
  generalize vecDot (matVec (matTrans H) a.uVec) b.w = s
  generalize CRing.mul (a.w ⟨0, hL⟩) b.sLast = t
  generalize vecDot (matVec H a.w) b.uVec = x
  generalize vecDot (matVec (pathAdj L) a.w) b.w = y
  -- LHS: (p + q) + ((r + s) + ((t + x) + y))
  -- RHS: (r + t) + ((p + x) + ((q + s) + y))
  have stepL :
      CRing.add (CRing.add p q) (CRing.add (CRing.add r s) (CRing.add (CRing.add t x) y)) =
      CRing.add (CRing.add (CRing.add p r) (CRing.add q t)) (CRing.add (CRing.add s x) y) := by
    calc CRing.add (CRing.add p q) (CRing.add (CRing.add r s) (CRing.add (CRing.add t x) y))
        = CRing.add (CRing.add p q) (CRing.add (CRing.add (CRing.add r s) (CRing.add t x)) y) := by
            rw [CRing.add_assoc (CRing.add r s)]
      _ = CRing.add (CRing.add p q) (CRing.add (CRing.add (CRing.add r t) (CRing.add s x)) y) := by
            rw [CRing.add_four_swap r s t x]
      _ = CRing.add (CRing.add (CRing.add p q) (CRing.add r t)) (CRing.add (CRing.add s x) y) := by
            rw [CRing.add_assoc (CRing.add r t), ← CRing.add_assoc (CRing.add p q)]
      _ = CRing.add (CRing.add (CRing.add p r) (CRing.add q t)) (CRing.add (CRing.add s x) y) := by
            rw [CRing.add_four_swap p q r t]
  have stepR :
      CRing.add (CRing.add r t) (CRing.add (CRing.add p x) (CRing.add (CRing.add q s) y)) =
      CRing.add (CRing.add (CRing.add p r) (CRing.add q t)) (CRing.add (CRing.add s x) y) := by
    calc CRing.add (CRing.add r t) (CRing.add (CRing.add p x) (CRing.add (CRing.add q s) y))
        = CRing.add (CRing.add r t) (CRing.add (CRing.add (CRing.add p x) (CRing.add q s)) y) := by
            rw [CRing.add_assoc (CRing.add p x)]
      _ = CRing.add (CRing.add r t) (CRing.add (CRing.add (CRing.add p q) (CRing.add x s)) y) := by
            rw [CRing.add_four_swap p x q s]
      _ = CRing.add (CRing.add (CRing.add r t) (CRing.add p q)) (CRing.add (CRing.add x s) y) := by
            rw [CRing.add_assoc (CRing.add p q), ← CRing.add_assoc (CRing.add r t)]
      _ = CRing.add (CRing.add (CRing.add p q) (CRing.add r t)) (CRing.add (CRing.add s x) y) := by
            rw [CRing.add_comm (CRing.add r t) (CRing.add p q), CRing.add_comm x s]
      _ = CRing.add (CRing.add (CRing.add p r) (CRing.add q t)) (CRing.add (CRing.add s x) y) := by
            rw [CRing.add_four_swap p q r t]
  rw [stepL, stepR]

-- Linear structure of applyM and symmetry of iterM
theorem applyM_add {u L : Nat} (hL : 0 < L) (H : Mat u L R) (a b : State u L R) :
    applyM hL H (State.add a b) = State.add (applyM hL H a) (applyM hL H b) := by
  unfold applyM State.add
  simp only [State.mk.injEq, true_and]
  refine ⟨rfl, ?_, ?_⟩
  · funext i; simp only [vecAdd, matVec_add]
    exact CRing.add_four_swap _ _ _ _
  · funext j; simp only [vecAdd, matVec_add]
    have hite : (if j.val = 0 then CRing.add a.sLast b.sLast else CRing.zero) =
                CRing.add (if j.val = 0 then a.sLast else CRing.zero) (if j.val = 0 then b.sLast else CRing.zero) := by
      by_cases h : j.val = 0 <;> simp [h, CRing.zero_add]
    rw [hite, CRing.add_four_swap (if j.val = 0 then a.sLast else CRing.zero), CRing.add_four_swap]

theorem applyM_sub {u L : Nat} (hL : 0 < L) (H : Mat u L R) (a b : State u L R) :
    applyM hL H (State.sub a b) = State.sub (applyM hL H a) (applyM hL H b) := by
  unfold applyM State.sub
  simp only [State.mk.injEq, true_and]
  refine ⟨rfl, ?_, ?_⟩
  · funext i; simp only [vecAdd, vecSub, matVec_sub, CRing.sub, CRing.neg_add]
    exact CRing.add_four_swap _ _ _ _
  · funext j; simp only [vecAdd, vecSub, matVec_sub, CRing.sub, CRing.neg_add]
    have hite : (if j.val = 0 then CRing.add a.sLast (CRing.neg b.sLast) else CRing.zero) =
                CRing.add (if j.val = 0 then a.sLast else CRing.zero)
                          (CRing.neg (if j.val = 0 then b.sLast else CRing.zero)) := by
      by_cases h : j.val = 0 <;> simp [h, CRing.neg_zero, CRing.zero_add]
    rw [hite, CRing.add_four_swap (if j.val = 0 then a.sLast else CRing.zero), CRing.add_four_swap]

theorem applyM_scale {u L : Nat} (hL : 0 < L) (H : Mat u L R) (c : R) (a : State u L R) :
    applyM hL H (State.scale c a) = State.scale c (applyM hL H a) := by
  unfold applyM State.scale
  simp only [State.mk.injEq, true_and]
  refine ⟨rfl, ?_, ?_⟩
  · funext i; simp only [vecAdd, vecScale, matVec_scale, CRing.left_distrib]
  · funext j; simp only [vecAdd, vecScale, matVec_scale, CRing.left_distrib]
    have hite : (if j.val = 0 then CRing.mul c a.sLast else CRing.zero) =
                CRing.mul c (if j.val = 0 then a.sLast else CRing.zero) := by
      by_cases h : j.val = 0 <;> simp [h, CRing.mul_zero]
    rw [hite]

theorem iterM_add_steps {u L : Nat} (hL : 0 < L) (H : Mat u L R) (k m : Nat) (v : State u L R) :
    iterM hL H (k + m) v = iterM hL H k (iterM hL H m v) := by
  induction k with
  | zero => simp [iterM]
  | succ r ih =>
    have h1 : r + 1 + m = (r + m) + 1 := by omega
    rw [h1, iterM, ih, iterM]

theorem iterM_sym_step {u L : Nat} (hL : 0 < L) (H : Mat u L R) (k : Nat) (a b : State u L R) :
    State.dot a (iterM hL H k b) = State.dot (iterM hL H k a) b := by
  induction k generalizing a b with
  | zero => rfl
  | succ m ih =>
    simp only [iterM]
    rw [applyM_sym_general, ih]
    have hcomm : iterM hL H m (applyM hL H a) = applyM hL H (iterM hL H m a) := by
      have h1 : iterM hL H (m + 1) a = iterM hL H m (iterM hL H 1 a) := iterM_add_steps hL H m 1 a
      exact h1.symm
    rw [hcomm]

theorem State.dot_eS {u L : Nat} (i : Fin u) (v : State u L R) :
    State.dot (eS i) v = v.s i := by
  unfold State.dot eS vecDot stdBasis vecZero
  have h1 : sumFin u (fun t => CRing.mul (if t = i then CRing.one else CRing.zero) (v.s t)) = v.s i := by
    rw [sumFin_congr u (g := fun t => if t = i then v.s t else CRing.zero)]
    · exact sumFin_ite_eq' u i v.s
    · intro t; by_cases h : t = i <;> simp [h, CRing.one_mul, CRing.zero_mul]
  have hz1 : sumFin u (fun t => CRing.mul (CRing.zero : R) (v.uVec t)) = CRing.zero := by
    rw [sumFin_congr u (g := fun _ => CRing.zero) (fun t => CRing.zero_mul _)]; exact sumFin_zero u
  have hz2 : sumFin L (fun t => CRing.mul (CRing.zero : R) (v.w t)) = CRing.zero := by
    rw [sumFin_congr L (g := fun _ => CRing.zero) (fun t => CRing.zero_mul _)]; exact sumFin_zero L
  rw [h1, CRing.zero_mul, CRing.add_zero, hz1, hz2, CRing.zero_add, CRing.add_zero]

theorem State.dot_eSLast {u L : Nat} (v : State u L R) :
    State.dot (eSLast (u := u) (L := L)) v = v.sLast := by
  unfold State.dot eSLast vecDot vecZero
  have hz1 : sumFin u (fun t => CRing.mul (CRing.zero : R) (v.s t)) = CRing.zero := by
    rw [sumFin_congr u (g := fun _ => CRing.zero) (fun t => CRing.zero_mul _)]; exact sumFin_zero u
  have hz2 : sumFin u (fun t => CRing.mul (CRing.zero : R) (v.uVec t)) = CRing.zero := by
    rw [sumFin_congr u (g := fun _ => CRing.zero) (fun t => CRing.zero_mul _)]; exact sumFin_zero u
  have hz3 : sumFin L (fun t => CRing.mul (CRing.zero : R) (v.w t)) = CRing.zero := by
    rw [sumFin_congr L (g := fun _ => CRing.zero) (fun t => CRing.zero_mul _)]; exact sumFin_zero L
  rw [hz1, hz2, hz3, CRing.one_mul, CRing.zero_add, CRing.zero_add, CRing.add_zero]

/-- Boundary reading blocks `(L_k, m_k, alpha_k)` of `R_k = P M(H)^k P^T`. -/
def L_block {u L : Nat} (hL : 0 < L) (H : Mat u L R) (k : Nat) : Mat u u R :=
  fun i j => (iterM hL H k (eS j)).s i

def m_vec {u L : Nat} (hL : 0 < L) (H : Mat u L R) (k : Nat) : Vec u R :=
  fun i => (iterM hL H k eSLast).s i

def alpha_val {u L : Nat} (hL : 0 < L) (H : Mat u L R) (k : Nat) : R :=
  (iterM hL H k eSLast).sLast

def obsBlock {u L : Nat} (hL : 0 < L) (H : Mat u L R) (k : Nat) : Mat u u R × Vec u R × R :=
  (L_block hL H k, m_vec hL H k, alpha_val hL H k)

-- Explicit first 3 powers of M(H) on eS j
theorem matVec_zero {m n : Nat} (A : Mat m n R) : matVec A (vecZero n) = vecZero m := by
  funext i; unfold matVec vecZero
  rw [sumFin_congr n (g := fun _ => CRing.zero) (fun j => CRing.mul_zero _)]; exact sumFin_zero n

theorem vecAdd_zero_left {n : Nat} (v : Vec n R) : vecAdd (vecZero n) v = v := by
  funext i; exact CRing.zero_add (v i)

theorem vecAdd_zero_right {n : Nat} (v : Vec n R) : vecAdd v (vecZero n) = v := by
  funext i; exact CRing.add_zero (v i)

theorem iterM_1_eS {u L : Nat} (hL : 0 < L) (H : Mat u L R) (j : Fin u) :
    iterM hL H 1 (eS j) = eU j := by
  simp only [iterM, applyM, eS, eU, matVec_zero, vecAdd_zero_right, vecZero]
  congr 1
  funext t
  simp only [vecZero, ite_self]

theorem iterM_2_eS {u L : Nat} (hL : 0 < L) (H : Mat u L R) (j : Fin u) :
    iterM hL H 2 (eS j) = ⟨stdBasis u j, CRing.zero, vecZero u, matCol (matTrans H) j⟩ := by
  have h1 : iterM hL H 2 (eS j) = applyM hL H (eU j) := by
    simp only [iterM]; rw [← iterM_1_eS hL H j]; rfl
  rw [h1]
  simp only [applyM, eU, matVec_zero, vecAdd_zero_right, matVec_stdBasis, vecZero]
  congr 1
  funext t
  simp only [vecAdd, ite_self, CRing.zero_add]

theorem iterM_3_eS {u L : Nat} (hL : 0 < L) (H : Mat u L R) (j : Fin u) :
    iterM hL H 3 (eS j) =
      ⟨vecZero u, H j ⟨0, hL⟩,
       vecAdd (stdBasis u j) (matCol (matMul H (matTrans H)) j),
       matCol (matMul (pathAdj L) (matTrans H)) j⟩ := by
  have h2 : iterM hL H 3 (eS j) = applyM hL H (iterM hL H 2 (eS j)) := rfl
  rw [h2, iterM_2_eS]
  simp only [applyM, matCol_mul]
  congr 1
  funext t
  simp only [vecAdd, matVec_zero, vecZero, ite_self, CRing.zero_add]

theorem L_block_eq_dot {u L : Nat} (hL : 0 < L) (H : Mat u L R) (r s : Nat) (i j : Fin u) :
    L_block hL H (r + s) i j = State.dot (iterM hL H r (eS i)) (iterM hL H s (eS j)) := by
  unfold L_block
  rw [← State.dot_eS, iterM_add_steps, iterM_sym_step]

/-- Exact universal `L_4` moment identity: `L_4 = I_u + H H^T` for all `u, L >= 1`. -/
theorem L4_eq {u L : Nat} (hL : 0 < L) (H : Mat u L R) :
    L_block hL H 4 = matAdd (matId u) (matMul H (matTrans H)) := by
  funext i j
  have h4 : (4 : Nat) = 2 + 2 := rfl
  rw [h4, L_block_eq_dot, iterM_2_eS, iterM_2_eS]
  unfold State.dot matAdd matId matMul matTrans matCol vecDot stdBasis vecZero
  have hd1 : sumFin u (fun t => CRing.mul (if t = i then (CRing.one : R) else CRing.zero)
                                           (if t = j then CRing.one else CRing.zero)) =
             if i = j then CRing.one else CRing.zero := by
    rw [sumFin_congr u (g := fun t => if t = i then (if t = j then (CRing.one : R) else CRing.zero) else CRing.zero)]
    · exact sumFin_ite_eq' u i (fun t => if t = j then (CRing.one : R) else CRing.zero)
    · intro t; by_cases h : t = i <;> simp [h, CRing.one_mul, CRing.zero_mul]
  have hz : sumFin u (fun _ => CRing.mul (CRing.zero : R) CRing.zero) = CRing.zero := by
    rw [sumFin_congr u (g := fun _ => (CRing.zero : R)) (fun _ => CRing.zero_mul _)]; exact sumFin_zero u
  rw [hd1, CRing.zero_mul, CRing.add_zero, hz, CRing.zero_add]

/-- Exact universal `L_5` moment identity: `L_5 = H T_L H^T` for all `u, L >= 1`. -/
theorem L5_eq {u L : Nat} (hL : 0 < L) (H : Mat u L R) :
    L_block hL H 5 = matMul H (matMul (pathAdj L) (matTrans H)) := by
  funext i j
  have h5 : (5 : Nat) = 2 + 3 := rfl
  rw [h5, L_block_eq_dot, iterM_2_eS, iterM_3_eS]
  unfold State.dot
  have hz1 : vecDot (stdBasis (R := R) u i) (vecZero u) = CRing.zero := by
    unfold vecDot vecZero; rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.mul_zero _)]; exact sumFin_zero u
  have hz2 : vecDot (vecZero u) (vecAdd (stdBasis (R := R) u j) (matCol (matMul H (matTrans H)) j)) = CRing.zero := by
    unfold vecDot vecZero; rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]; exact sumFin_zero u
  rw [hz1, CRing.zero_mul, CRing.zero_add, hz2, CRing.zero_add, CRing.zero_add]
  unfold vecDot matCol matMul matTrans
  rfl

/-- Exact universal `L_6` moment identity: `L_6 = L_4^2 + h_1 h_1^T + (H T_L)(H T_L)^T` for all `u, L >= 1`. -/
theorem L6_eq {u L : Nat} (hL : 0 < L) (H : Mat u L R) :
    L_block hL H 6 =
      matAdd (matAdd (matMul (L_block hL H 4) (L_block hL H 4))
                     (outer (matCol H ⟨0, hL⟩) (matCol H ⟨0, hL⟩)))
             (matMul (matMul H (pathAdj L)) (matTrans (matMul H (pathAdj L)))) := by
  funext i j
  have h6 : (6 : Nat) = 3 + 3 := rfl
  rw [h6, L_block_eq_dot, iterM_3_eS, iterM_3_eS, L4_eq]
  unfold State.dot
  have hz1 : vecDot (vecZero (R := R) u) (vecZero u) = CRing.zero := by
    unfold vecDot vecZero; rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]; exact sumFin_zero u
  rw [hz1, CRing.zero_add]
  -- Now LHS = H i 0 * H j 0 + (vecDot (col i of L4) (col j of L4) + vecDot (col i of T H^T) (col j of T H^T))
  have hL4_col : ∀ k : Fin u,
      vecAdd (stdBasis (R := R) u k) (matCol (matMul H (matTrans H)) k) =
      matCol (matAdd (matId u) (matMul H (matTrans H))) k := by
    intro k; funext t; unfold vecAdd stdBasis matCol matAdd matId
    by_cases h : t = k
    · subst h; simp
    · simp [h]
  have hL4_sym : matTrans (matAdd (matId (R := R) u) (matMul H (matTrans H))) =
                 matAdd (matId u) (matMul H (matTrans H)) := by
    funext a b; unfold matTrans matAdd matId matMul
    congr 1
    · by_cases h : b = a
      · subst h; simp
      · have h' : a ≠ b := fun hc => h hc.symm
        simp only [h, h', ite_false]
    · exact sumFin_congr L (fun t => CRing.mul_comm (H b t) (H a t))
  have hL4_dot :
      vecDot (vecAdd (stdBasis (R := R) u i) (matCol (matMul H (matTrans H)) i))
             (vecAdd (stdBasis (R := R) u j) (matCol (matMul H (matTrans H)) j)) =
      matMul (matAdd (matId u) (matMul H (matTrans H)))
             (matAdd (matId u) (matMul H (matTrans H))) i j := by
    rw [hL4_col i, hL4_col j]
    change sumFin u (fun t => CRing.mul (matAdd (matId u) (matMul H (matTrans H)) t i)
                                         (matAdd (matId u) (matMul H (matTrans H)) t j)) =
           sumFin u (fun t => CRing.mul (matAdd (matId u) (matMul H (matTrans H)) i t)
                                         (matAdd (matId u) (matMul H (matTrans H)) t j))
    refine sumFin_congr u (fun t => ?_)
    have hsym_it : matAdd (matId (R := R) u) (matMul H (matTrans H)) t i =
                   matAdd (matId u) (matMul H (matTrans H)) i t :=
      congrFun (congrFun hL4_sym i) t
    rw [hsym_it]
  have hHT_dot :
      vecDot (matCol (matMul (pathAdj L) (matTrans H)) i)
             (matCol (matMul (pathAdj L) (matTrans H)) j) =
      matMul (matMul H (pathAdj L)) (matTrans (matMul H (pathAdj L))) i j := by
    unfold vecDot matCol matMul matTrans
    refine sumFin_congr L (fun t => ?_)
    have hs1 : sumFin L (fun r => CRing.mul (pathAdj (R := R) L t r) (H i r)) =
               sumFin L (fun r => CRing.mul (H i r) (pathAdj L r t)) := by
      refine sumFin_congr L (fun r => ?_)
      have hp : pathAdj (R := R) L t r = pathAdj L r t := congrFun (congrFun (pathAdj_sym L) r) t
      rw [hp, CRing.mul_comm]
    have hs2 : sumFin L (fun r => CRing.mul (pathAdj (R := R) L t r) (H j r)) =
               sumFin L (fun r => CRing.mul (H j r) (pathAdj L r t)) := by
      refine sumFin_congr L (fun r => ?_)
      have hp : pathAdj (R := R) L t r = pathAdj L r t := congrFun (congrFun (pathAdj_sym L) r) t
      rw [hp, CRing.mul_comm]
    rw [hs1, hs2]
  rw [hL4_dot, hHT_dot]
  unfold matAdd outer matCol
  rw [← CRing.add_assoc, CRing.add_comm (CRing.mul (H i ⟨0, hL⟩) (H j ⟨0, hL⟩))]

-- ============================================================================
-- PART 3B: Unconditional Krylov Prefix Peeling for ALL (u, L >= 1)
-- ============================================================================

/-- Basis action of `M(H)` on `eSLast` and `eW j`:
    `M eSLast = eW 0`, and `M (eW j) = (if j=0 then eSLast else eW(j-1)) + (if j+1<L then eW(j+1) else 0) + sum_i H_{ij} eU_i`. -/
theorem applyM_eSLast {u L : Nat} (hL : 0 < L) (H : Mat u L R) :
    applyM hL H eSLast = eW ⟨0, hL⟩ := by
  simp only [applyM, eSLast, eW, matVec_zero, vecAdd_zero_right, vecZero]
  congr 1
  funext j
  simp only [stdBasis]
  by_cases hj : j.val = 0
  · have hjeq : j = ⟨0, hL⟩ := Fin.ext hj; simp [hjeq]
  · have hjne : j ≠ ⟨0, hL⟩ := fun hc => hj (congrArg Fin.val hc); simp [hj, hjne]

/-- Exact reading-extraction formula: `H i j = <eS i, M^2 (eW j)>`. -/
theorem col_eq_dot_M2_eW {u L : Nat} (hL : 0 < L) (H : Mat u L R) (i : Fin u) (j : Fin L) :
    H i j = State.dot (eS i) (iterM hL H 2 (eW j)) := by
  rw [iterM_sym_step, iterM_2_eS]
  unfold State.dot eW vecDot vecZero stdBasis matCol matTrans
  have hz1 : sumFin u (fun t => CRing.mul (if t = i then CRing.one else CRing.zero) (CRing.zero : R)) = CRing.zero := by
    rw [sumFin_congr u (g := fun _ => (CRing.zero : R)) (fun _ => CRing.mul_zero _)]; exact sumFin_zero u
  have hz2 : sumFin u (fun _ => CRing.mul (CRing.zero : R) CRing.zero) = CRing.zero := by
    rw [sumFin_congr u (g := fun _ => (CRing.zero : R)) (fun _ => CRing.zero_mul _)]; exact sumFin_zero u
  have hw : sumFin L (fun t => CRing.mul (H i t) (if t = j then CRing.one else CRing.zero)) = H i j :=
    sumFin_mul_delta L j (fun t => H i t)
  rw [hz1, CRing.zero_mul, CRing.zero_add, hz2, CRing.zero_add, CRing.zero_add, hw]

/-- Exact sum over `Fin u` of states. -/
def stateSum {u L : Nat} : (n : Nat) → (Fin n → State u L R) → State u L R
  | 0, _ => State.zero u L
  | n + 1, f => State.add (stateSum n (fun i => f i.castSucc)) (f (Fin.last n))

theorem stateSum_s {u L n : Nat} (f : Fin n → State u L R) (i : Fin u) :
    (stateSum n f).s i = sumFin n (fun k => (f k).s i) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [stateSum, State.add, vecAdd, sumFin, ih]

theorem stateSum_sLast {u L n : Nat} (f : Fin n → State u L R) :
    (stateSum n f).sLast = sumFin n (fun k => (f k).sLast) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [stateSum, State.add, sumFin, ih]

theorem stateSum_uVec {u L n : Nat} (f : Fin n → State u L R) (i : Fin u) :
    (stateSum n f).uVec i = sumFin n (fun k => (f k).uVec i) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [stateSum, State.add, vecAdd, sumFin, ih]

theorem stateSum_w {u L n : Nat} (f : Fin n → State u L R) (j : Fin L) :
    (stateSum n f).w j = sumFin n (fun k => (f k).w j) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [stateSum, State.add, vecAdd, sumFin, ih]

theorem applyM_eW_succ {u L : Nat} (hL : 0 < L) (H : Mat u L R) (j : Nat) (hj1 : j + 1 < L) :
    let wPrev : State u L R := if _h0 : j = 0 then eSLast else eW ⟨j - 1, by omega⟩
    eW ⟨j + 1, hj1⟩ =
      State.sub (State.sub (applyM hL H (eW ⟨j, by omega⟩)) wPrev)
                (stateSum u (fun i => State.scale (H i ⟨j, by omega⟩) (eU i))) := by
  intro wPrev
  have hj : j < L := by omega
  -- Check equality field-by-field!
  cases h : applyM hL H (eW ⟨j, hj⟩) with | mk s0 sl0 u0 w0 =>
  have hs0 : s0 = vecZero u := by
    have := congrArg State.s h; simpa [applyM, eW] using this.symm
  have hsl0 : sl0 = (if j = 0 then CRing.one else CRing.zero) := by
    have := congrArg State.sLast h
    simp only [applyM, eW, stdBasis] at this
    rw [← this]
    by_cases h0 : j = 0
    · have : (⟨0, hL⟩ : Fin L) = ⟨j, hj⟩ := Fin.ext h0.symm; simp [h0, this]
    · have : (⟨0, hL⟩ : Fin L) ≠ ⟨j, hj⟩ := fun hc => h0 (congrArg Fin.val hc).symm; simp [h0, this]
  have hu0 : u0 = matCol H ⟨j, hj⟩ := by
    have := congrArg State.uVec h
    simpa [applyM, eW, vecAdd_zero_left, matVec_stdBasis] using this.symm
  have hw0 : w0 = matCol (pathAdj L) ⟨j, hj⟩ := by
    have := congrArg State.w h
    simp only [applyM, eW, matVec_zero, matVec_stdBasis] at this
    rw [← this]; funext t; simp only [vecAdd, vecZero, ite_self, CRing.zero_add]
  -- Simplify stateSum u (fun i => scale (H i j) (eU i))
  have hsum_s : (stateSum u (fun i => State.scale (H i ⟨j, hj⟩) (eU (L := L) i))).s = vecZero u := by
    funext i; rw [stateSum_s]
    simp only [State.scale, eU, vecScale, vecZero]
    rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.mul_zero _)]; exact sumFin_zero u
  have hsum_sl : (stateSum u (fun i => State.scale (H i ⟨j, hj⟩) (eU (L := L) i))).sLast = CRing.zero := by
    rw [stateSum_sLast]; simp only [State.scale, eU]
    rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.mul_zero _)]; exact sumFin_zero u
  have hsum_u : (stateSum u (fun i => State.scale (H i ⟨j, hj⟩) (eU (L := L) i))).uVec = matCol H ⟨j, hj⟩ := by
    funext i; rw [stateSum_uVec]; simp only [State.scale, eU, vecScale, stdBasis, matCol]
    rw [sumFin_congr u (g := fun k => CRing.mul (H k ⟨j, hj⟩) (if k = i then CRing.one else CRing.zero))]
    · exact sumFin_mul_delta u i (fun k => H k ⟨j, hj⟩)
    · intro k; by_cases hki : i = k
      · subst hki; simp
      · have hne : k ≠ i := fun hc => hki hc.symm; simp [hki, hne]
  have hsum_w : (stateSum u (fun i => State.scale (H i ⟨j, hj⟩) (eU (L := L) i))).w = vecZero L := by
    funext t; rw [stateSum_w]; simp only [State.scale, eU, vecScale, vecZero]
    rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.mul_zero _)]; exact sumFin_zero u
  -- Now compare all 4 fields of State
  have hwp_s : wPrev.s = vecZero u := by
    dsimp only [wPrev]; split <;> rfl
  have hwp_sl : wPrev.sLast = (if j = 0 then CRing.one else CRing.zero) := by
    dsimp only [wPrev]; split <;> simp_all [eSLast, eW]
  have hwp_u : wPrev.uVec = vecZero u := by
    dsimp only [wPrev]; split <;> rfl
  have hwp_w : ∀ t : Fin L, wPrev.w t = (if j = 0 then CRing.zero else if t.val + 1 = j then CRing.one else CRing.zero) := by
    intro t; dsimp only [wPrev]
    split
    · simp [eSLast, vecZero]
    · next h0 =>
      simp only [eW, stdBasis]
      by_cases ht : t.val + 1 = j
      · have htv : t.val = j - 1 := by omega
        have heq : t = ⟨j - 1, by omega⟩ := Fin.ext htv
        rw [ite_T heq, ite_T ht]
      · have hne : t ≠ ⟨j - 1, by omega⟩ := fun hc => ht (by have hv : t.val = j - 1 := congrArg Fin.val hc; omega)
        rw [ite_F hne, ite_F ht]
  simp only [State.sub, eW, hs0, hsl0, hu0, hw0, hsum_s, hsum_sl, hsum_u, hsum_w, hwp_s, hwp_sl, hwp_u, State.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; simp only [vecSub, vecZero, CRing.sub_zero]
  · simp only [CRing.sub_self]
  · funext i; simp only [vecSub, vecZero, CRing.sub_zero, CRing.sub_self]
  · funext t
    simp only [vecSub, vecZero, CRing.sub_zero, stdBasis, matCol, pathAdj, hwp_w t]
    by_cases h0 : j = 0
    · subst h0
      simp only [ite_true, CRing.sub_zero]
      by_cases ht : t.val = 1
      · have heq : t = ⟨1, hj1⟩ := Fin.ext ht
        have hor : t.val + 1 = 0 ∨ 0 + 1 = t.val := Or.inr (by omega)
        rw [ite_T heq, ite_T hor]
      · have hne : t ≠ ⟨1, hj1⟩ := fun hc => ht (congrArg Fin.val hc)
        have hnor : ¬ (t.val + 1 = 0 ∨ 0 + 1 = t.val) := by omega
        rw [ite_F hne, ite_F hnor]
    · simp only [h0, ite_false]
      by_cases htp : t.val = j + 1
      · have heq : t = ⟨j + 1, hj1⟩ := Fin.ext htp
        have hnt : ¬ (t.val + 1 = j) := by omega
        have hor : t.val + 1 = j ∨ j + 1 = t.val := Or.inr htp.symm
        rw [ite_T heq, ite_T hor, ite_F hnt, CRing.sub_zero]
      · have hne : t ≠ ⟨j + 1, hj1⟩ := fun hc => htp (congrArg Fin.val hc)
        by_cases htm : t.val + 1 = j
        · have hor : t.val + 1 = j ∨ j + 1 = t.val := Or.inl htm
          rw [ite_F hne, ite_T hor, ite_T htm, CRing.sub_self]
        · have hnor : ¬ (t.val + 1 = j ∨ j + 1 = t.val) := by omega
          rw [ite_F hne, ite_F hnor, ite_F htm, CRing.sub_zero]

/-- A Krylov polynomial term `(deg, port, coeff)` represents `coeff * M^deg (e_{port})`,
    where `port = none` is `eSLast` and `port = some i` is `eS i`. -/
abbrev KTerm (u : Nat) (R : Type) := Nat × Option (Fin u) × R
abbrev KPoly (u : Nat) (R : Type) := List (KTerm u R)

def evalKTerm {u L : Nat} (hL : 0 < L) (H : Mat u L R) (t : KTerm u R) : State u L R :=
  match t with
  | (d, none, c) => State.scale c (iterM hL H d eSLast)
  | (d, some i, c) => State.scale c (iterM hL H d (eS i))

def evalKPoly {u L : Nat} (hL : 0 < L) (H : Mat u L R) : KPoly u R → State u L R
  | [] => State.zero u L
  | t :: rest => State.add (evalKTerm hL H t) (evalKPoly hL H rest)

def kPolyShift {u : Nat} (p : KPoly u R) : KPoly u R :=
  p.map (fun (d, port, c) => (d + 1, port, c))

def kPolyNeg {u : Nat} (p : KPoly u R) : KPoly u R :=
  p.map (fun (d, port, c) => (d, port, CRing.neg c))

def kPolyMaxDeg {u : Nat} : KPoly u R → Nat
  | [] => 0
  | (d, _, _) :: rest => max d (kPolyMaxDeg rest)

/-- Evaluate `<eS i, M^2 (evalKPoly H p)>` PURELY from boundary readings `obs = obsBlock H`! -/
def evalObsDot {u : Nat} (obs : Nat → Mat u u R × Vec u R × R) (i : Fin u) : KPoly u R → R
  | [] => CRing.zero
  | (d, none, c) :: rest =>
      CRing.add (CRing.mul c ((obs (d + 2)).2.1 i)) (evalObsDot obs i rest)
  | (d, some j, c) :: rest =>
      CRing.add (CRing.mul c ((obs (d + 2)).1 i j)) (evalObsDot obs i rest)

theorem State.dot_add_right {u L : Nat} (a b c : State u L R) :
    State.dot a (State.add b c) = CRing.add (State.dot a b) (State.dot a c) := by
  unfold State.dot State.add
  rw [vecDot_add_right, vecDot_add_right, vecDot_add_right, CRing.left_distrib]
  rw [CRing.add_four_swap (vecDot a.s b.s) (vecDot a.s c.s) (CRing.mul a.sLast b.sLast) (CRing.mul a.sLast c.sLast)]
  rw [CRing.add_four_swap (vecDot a.uVec b.uVec) (vecDot a.uVec c.uVec) (vecDot a.w b.w) (vecDot a.w c.w)]
  rw [CRing.add_four_swap]

theorem State.dot_scale_right {u L : Nat} (c : R) (a b : State u L R) :
    State.dot a (State.scale c b) = CRing.mul c (State.dot a b) := by
  unfold State.dot State.scale
  rw [vecDot_scale_right, vecDot_scale_right, vecDot_scale_right,
      CRing.left_distrib, CRing.left_distrib, CRing.left_distrib]
  congr 1; congr 1
  rw [CRing.mul_comm a.sLast, CRing.mul_assoc, CRing.mul_comm b.sLast]

theorem State.dot_zero_right {u L : Nat} (a : State u L R) :
    State.dot a (State.zero u L) = CRing.zero := by
  unfold State.dot State.zero vecDot vecZero
  have hz1 : sumFin u (fun t => CRing.mul (a.s t) CRing.zero) = CRing.zero := by
    rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.mul_zero _)]; exact sumFin_zero u
  have hz2 : sumFin u (fun t => CRing.mul (a.uVec t) CRing.zero) = CRing.zero := by
    rw [sumFin_congr u (g := fun _ => CRing.zero) (fun _ => CRing.mul_zero _)]; exact sumFin_zero u
  have hz3 : sumFin L (fun t => CRing.mul (a.w t) CRing.zero) = CRing.zero := by
    rw [sumFin_congr L (g := fun _ => CRing.zero) (fun _ => CRing.mul_zero _)]; exact sumFin_zero L
  rw [hz1, hz2, hz3, CRing.mul_zero, CRing.zero_add, CRing.zero_add]

theorem evalObsDot_eq_dot_M2 {u L : Nat} (hL : 0 < L) (H : Mat u L R) (i : Fin u) (p : KPoly u R) :
    evalObsDot (obsBlock hL H) i p = State.dot (eS i) (iterM hL H 2 (evalKPoly hL H p)) := by
  induction p with
  | nil =>
    simp only [evalObsDot, evalKPoly]
    have h0 : iterM hL H 2 (State.zero (R := R) u L) = State.zero u L := by
      have hm0 : applyM hL H (State.zero (R := R) u L) = State.zero u L := by
        unfold applyM State.zero
        simp only [matVec_zero, vecAdd_zero_left, vecZero, State.mk.injEq, true_and]
        funext j; simp only [vecAdd, vecZero, ite_self, CRing.zero_add]
      simp only [iterM, hm0]
    rw [h0, State.dot_zero_right]
  | cons hd tl ih =>
    rcases hd with ⟨d, port, c⟩
    have h2tl : applyM hL H (applyM hL H (evalKPoly hL H tl)) = iterM hL H 2 (evalKPoly hL H tl) := rfl
    simp only [evalKPoly, iterM, applyM_add, State.dot_add_right]
    rw [h2tl, ← ih]
    cases port with
    | none =>
      simp only [evalObsDot, evalKTerm, applyM_scale, State.dot_scale_right, State.dot_eS, obsBlock, m_vec]
      have h2 : applyM hL H (applyM hL H (iterM hL H d eSLast)) = iterM hL H (d + 2) eSLast := rfl
      rw [h2]
    | some j =>
      simp only [evalObsDot, evalKTerm, applyM_scale, State.dot_scale_right, State.dot_eS, obsBlock, L_block]
      have h2 : applyM hL H (applyM hL H (iterM hL H d (eS j))) = iterM hL H (d + 2) (eS j) := rfl
      rw [h2]

theorem evalObsDot_congr {u : Nat} (obs1 obs2 : Nat → Mat u u R × Vec u R × R)
    (i : Fin u) (p : KPoly u R) (K : Nat)
    (hdeg : kPolyMaxDeg p + 2 ≤ K)
    (hobs : ∀ k, k ≤ K → obs1 k = obs2 k) :
    evalObsDot obs1 i p = evalObsDot obs2 i p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨d, port, c⟩
    simp only [kPolyMaxDeg] at hdeg
    have hdK : d + 2 ≤ K := by omega
    have htlK : kPolyMaxDeg tl + 2 ≤ K := by omega
    have heq := hobs (d + 2) hdK
    cases port with
    | none => simp only [evalObsDot, heq, ih htlK]
    | some j => simp only [evalObsDot, heq, ih htlK]

theorem evalKPoly_append {u L : Nat} (hL : 0 < L) (H : Mat u L R) (p q : KPoly u R) :
    evalKPoly hL H (p ++ q) = State.add (evalKPoly hL H p) (evalKPoly hL H q) := by
  induction p with
  | nil =>
    simp only [List.nil_append, evalKPoly, State.add, State.zero, vecAdd_zero_left, CRing.zero_add]
  | cons hd tl ih =>
    simp only [List.cons_append, evalKPoly, ih]
    unfold State.add
    simp only [State.mk.injEq]
    exact ⟨funext (fun _ => (CRing.add_assoc _ _ _).symm), (CRing.add_assoc _ _ _).symm,
           funext (fun _ => (CRing.add_assoc _ _ _).symm), funext (fun _ => (CRing.add_assoc _ _ _).symm)⟩

theorem evalKPoly_shift {u L : Nat} (hL : 0 < L) (H : Mat u L R) (p : KPoly u R) :
    evalKPoly hL H (kPolyShift p) = applyM hL H (evalKPoly hL H p) := by
  induction p with
  | nil =>
    simp only [kPolyShift, List.map_nil, evalKPoly]
    unfold applyM State.zero
    simp only [matVec_zero, vecAdd_zero_left, vecZero, State.mk.injEq, true_and]
    funext j; simp only [vecAdd, vecZero, ite_self, CRing.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨d, port, c⟩
    simp only [kPolyShift, List.map_cons, evalKPoly, applyM_add]
    rw [← ih]
    congr 1
    cases port with
    | none => simp only [evalKTerm, applyM_scale, iterM]
    | some j => simp only [evalKTerm, applyM_scale, iterM]

theorem evalKPoly_neg {u L : Nat} (hL : 0 < L) (H : Mat u L R) (q : State u L R) (p : KPoly u R) :
    State.add q (evalKPoly hL H (kPolyNeg p)) =
    State.sub q (evalKPoly hL H p) := by
  have hneg : ∀ s : KPoly u R,
      (evalKPoly hL H (kPolyNeg s)).s = vecNeg (evalKPoly hL H s).s ∧
      (evalKPoly hL H (kPolyNeg s)).sLast = CRing.neg (evalKPoly hL H s).sLast ∧
      (evalKPoly hL H (kPolyNeg s)).uVec = vecNeg (evalKPoly hL H s).uVec ∧
      (evalKPoly hL H (kPolyNeg s)).w = vecNeg (evalKPoly hL H s).w := by
    intro s
    induction s with
    | nil =>
      refine ⟨funext (fun _ => CRing.neg_zero.symm), CRing.neg_zero.symm,
              funext (fun _ => CRing.neg_zero.symm), funext (fun _ => CRing.neg_zero.symm)⟩
    | cons hd tl ih =>
      rcases hd with ⟨d, port, c⟩
      rcases ih with ⟨hs, hsl, hu, hw⟩
      have hterm : (evalKTerm hL H (d, port, CRing.neg c)).s = vecNeg (evalKTerm hL H (d, port, c)).s ∧
                   (evalKTerm hL H (d, port, CRing.neg c)).sLast = CRing.neg (evalKTerm hL H (d, port, c)).sLast ∧
                   (evalKTerm hL H (d, port, CRing.neg c)).uVec = vecNeg (evalKTerm hL H (d, port, c)).uVec ∧
                   (evalKTerm hL H (d, port, CRing.neg c)).w = vecNeg (evalKTerm hL H (d, port, c)).w := by
        cases port <;>
        exact ⟨funext (fun _ => CRing.neg_mul _ _), CRing.neg_mul _ _,
               funext (fun _ => CRing.neg_mul _ _), funext (fun _ => CRing.neg_mul _ _)⟩
      have hcons : kPolyNeg ((d, port, c) :: tl) = (d, port, CRing.neg c) :: kPolyNeg tl := rfl
      rw [hcons]
      simp only [evalKPoly, State.add]
      refine ⟨funext (fun i => by simp only [vecAdd, vecNeg, congrFun hterm.1 i, congrFun hs i, CRing.neg_add]),
              by simp only [hterm.2.1, hsl, CRing.neg_add],
              funext (fun i => by simp only [vecAdd, vecNeg, congrFun hterm.2.2.1 i, congrFun hu i, CRing.neg_add]),
              funext (fun i => by simp only [vecAdd, vecNeg, congrFun hterm.2.2.2 i, congrFun hw i, CRing.neg_add])⟩
  rcases hneg p with ⟨hs, hsl, hu, hw⟩
  unfold State.add State.sub
  simp only [hs, hsl, hu, hw, State.mk.injEq]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Convert a vector `h : Fin u → R` into the Krylov polynomial `- sum_i h_i * M (eS i)`. -/
def kPolyNegU {u : Nat} (h : Vec u R) : (n : Nat) → (Fin n → Fin u) → KPoly u R
  | 0, _ => []
  | n + 1, f => (1, some (f (Fin.last n)), CRing.neg (h (f (Fin.last n)))) :: kPolyNegU h n (fun i => f i.castSucc)

/-- Purely reading-driven Krylov peeling polynomial sequence `peelPoly obs k` (represents `w_k`),
    using ONLY `obs`: `peelPoly obs 0 = [(0, none, 1)]`, `peelPoly obs 1 = [(1, none, 1)]`. -/
def peelPoly {u : Nat} (obs : Nat → Mat u u R × Vec u R × R) : Nat → KPoly u R
  | 0 => [(0, none, CRing.one)]
  | 1 => [(1, none, CRing.one)]
  | k + 2 =>
      let prev := peelPoly obs (k + 1)
      let prev2 := peelPoly obs k
      let hj : Vec u R := fun i => evalObsDot obs i prev
      kPolyShift prev ++ kPolyNeg prev2 ++ kPolyNegU hj u id

def peelCol {u : Nat} (obs : Nat → Mat u u R × Vec u R × R) (j : Nat) : Vec u R :=
  fun i => evalObsDot obs i (peelPoly obs (j + 1))

omit [CRing R] in
theorem kPolyMaxDeg_append {u : Nat} (p q : KPoly u R) :
    kPolyMaxDeg (p ++ q) = max (kPolyMaxDeg p) (kPolyMaxDeg q) := by
  induction p with
  | nil => simp [kPolyMaxDeg]
  | cons hd tl ih => rcases hd with ⟨d, port, c⟩; simp only [List.cons_append, kPolyMaxDeg, ih, Nat.max_assoc]

omit [CRing R] in
theorem kPolyMaxDeg_shift {u : Nat} (p : KPoly u R) :
    kPolyMaxDeg (kPolyShift p) ≤ kPolyMaxDeg p + 1 := by
  induction p with
  | nil => simp [kPolyShift, kPolyMaxDeg]
  | cons hd tl ih =>
    rcases hd with ⟨d, port, c⟩
    change max (d + 1) (kPolyMaxDeg (kPolyShift tl)) ≤ max d (kPolyMaxDeg tl) + 1
    omega

theorem kPolyMaxDeg_neg {u : Nat} (p : KPoly u R) :
    kPolyMaxDeg (kPolyNeg p) = kPolyMaxDeg p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨d, port, c⟩
    change max d (kPolyMaxDeg (kPolyNeg tl)) = max d (kPolyMaxDeg tl)
    rw [ih]

theorem kPolyMaxDeg_negU {u : Nat} (h : Vec u R) (n : Nat) (f : Fin n → Fin u) :
    kPolyMaxDeg (kPolyNegU h n f) ≤ 1 := by
  induction n with
  | zero => simp [kPolyNegU, kPolyMaxDeg]
  | succ k ih => simp only [kPolyNegU, kPolyMaxDeg]; have := ih (fun i => f i.castSucc); omega

theorem peelPoly_maxDeg {u : Nat} (obs : Nat → Mat u u R × Vec u R × R) (k : Nat) :
    kPolyMaxDeg (peelPoly obs k) ≤ k := by
  match k with
  | 0 => simp [peelPoly, kPolyMaxDeg]
  | 1 => simp [peelPoly, kPolyMaxDeg]
  | r + 2 =>
    have h1 := peelPoly_maxDeg obs (r + 1)
    have h2 := peelPoly_maxDeg obs r
    simp only [peelPoly, kPolyMaxDeg_append, kPolyMaxDeg_neg]
    have hs := kPolyMaxDeg_shift (peelPoly obs (r + 1))
    have hu := kPolyMaxDeg_negU (fun i => evalObsDot obs i (peelPoly obs (r + 1))) u id
    omega

theorem evalKPoly_negU {u L : Nat} (hL : 0 < L) (H : Mat u L R) (q : State u L R)
    (h : Vec u R) (n : Nat) (f : Fin n → Fin u) :
    State.add q (evalKPoly hL H (kPolyNegU h n f)) =
    State.sub q (stateSum n (fun k => State.scale (h (f k)) (eU (R := R) (L := L) (f k)))) := by
  induction n generalizing q with
  | zero =>
    simp only [kPolyNegU, evalKPoly, stateSum, State.add, State.sub, State.zero, vecAdd_zero_right, CRing.add_zero, CRing.sub_zero]
    congr 1 <;> (funext _; exact (CRing.sub_zero _).symm)
  | succ k ih =>
    simp only [kPolyNegU, evalKPoly, stateSum]
    have hterm : evalKTerm hL H (1, some (f (Fin.last k)), CRing.neg (h (f (Fin.last k)))) =
                 State.scale (CRing.neg (h (f (Fin.last k)))) (eU (f (Fin.last k))) := by
      simp only [evalKTerm, iterM_1_eS]
    rw [hterm]
    -- Reassociate: q + (a + b) = (q + b) + a, then apply ih!
    have hreassoc : State.add q (State.add (State.scale (CRing.neg (h (f (Fin.last k)))) (eU (f (Fin.last k))))
                                            (evalKPoly hL H (kPolyNegU h k (fun i => f i.castSucc)))) =
                    State.add (State.add q (evalKPoly hL H (kPolyNegU h k (fun i => f i.castSucc))))
                              (State.scale (CRing.neg (h (f (Fin.last k)))) (eU (f (Fin.last k)))) := by
      unfold State.add; simp only [State.mk.injEq]
      refine ⟨funext (fun _ => by unfold vecAdd; rw [CRing.add_comm ((State.scale _ _).s _), ← CRing.add_assoc]),
              by rw [CRing.add_comm ((State.scale _ _).sLast), ← CRing.add_assoc],
              funext (fun _ => by unfold vecAdd; rw [CRing.add_comm ((State.scale _ _).uVec _), ← CRing.add_assoc]),
              funext (fun _ => by unfold vecAdd; rw [CRing.add_comm ((State.scale _ _).w _), ← CRing.add_assoc])⟩
    rw [hreassoc, ih]
    unfold State.add State.sub State.scale
    simp only [State.mk.injEq]
    refine ⟨funext (fun i => by simp only [vecAdd, vecSub, vecScale, CRing.sub, CRing.neg_mul, CRing.neg_add, CRing.add_assoc]),
            by simp only [CRing.sub, CRing.neg_mul, CRing.neg_add, CRing.add_assoc],
            funext (fun i => by simp only [vecAdd, vecSub, vecScale, CRing.sub, CRing.neg_mul, CRing.neg_add, CRing.add_assoc]),
            funext (fun i => by simp only [vecAdd, vecSub, vecScale, CRing.sub, CRing.neg_mul, CRing.neg_add, CRing.add_assoc])⟩

/-- Core Krylov peeling induction: for ALL `u, L >= 1` and every `j < L`,
    `evalKPoly H (peelPoly (obsBlock H) (j + 1)) = eW j`. -/
theorem evalKPoly_peelPoly_eq_eW {u L : Nat} (hL : 0 < L) (H : Mat u L R) :
    ∀ (k : Nat) (hk : k ≤ L),
      evalKPoly hL H (peelPoly (obsBlock hL H) k) =
      if h0 : k = 0 then eSLast else eW ⟨k - 1, by omega⟩
  | 0, _ => by
    simp only [peelPoly, evalKPoly, evalKTerm, iterM, dite_true]
    unfold State.add State.scale State.zero eSLast
    congr 1
    · funext _; simp [vecAdd, vecScale, vecZero, CRing.one_mul, CRing.add_zero]
    · simp [CRing.one_mul, CRing.add_zero]
    · funext _; simp [vecAdd, vecScale, vecZero, CRing.one_mul, CRing.add_zero]
    · funext _; simp [vecAdd, vecScale, vecZero, CRing.one_mul, CRing.add_zero]
  | 1, _ => by
    have hne : ¬ ((1 : Nat) = 0) := by omega
    simp only [peelPoly, evalKPoly, evalKTerm, iterM, applyM_eSLast, hne, dite_false]
    unfold State.add State.scale State.zero eW
    congr 1
    · funext _; simp [vecAdd, vecScale, vecZero, CRing.one_mul, CRing.add_zero]
    · simp [CRing.one_mul, CRing.add_zero]
    · funext _; simp [vecAdd, vecScale, vecZero, CRing.one_mul, CRing.add_zero]
    · funext _; simp [vecAdd, vecScale, vecZero, CRing.one_mul, CRing.add_zero]
  | r + 2, hk => by
    have ih1 := evalKPoly_peelPoly_eq_eW hL H (r + 1) (by omega)
    have ih0 := evalKPoly_peelPoly_eq_eW hL H r (by omega)
    have hne1 : ¬ (r + 1 = 0) := by omega
    have hne2 : ¬ (r + 2 = 0) := by omega
    simp only [hne1, dite_false, Nat.add_sub_cancel] at ih1
    simp only [hne2, dite_false]
    simp only [peelPoly, evalKPoly_append, evalKPoly_neg, evalKPoly_shift, evalKPoly_negU]
    have hhj : ∀ i : Fin u, evalObsDot (obsBlock hL H) i (peelPoly (obsBlock hL H) (r + 1)) =
               H i ⟨r, by omega⟩ := by
      intro i
      rw [evalObsDot_eq_dot_M2, ih1, ← col_eq_dot_M2_eW]
    have hsum_eq :
        stateSum u (fun k => State.scale (evalObsDot (obsBlock hL H) (id k) (peelPoly (obsBlock hL H) (r + 1))) (eU (R := R) (L := L) (id k))) =
        stateSum u (fun i => State.scale (H i ⟨r, by omega⟩) (eU (R := R) (L := L) i)) := by
      congr 1; funext k; simp only [id, hhj k]
    rw [hsum_eq, ih1, ih0]
    exact (applyM_eW_succ hL H r (by omega)).symm

/-- Exact Krylov peeling recovery of every column `j < L` from `obsBlock H`! -/
theorem peelCol_exact {u L : Nat} (hL : 0 < L) (H : Mat u L R) (j : Fin L) :
    peelCol (obsBlock hL H) j.val = matCol H j := by
  funext i
  unfold peelCol
  rw [evalObsDot_eq_dot_M2]
  have hew := evalKPoly_peelPoly_eq_eW hL H (j.val + 1) (by omega)
  have hne : ¬ (j.val + 1 = 0) := by omega
  simp only [hne, dite_false, Nat.add_sub_cancel] at hew
  rw [hew, ← col_eq_dot_M2_eW]
  rfl

/-- `peelPoly obs k` depends ONLY on `obs 0 .. obs (k + 1)`. -/
theorem peelPoly_congr {u : Nat} (obs1 obs2 : Nat → Mat u u R × Vec u R × R) :
    ∀ (k K : Nat), k + 1 ≤ K → (∀ m, m ≤ K → obs1 m = obs2 m) →
      peelPoly obs1 k = peelPoly obs2 k
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | r + 2, K, hk, hobs => by
    have hp1 := peelPoly_congr obs1 obs2 (r + 1) K (by omega) hobs
    have hp0 := peelPoly_congr obs1 obs2 r K (by omega) hobs
    simp only [peelPoly, hp1, hp0]
    have hdot : (fun i => evalObsDot obs1 i (peelPoly obs2 (r + 1))) =
                (fun i => evalObsDot obs2 i (peelPoly obs2 (r + 1))) := by
      funext i
      apply evalObsDot_congr obs1 obs2 i (peelPoly obs2 (r + 1)) K _ hobs
      have := peelPoly_maxDeg obs2 (r + 1); omega
    rw [hdot]

/-- Theorem (Prefix Uniqueness for ALL `u, L >= 1` and ANY commutative ring `R`):
    If `H1, H2` produce identical readings `obsBlock` through depth `p + 2`, then
    their first `p` columns are identically equal (`col H1 j = col H2 j` for all `j < p`). -/
theorem prefix_uniqueness_general {u L : Nat} (hL : 0 < L) (H1 H2 : Mat u L R) (p : Nat)
    (hobs : ∀ k, k ≤ p + 2 → obsBlock hL H1 k = obsBlock hL H2 k)
    (j : Fin L) (hj : j.val < p) :
    matCol H1 j = matCol H2 j := by
  rw [← peelCol_exact hL H1 j, ← peelCol_exact hL H2 j]
  funext i
  unfold peelCol
  have hp : peelPoly (obsBlock hL H1) (j.val + 1) = peelPoly (obsBlock hL H2) (j.val + 1) :=
    peelPoly_congr _ _ (j.val + 1) (p + 2) (by omega) hobs
  rw [hp]
  apply evalObsDot_congr _ _ i _ (p + 2) _ hobs
  have := peelPoly_maxDeg (obsBlock hL H2) (j.val + 1); omega

/-- Theorem (Unconditional Worst-Case Depth `K = L + 2` Recovery & Uniqueness for ALL `u, L >= 1`):
    Over ANY commutative ring `R`, `R_0 .. R_{L+2}` uniquely determines `H` in full via `peelCol`. -/
theorem worst_case_recovery_general {u L : Nat} (hL : 0 < L) (H1 H2 : Mat u L R)
    (hobs : ∀ k, k ≤ L + 2 → obsBlock hL H1 k = obsBlock hL H2 k) :
    H1 = H2 := by
  funext i j
  exact congrFun (prefix_uniqueness_general hL H1 H2 L hobs j j.isLt) i

end OperatorGeneral


-- ============================================================================
-- PART 4: Prefix-to-Tail Residual Identities (A, B, C) for ALL u >= 2, p >= 4
-- ============================================================================

section SquareTailResiduals

variable {R : Type} [CRing R]

/-- Sum of `u x u` matrices over `Fin n`. -/
def matSum {u : Nat} : (n : Nat) → (Fin n → Mat u u R) → Mat u u R
  | 0, _ => matZero u u
  | n + 1, f => matAdd (matSum n (fun i => f i.castSucc)) (f (Fin.last n))

theorem matSum_entry {u n : Nat} (f : Fin n → Mat u u R) (i j : Fin u) :
    matSum n f i j = sumFin n (fun k => f k i j) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [matSum, matAdd, sumFin, ih]

/-- Extract the square `u x u` tail `X = [h_{p+1}, ..., h_{p+u}]` from `H : Mat u (p + u) R`. -/
def tailMat {u p : Nat} (H : Mat u (p + u) R) : Mat u u R :=
  fun i t => H i ⟨p + t.val, Nat.add_lt_add_left t.isLt p⟩

/-- Prefix column `h_j` (`0 <= j < p`) of `H : Mat u (p + u) R`. -/
def prefCol {u p : Nat} (H : Mat u (p + u) R) (j : Fin p) : Vec u R :=
  matCol H ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right p u)⟩

/-- Shifted tail `Y = X T_u + b e_1^T` (for `u >= 1`). -/
def tailY {u : Nat} (hu : 0 < u) (X : Mat u u R) (b : Vec u R) : Mat u u R :=
  matAdd (matMul X (pathAdj u)) (outer b (stdBasis u ⟨0, hu⟩))

/-- Purely observation-driven residual `A = (L_4 - I_u) - sum_{j < p} h_j h_j^T`. -/
def obsResA {u : Nat} (obs : Nat → Mat u u R × Vec u R × R) (p : Nat) : Mat u u R :=
  matSub (matSub (obs 4).1 (matId u))
         (matSum p (fun j => outer (peelCol obs j.val) (peelCol obs j.val)))

/-- Purely observation-driven residual `B = L_5 - sum_{j < p - 1} (h_j h_{j+1}^T + h_{j+1} h_j^T)`. -/
def obsResB {u : Nat} (obs : Nat → Mat u u R × Vec u R × R) (p : Nat) : Mat u u R :=
  matSub (obs 5).1
         (matSum (p - 1) (fun j =>
            matAdd (outer (peelCol obs j.val) (peelCol obs (j.val + 1)))
                   (outer (peelCol obs (j.val + 1)) (peelCol obs j.val))))

/-- Known prefix column `j` (`0 <= j < p - 1`) of `H T_L`, computed purely from `peelCol obs`:
    col 0 is `h_2`, col `j >= 1` is `h_{j-1} + h_{j+1}` (0-indexed). -/
def knownHTCol {u : Nat} (obs : Nat → Mat u u R × Vec u R × R) (j : Nat) : Vec u R :=
  if j = 0 then peelCol obs 1
  else vecAdd (peelCol obs (j - 1)) (peelCol obs (j + 1))

/-- Purely observation-driven residual `C = (L_6 - L_4^2 - h_1 h_1^T) - sum_{j < p - 1} (H T_L)_j (H T_L)_j^T`. -/
def obsResC {u : Nat} (obs : Nat → Mat u u R × Vec u R × R) (p : Nat) : Mat u u R :=
  let G2 := matSub (matSub (obs 6).1 (matMul (obs 4).1 (obs 4).1))
                   (outer (peelCol obs 0) (peelCol obs 0))
  matSub G2 (matSum (p - 1) (fun j => outer (knownHTCol obs j.val) (knownHTCol obs j.val)))

/-- Helper: column `k` of `H * pathAdj L` equals `(if k > 0 then h_{k-1} else 0) + (if k+1 < L then h_{k+1} else 0)`. -/
theorem matMul_pathAdj_entry {u L : Nat} (H : Mat u L R) (i : Fin u) (k : Fin L) :
    matMul H (pathAdj L) i k =
    CRing.add
      (if h0 : 0 < k.val then H i ⟨k.val - 1, by omega⟩ else CRing.zero)
      (if h1 : k.val + 1 < L then H i ⟨k.val + 1, h1⟩ else CRing.zero) := by
  unfold matMul pathAdj
  -- Split sum over t into the (at most two) neighbors k-1 and k+1!
  have hfn : ∀ t : Fin L,
      CRing.mul (H i t) (if t.val + 1 = k.val ∨ k.val + 1 = t.val then (CRing.one : R) else CRing.zero) =
      CRing.add
        (if h0 : 0 < k.val then (if t = ⟨k.val - 1, by omega⟩ then H i t else CRing.zero) else CRing.zero)
        (if h1 : k.val + 1 < L then (if t = ⟨k.val + 1, h1⟩ then H i t else CRing.zero) else CRing.zero) := by
    intro t
    by_cases htm : t.val + 1 = k.val
    · have h0 : 0 < k.val := by omega
      have heq : t = ⟨k.val - 1, by omega⟩ := Fin.ext (show t.val = k.val - 1 by omega)
      have hor : t.val + 1 = k.val ∨ k.val + 1 = t.val := Or.inl htm
      rw [ite_T hor, CRing.mul_one, dite_T h0, ite_T heq]
      by_cases h1 : k.val + 1 < L
      · have hne : t ≠ ⟨k.val + 1, h1⟩ := fun hc => by have hv : t.val = k.val + 1 := congrArg Fin.val hc; omega
        rw [dite_T h1, ite_F hne, CRing.add_zero]
      · rw [dite_F h1, CRing.add_zero]
    · by_cases htp : k.val + 1 = t.val
      · have h1 : k.val + 1 < L := by omega
        have heq : t = ⟨k.val + 1, h1⟩ := Fin.ext htp.symm
        have hor : t.val + 1 = k.val ∨ k.val + 1 = t.val := Or.inr htp
        rw [ite_T hor, CRing.mul_one, dite_T h1, ite_T heq]
        by_cases h0 : 0 < k.val
        · have hne : t ≠ ⟨k.val - 1, by omega⟩ := fun hc => by have hv : t.val = k.val - 1 := congrArg Fin.val hc; omega
          rw [dite_T h0, ite_F hne, CRing.zero_add]
        · rw [dite_F h0, CRing.zero_add]
      · have hnor : ¬ (t.val + 1 = k.val ∨ k.val + 1 = t.val) := by omega
        rw [ite_F hnor, CRing.mul_zero]
        have hz1 : (if h0 : 0 < k.val then (if t = ⟨k.val - 1, by omega⟩ then H i t else CRing.zero) else CRing.zero) = CRing.zero := by
          by_cases h0 : 0 < k.val
          · have hne : t ≠ ⟨k.val - 1, by omega⟩ := fun hc => htm (by have hv : t.val = k.val - 1 := congrArg Fin.val hc; omega)
            rw [dite_T h0, ite_F hne]
          · rw [dite_F h0]
        have hz2 : (if h1 : k.val + 1 < L then (if t = ⟨k.val + 1, h1⟩ then H i t else CRing.zero) else CRing.zero) = CRing.zero := by
          by_cases h1 : k.val + 1 < L
          · have hne : t ≠ ⟨k.val + 1, h1⟩ := fun hc => htp (by have hv : t.val = k.val + 1 := congrArg Fin.val hc; omega)
            rw [dite_T h1, ite_F hne]
          · rw [dite_F h1]
        rw [hz1, hz2, CRing.zero_add]
  rw [sumFin_congr L hfn, sumFin_add]
  congr 1
  · by_cases h0 : 0 < k.val
    · rw [dite_T h0]
      rw [sumFin_congr L (g := fun t => if t = ⟨k.val - 1, by omega⟩ then H i t else CRing.zero) (fun t => dite_T h0)]
      exact sumFin_ite_eq' L ⟨k.val - 1, by omega⟩ (fun t => H i t)
    · rw [dite_F h0]
      rw [sumFin_congr L (g := fun _ => (CRing.zero : R)) (fun _ => dite_F h0)]
      exact sumFin_zero L
  · by_cases h1 : k.val + 1 < L
    · rw [dite_T h1]
      rw [sumFin_congr L (g := fun t => if t = ⟨k.val + 1, h1⟩ then H i t else CRing.zero) (fun t => dite_T h1)]
      exact sumFin_ite_eq' L ⟨k.val + 1, h1⟩ (fun t => H i t)
    · rw [dite_F h1]
      rw [sumFin_congr L (g := fun _ => (CRing.zero : R)) (fun _ => dite_F h1)]
      exact sumFin_zero L

/-- Residual `A` identity for ALL `u >= 1, p >= 1`: `obsResA (obsBlock H) p = X X^T`. -/
theorem obsResA_eq {u p : Nat} (hu : 0 < u) (hp : 0 < p) (H : Mat u (p + u) R) :
    have hL : 0 < p + u := by omega
    obsResA (obsBlock hL H) p = matMul (tailMat H) (matTrans (tailMat H)) := by
  intro hL
  funext i j
  unfold obsResA
  have hobs4 : (obsBlock hL H 4).1 = L_block hL H 4 := rfl
  rw [hobs4, L4_eq]
  simp only [matSub, matAdd, matSum_entry]
  rw [CRing.add_comm (matId u i j), CRing.add_sub_cancel]
  unfold matMul matTrans tailMat
  rw [sumFin_add_split p u]
  have hpref :
      sumFin p (fun k => outer (peelCol (obsBlock hL H) k.val) (peelCol (obsBlock hL H) k.val) i j) =
      sumFin p (fun k => CRing.mul (H i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right p u)⟩)
                                   (H j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right p u)⟩)) := by
    refine sumFin_congr p (fun k => ?_)
    have hk := peelCol_exact hL H ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right p u)⟩
    unfold outer; rw [hk]; rfl
  rw [hpref, CRing.add_comm, CRing.add_sub_cancel]

/-- Residual `B` identity for ALL `u >= 1, p >= 2`:
    `obsResB (obsBlock H) p = X T_u X^T + x_1 b^T + b x_1^T` (equivalently `Y X^T + x_1 b^T`). -/
theorem obsResB_eq {u p : Nat} (hu : 0 < u) (hp : 2 ≤ p) (H : Mat u (p + u) R) :
    have hL : 0 < p + u := by omega
    let X := tailMat H
    let b := prefCol H ⟨p - 1, by omega⟩
    let x1 := matCol X ⟨0, hu⟩
    obsResB (obsBlock hL H) p =
      matAdd (matAdd (matMul X (matMul (pathAdj u) (matTrans X))) (outer x1 b)) (outer b x1) := by
  intro hL X b x1
  funext i j
  unfold obsResB
  have hobs5 : (obsBlock hL H 5).1 = L_block hL H 5 := rfl
  rw [hobs5, L5_eq]
  have hL5_edges :
      ∀ (L' : Nat) (M' : Mat u L' R),
        matMul M' (matMul (pathAdj L') (matTrans M')) i j =
        sumFin (L' - 1) (fun m =>
          CRing.add
            (CRing.mul (M' i ⟨m.val, by omega⟩) (M' j ⟨m.val + 1, by omega⟩))
            (CRing.mul (M' i ⟨m.val + 1, by omega⟩) (M' j ⟨m.val, by omega⟩))) := by
    intro L' M'
    rw [← matMul_assoc]
    change sumFin L' (fun k => CRing.mul (matMul M' (pathAdj L') i k) (M' j k)) = _
    have hterm : ∀ k : Fin L',
        CRing.mul (matMul M' (pathAdj L') i k) (M' j k) =
        CRing.add
          (if h0 : 0 < k.val then CRing.mul (M' i ⟨k.val - 1, by omega⟩) (M' j k) else CRing.zero)
          (if h1 : k.val + 1 < L' then CRing.mul (M' i ⟨k.val + 1, h1⟩) (M' j k) else CRing.zero) := by
      intro k
      rw [matMul_pathAdj_entry, CRing.right_distrib]
      congr 1
      · by_cases h0 : 0 < k.val
        · rw [dite_T h0, dite_T h0]
        · rw [dite_F h0, dite_F h0, CRing.zero_mul]
      · by_cases h1 : k.val + 1 < L'
        · rw [dite_T h1, dite_T h1]
        · rw [dite_F h1, dite_F h1, CRing.zero_mul]
    rw [sumFin_congr L' hterm, sumFin_add]
    cases L' with
    | zero =>
      simp only [sumFin, CRing.zero_add]; rfl
    | succ r =>
      rw [sumFin_add]
      have hS1 : sumFin (r + 1) (fun k => if h0 : 0 < k.val then CRing.mul (M' i ⟨k.val - 1, by omega⟩) (M' j k) else CRing.zero) =
                 sumFin r (fun m => CRing.mul (M' i ⟨m.val, by omega⟩) (M' j ⟨m.val + 1, by omega⟩)) := by
        have hshift : ∀ (n : Nat) (g : Fin (n + 1) → R), g ⟨0, Nat.zero_lt_succ n⟩ = CRing.zero →
            sumFin (n + 1) g = sumFin n (fun m => g ⟨m.val + 1, Nat.add_lt_add_right m.isLt 1⟩) := by
          intro n
          induction n with
          | zero => intro g hg; simp only [sumFin, CRing.zero_add]; exact hg
          | succ q ih =>
            intro g hg
            change CRing.add (sumFin (q + 1) (fun x => g x.castSucc)) (g (Fin.last (q + 1))) =
                   CRing.add (sumFin q (fun i => g ⟨i.castSucc.val + 1, Nat.add_lt_add_right i.castSucc.isLt 1⟩))
                             (g ⟨(Fin.last q).val + 1, Nat.add_lt_add_right (Fin.last q).isLt 1⟩)
            rw [ih (fun x => g x.castSucc) hg]
            rfl
        rw [hshift r _ (by simp)]
        refine sumFin_congr r (fun m => ?_)
        have hm : 0 < m.val + 1 := by omega
        rw [dite_T hm]; rfl
      have hS2 : sumFin (r + 1) (fun k => if h1 : k.val + 1 < r + 1 then CRing.mul (M' i ⟨k.val + 1, h1⟩) (M' j k) else CRing.zero) =
                 sumFin r (fun m => CRing.mul (M' i ⟨m.val + 1, by omega⟩) (M' j ⟨m.val, by omega⟩)) := by
        simp only [sumFin]
        have hlast : ¬ ((Fin.last r).val + 1 < r + 1) := by simp
        rw [dite_F hlast, CRing.add_zero]
        refine sumFin_congr r (fun m => ?_)
        have hm : m.castSucc.val + 1 < r + 1 := by simp only [Fin.val_castSucc]; exact Nat.add_lt_add_right m.isLt 1
        rw [dite_T hm]; rfl
      rw [hS1, hS2]; rfl
  -- Apply hL5_edges to H (length p+u) and X (length u)!
  have h1 := hL5_edges (p + u) H
  have h2 := hL5_edges u X
  simp only [matSub, matAdd, matSum_entry, outer]
  rw [h1, h2]
  -- Split sum_{m < p + u - 1} into (p - 1) + 1 + (u - 1)!
  have hlen : p + u - 1 = (p - 1) + (1 + (u - 1)) := by omega
  -- Rewrite sumFin (p + u - 1) using index transport + sumFin_add_split!
  have hsplit_all :
      ∀ (a b' : Nat) (heq : a = b') (f : Fin a → R),
        sumFin a f = sumFin b' (fun k => f ⟨k.val, heq ▸ k.isLt⟩) := by
    intro a b' heq f; subst heq; rfl
  rw [hsplit_all (p + u - 1) ((p - 1) + (1 + (u - 1))) hlen, sumFin_add_split (p - 1) (1 + (u - 1)),
      sumFin_add_split 1 (u - 1)]
  have hpref :
      sumFin (p - 1) (fun k =>
        CRing.add (CRing.mul (peelCol (obsBlock hL H) k.val i) (peelCol (obsBlock hL H) (k.val + 1) j))
                  (CRing.mul (peelCol (obsBlock hL H) (k.val + 1) i) (peelCol (obsBlock hL H) k.val j))) =
      sumFin (p - 1) (fun k =>
        CRing.add (CRing.mul (H i ⟨k.val, by omega⟩) (H j ⟨k.val + 1, by omega⟩))
                  (CRing.mul (H i ⟨k.val + 1, by omega⟩) (H j ⟨k.val, by omega⟩))) := by
    refine sumFin_congr (p - 1) (fun k => ?_)
    have hk1 := peelCol_exact hL H ⟨k.val, by omega⟩
    have hk2 := peelCol_exact hL H ⟨k.val + 1, by omega⟩
    rw [hk1, hk2]; rfl
  rw [hpref, CRing.add_comm, CRing.add_sub_cancel]
  -- Remaining LHS is (1-term cross edge m = p - 1) + (u - 1 tail edges m = p .. p + u - 2)!
  have hcross :
      sumFin 1 (fun k =>
        CRing.add (CRing.mul (H i ⟨(p - 1) + k.val, by omega⟩) (H j ⟨(p - 1) + k.val + 1, by omega⟩))
                  (CRing.mul (H i ⟨(p - 1) + k.val + 1, by omega⟩) (H j ⟨(p - 1) + k.val, by omega⟩))) =
      CRing.add (CRing.mul (x1 i) (b j)) (CRing.mul (b i) (x1 j)) := by
    simp only [sumFin, CRing.zero_add, Fin.val_last]
    have hp1 : p - 1 + 0 + 1 = p + 0 := by omega
    have hbi : H i ⟨p - 1 + 0, by omega⟩ = b i := rfl
    have hbj : H j ⟨p - 1 + 0, by omega⟩ = b j := rfl
    have hx1i : H i ⟨p - 1 + 0 + 1, by omega⟩ = x1 i := by
      unfold x1 X tailMat matCol; congr 1; exact Fin.ext hp1
    have hx1j : H j ⟨p - 1 + 0 + 1, by omega⟩ = x1 j := by
      unfold x1 X tailMat matCol; congr 1; exact Fin.ext hp1
    rw [hbi, hbj, hx1i, hx1j, CRing.add_comm]
  have htail :
      sumFin (u - 1) (fun t =>
        CRing.add (CRing.mul (H i ⟨(p - 1) + (1 + t.val), by omega⟩) (H j ⟨(p - 1) + (1 + t.val) + 1, by omega⟩))
                  (CRing.mul (H i ⟨(p - 1) + (1 + t.val) + 1, by omega⟩) (H j ⟨(p - 1) + (1 + t.val), by omega⟩))) =
      sumFin (u - 1) (fun m =>
        CRing.add (CRing.mul (X i ⟨m.val, by omega⟩) (X j ⟨m.val + 1, by omega⟩))
                  (CRing.mul (X i ⟨m.val + 1, by omega⟩) (X j ⟨m.val, by omega⟩))) := by
    refine sumFin_congr (u - 1) (fun t => ?_)
    unfold X tailMat
    have he1 : p - 1 + (1 + t.val) = p + t.val := by omega
    have he2 : p - 1 + (1 + t.val) + 1 = p + (t.val + 1) := by omega
    have hi1 : H i ⟨p - 1 + (1 + t.val), by omega⟩ = H i ⟨p + t.val, by omega⟩ := congrArg (H i) (Fin.ext he1)
    have hj1 : H j ⟨p - 1 + (1 + t.val), by omega⟩ = H j ⟨p + t.val, by omega⟩ := congrArg (H j) (Fin.ext he1)
    have hi2 : H i ⟨p - 1 + (1 + t.val) + 1, by omega⟩ = H i ⟨p + (t.val + 1), by omega⟩ := congrArg (H i) (Fin.ext he2)
    have hj2 : H j ⟨p - 1 + (1 + t.val) + 1, by omega⟩ = H j ⟨p + (t.val + 1), by omega⟩ := congrArg (H j) (Fin.ext he2)
    rw [hi1, hj1, hi2, hj2]
  rw [hcross, htail, CRing.add_comm, ← CRing.add_assoc]

/-- Equivalent form of residual `B`: `Y X^T + x_1 b^T = X T_u X^T + x_1 b^T + b x_1^T`. -/
theorem tailY_mul_trans_add {u : Nat} (hu : 0 < u) (X : Mat u u R) (b : Vec u R) :
    matAdd (matMul (tailY hu X b) (matTrans X)) (outer (matCol X ⟨0, hu⟩) b) =
    matAdd (matAdd (matMul X (matMul (pathAdj u) (matTrans X))) (outer (matCol X ⟨0, hu⟩) b))
           (outer b (matCol X ⟨0, hu⟩)) := by
  unfold tailY
  rw [matMul_add_left, matMul_assoc, matMul_outer_left, matTrans_trans, matVec_stdBasis]
  funext i j; simp only [matAdd]
  rw [CRing.add_assoc, CRing.add_comm (outer b (matCol X ⟨0, hu⟩) i j), ← CRing.add_assoc]

/-- Residual `C` identity for ALL `u >= 1, p >= 4`:
    `obsResC (obsBlock H) p = (a + x_1)(a + x_1)^T + Y Y^T`. -/
theorem obsResC_eq {u p : Nat} (hu : 0 < u) (hp : 4 ≤ p) (H : Mat u (p + u) R) :
    have hL : 0 < p + u := by omega
    let X := tailMat H
    let a := prefCol H ⟨p - 2, by omega⟩
    let b := prefCol H ⟨p - 1, by omega⟩
    let x1 := matCol X ⟨0, hu⟩
    let Y := tailY hu X b
    obsResC (obsBlock hL H) p =
      matAdd (outer (vecAdd a x1) (vecAdd a x1)) (matMul Y (matTrans Y)) := by
  intro hL X a b x1 Y
  funext i j
  unfold obsResC
  have hobs6 : (obsBlock hL H 6).1 = L_block hL H 6 := rfl
  have hobs4 : (obsBlock hL H 4).1 = L_block hL H 4 := rfl
  rw [hobs6, hobs4, L6_eq]
  simp only [matSub, matAdd, matSum_entry]
  have hpeel0 : peelCol (obsBlock hL H) 0 = matCol H ⟨0, hL⟩ := peelCol_exact hL H ⟨0, hL⟩
  rw [hpeel0]
  have hcancelG2 :
      CRing.sub (CRing.sub
        (CRing.add (CRing.add (matMul (L_block hL H 4) (L_block hL H 4) i j)
                              (outer (matCol H ⟨0, hL⟩) (matCol H ⟨0, hL⟩) i j))
                   (matMul (matMul H (pathAdj (p + u))) (matTrans (matMul H (pathAdj (p + u)))) i j))
        (matMul (L_block hL H 4) (L_block hL H 4) i j))
        (outer (matCol H ⟨0, hL⟩) (matCol H ⟨0, hL⟩) i j) =
      matMul (matMul H (pathAdj (p + u))) (matTrans (matMul H (pathAdj (p + u)))) i j := by
    rw [CRing.add_assoc, CRing.add_comm (matMul (L_block hL H 4) (L_block hL H 4) i j),
        CRing.add_sub_cancel, CRing.add_comm (outer (matCol H ⟨0, hL⟩) (matCol H ⟨0, hL⟩) i j),
        CRing.add_sub_cancel]
  rw [hcancelG2]
  change CRing.sub (sumFin (p + u) (fun k => CRing.mul (matMul H (pathAdj (p + u)) i k) (matMul H (pathAdj (p + u)) j k))) _ = _
  have hlen : p + u = (p - 1) + (1 + u) := by omega
  have hsplit_all :
      ∀ (a' b' : Nat) (heq : a' = b') (f : Fin a' → R),
        sumFin a' f = sumFin b' (fun k => f ⟨k.val, heq ▸ k.isLt⟩) := by
    intro a' b' heq f; subst heq; rfl
  rw [hsplit_all (p + u) ((p - 1) + (1 + u)) hlen, sumFin_add_split (p - 1) (1 + u), sumFin_add_split 1 u]
  have hpref :
      sumFin (p - 1) (fun k => outer (knownHTCol (obsBlock hL H) k.val) (knownHTCol (obsBlock hL H) k.val) i j) =
      sumFin (p - 1) (fun k =>
        CRing.mul (matMul H (pathAdj (p + u)) i ⟨k.val, by omega⟩)
                  (matMul H (pathAdj (p + u)) j ⟨k.val, by omega⟩)) := by
    refine sumFin_congr (p - 1) (fun k => ?_)
    have hcol_eq : ∀ r : Fin u,
        knownHTCol (obsBlock hL H) k.val r = matMul H (pathAdj (p + u)) r ⟨k.val, by omega⟩ := by
      intro r
      rw [matMul_pathAdj_entry]
      unfold knownHTCol
      by_cases hk0 : k.val = 0
      · have hnotpos : ¬ (0 < k.val) := by omega
        have hlt : k.val + 1 < p + u := by omega
        rw [ite_T hk0, dite_F hnotpos, dite_T hlt, CRing.zero_add]
        have hp1 := peelCol_exact hL H ⟨1, by omega⟩
        rw [hp1]; unfold matCol; congr 1; exact Fin.ext (by dsimp only; omega)
      · have hpos : 0 < k.val := by omega
        have hlt : k.val + 1 < p + u := by omega
        rw [ite_F hk0, dite_T hpos, dite_T hlt]
        have hpm := peelCol_exact hL H ⟨k.val - 1, by omega⟩
        have hpp := peelCol_exact hL H ⟨k.val + 1, by omega⟩
        unfold vecAdd; rw [hpm, hpp]; rfl
    unfold outer; rw [hcol_eq i, hcol_eq j]
  rw [hpref, CRing.add_comm, CRing.add_sub_cancel]
  have hmid :
      sumFin 1 (fun k =>
        CRing.mul (matMul H (pathAdj (p + u)) i ⟨(p - 1) + k.val, by omega⟩)
                  (matMul H (pathAdj (p + u)) j ⟨(p - 1) + k.val, by omega⟩)) =
      outer (vecAdd a x1) (vecAdd a x1) i j := by
    simp only [sumFin, CRing.zero_add, Fin.val_last]
    have hcol_mid : ∀ r : Fin u,
        matMul H (pathAdj (p + u)) r ⟨p - 1 + 0, by omega⟩ = vecAdd a x1 r := by
      intro r
      rw [matMul_pathAdj_entry]; dsimp only
      have hpos : 0 < p - 1 + 0 := by omega
      have hlt : p - 1 + 0 + 1 < p + u := by omega
      rw [dite_T hpos, dite_T hlt]
      unfold vecAdd a x1 prefCol X tailMat matCol
      exact congr (congrArg CRing.add (congrArg (H r) (Fin.ext (by dsimp only; omega))))
                  (congrArg (H r) (Fin.ext (by dsimp only; omega)))
    unfold outer; rw [hcol_mid i, hcol_mid j]
  have htail :
      sumFin u (fun t =>
        CRing.mul (matMul H (pathAdj (p + u)) i ⟨(p - 1) + (1 + t.val), by omega⟩)
                  (matMul H (pathAdj (p + u)) j ⟨(p - 1) + (1 + t.val), by omega⟩)) =
      matMul Y (matTrans Y) i j := by
    change sumFin u _ = sumFin u (fun t => CRing.mul (Y i t) (Y j t))
    refine sumFin_congr u (fun t => ?_)
    have hcol_Y : ∀ r : Fin u,
        matMul H (pathAdj (p + u)) r ⟨(p - 1) + (1 + t.val), by omega⟩ = Y r t := by
      intro r
      rw [matMul_pathAdj_entry]; dsimp only
      unfold Y tailY matAdd outer stdBasis
      rw [matMul_pathAdj_entry]
      have hpos : 0 < (p - 1) + (1 + t.val) := by omega
      rw [dite_T hpos]
      by_cases ht0 : t.val = 0
      · have hteq : t = ⟨0, hu⟩ := Fin.ext ht0
        have hnotpos : ¬ (0 < t.val) := by omega
        rw [dite_F hnotpos, CRing.zero_add, ite_T hteq, CRing.mul_one]
        have hb_eq : H r ⟨(p - 1) + (1 + t.val) - 1, by omega⟩ = b r := by
          unfold b prefCol matCol; exact congrArg (H r) (Fin.ext (by dsimp only; omega))
        rw [hb_eq, CRing.add_comm]
        congr 1
        by_cases hlt : t.val + 1 < u
        · have hlt2 : (p - 1) + (1 + t.val) + 1 < p + u := by omega
          rw [dite_T hlt, dite_T hlt2]
          unfold X tailMat; exact congrArg (H r) (Fin.ext (by dsimp only; omega))
        · have hlt2 : ¬ ((p - 1) + (1 + t.val) + 1 < p + u) := by omega
          rw [dite_F hlt, dite_F hlt2]
      · have htne : t ≠ ⟨0, hu⟩ := fun hc => ht0 (congrArg Fin.val hc)
        have htpos : 0 < t.val := by omega
        rw [dite_T htpos, ite_F htne, CRing.mul_zero, CRing.add_zero]
        congr 1
        · unfold X tailMat; exact congrArg (H r) (Fin.ext (by dsimp only; omega))
        · by_cases hlt : t.val + 1 < u
          · have hlt2 : (p - 1) + (1 + t.val) + 1 < p + u := by omega
            rw [dite_T hlt, dite_T hlt2]
            unfold X tailMat; exact congrArg (H r) (Fin.ext (by dsimp only; omega))
          · have hlt2 : ¬ ((p - 1) + (1 + t.val) + 1 < p + u) := by omega
            rw [dite_F hlt, dite_F hlt2]
    rw [hcol_Y i, hcol_Y j]
  rw [hmid, htail]

end SquareTailResiduals


-- ============================================================================
-- PART 5: Universal All-(u, L) Square-Tail Theorem (Core Identities,
--         gamma-Closure, Three-Term Recurrence, End-to-End Uniqueness)
-- ============================================================================

section SquareTailCore

variable {F : Type} [CField F]

/-- Matrix inverse specification: `Q = A^{-1}` when `Q * A = I` and `A * Q = I`. -/
def IsMatInv {n : Nat} (A Q : Mat n n F) : Prop :=
  matMul Q A = matId n ∧ matMul A Q = matId n

theorem isMatInv_unique {n : Nat} {A Q1 Q2 : Mat n n F}
    (h1 : IsMatInv A Q1) (h2 : IsMatInv A Q2) : Q1 = Q2 := by
  calc Q1 = matMul Q1 (matId n) := (matMul_id_right Q1).symm
    _ = matMul Q1 (matMul A Q2) := by rw [h2.2]
    _ = matMul (matMul Q1 A) Q2 := (matMul_assoc Q1 A Q2).symm
    _ = matMul (matId n) Q2 := by rw [h1.1]
    _ = Q2 := matMul_id_left Q2

theorem isMatInv_sym {n : Nat} {A Q : Mat n n F}
    (hAsym : matTrans A = A) (hQ : IsMatInv A Q) : matTrans Q = Q := by
  have hQt : IsMatInv A (matTrans Q) := by
    constructor
    · calc matMul (matTrans Q) A = matMul (matTrans Q) (matTrans A) := by rw [hAsym]
        _ = matTrans (matMul A Q) := (matTrans_mul A Q).symm
        _ = matTrans (matId n) := by rw [hQ.2]
        _ = matId n := by funext i j; unfold matTrans matId; by_cases h : j = i <;> (try subst h; simp) <;> simp [h, Ne.symm h]
    · calc matMul A (matTrans Q) = matMul (matTrans A) (matTrans Q) := by rw [hAsym]
        _ = matTrans (matMul Q A) := (matTrans_mul Q A).symm
        _ = matTrans (matId n) := by rw [hQ.1]
        _ = matId n := by funext i j; unfold matTrans matId; by_cases h : j = i <;> (try subst h; simp) <;> simp [h, Ne.symm h]
  exact isMatInv_unique hQt hQ

/-- If `X` is invertible (`IsMatInv X Xinv`), then `Q = Xinv^T * Xinv` inverts `A = X * X^T`
    and satisfies `X^T * Q * X = I_u`! -/
theorem gram_inv_of_matInv {u : Nat} {X Xinv : Mat u u F} (hX : IsMatInv X Xinv) :
    let A := matMul X (matTrans X)
    let Q := matMul (matTrans Xinv) Xinv
    IsMatInv A Q ∧ matTrans Q = Q ∧ matMul (matTrans X) (matMul Q X) = matId u := by
  intro A Q
  have hXinvT : IsMatInv (matTrans X) (matTrans Xinv) := by
    constructor
    · rw [← matTrans_mul, hX.2]
      funext i j; unfold matTrans matId; by_cases h : j = i <;> (try subst h; simp) <;> simp [h, Ne.symm h]
    · rw [← matTrans_mul, hX.1]
      funext i j; unfold matTrans matId; by_cases h : j = i <;> (try subst h; simp) <;> simp [h, Ne.symm h]
  have hQA : matMul Q A = matId u := by
    calc matMul (matMul (matTrans Xinv) Xinv) (matMul X (matTrans X))
        = matMul (matTrans Xinv) (matMul (matMul Xinv X) (matTrans X)) := by
            rw [matMul_assoc, ← matMul_assoc Xinv X (matTrans X)]
      _ = matMul (matTrans Xinv) (matTrans X) := by rw [hX.1, matMul_id_left]
      _ = matId u := hXinvT.1
  have hAQ : matMul A Q = matId u := by
    calc matMul (matMul X (matTrans X)) (matMul (matTrans Xinv) Xinv)
        = matMul X (matMul (matMul (matTrans X) (matTrans Xinv)) Xinv) := by
            rw [matMul_assoc, ← matMul_assoc (matTrans X) (matTrans Xinv) Xinv]
      _ = matMul X Xinv := by rw [hXinvT.2, matMul_id_left]
      _ = matId u := hX.2
  have hQsym : matTrans Q = Q := by
    unfold Q; rw [matTrans_mul, matTrans_trans]
  have hXtQX : matMul (matTrans X) (matMul Q X) = matId u := by
    calc matMul (matTrans X) (matMul (matMul (matTrans Xinv) Xinv) X)
        = matMul (matMul (matTrans X) (matTrans Xinv)) (matMul Xinv X) := by
            rw [matMul_assoc (matTrans Xinv), ← matMul_assoc (matTrans X)]
      _ = matMul (matId u) (matId u) := by rw [hXinvT.2, hX.1]
      _ = matId u := matMul_id_left _
  exact ⟨⟨hQA, hAQ⟩, hQsym, hXtQX⟩

/-- Exact algebraic definitions of `lam`, `c`, `J`, `beta`, `gamma` from `(a, b, B, C, Q)`. -/
def sqLam {u : Nat} (b : Vec u F) (Q : Mat u u F) : F :=
  CRing.add CRing.one (vecDot b (matVec Q b))

def sqC {u : Nat} (a b : Vec u F) (B Q : Mat u u F) : Vec u F :=
  vecSub a (matVec B (matVec Q b))

def sqJ {u : Nat} (a b : Vec u F) (B C Q : Mat u u F) : Mat u u F :=
  let lam := sqLam b Q
  let c := sqC a b B Q
  matAdd (matScale lam (matSub (matSub C (outer a a)) (matMul B (matMul Q B)))) (outer c c)

def sqBeta {u : Nat} (a b : Vec u F) (B Q : Mat u u F) : F :=
  let lam := sqLam b Q
  let c := sqC a b B Q
  CRing.add (CRing.mul (CRing.mul lam (CField.inv CRing.two)) (matTrace (matMul Q B)))
            (vecDot c (matVec Q b))

def sqGamma {u : Nat} (a b : Vec u F) (B C Q : Mat u u F) : F :=
  let lam := sqLam b Q
  let c := sqC a b B Q
  let J := sqJ a b B C Q
  CRing.mul (CField.inv CRing.two)
    (CRing.sub (CRing.add (matTrace (matMul Q J)) (vecDot c (matVec Q c))) (CRing.mul lam lam))

/-- Helper: `(a + x1)(a + x1)^T - a a^T = x1 x1^T + x1 a^T + a x1^T`. -/
theorem outer_add_sub {u : Nat} (a x1 : Vec u F) :
    matSub (outer (vecAdd a x1) (vecAdd a x1)) (outer a a) =
    matAdd (matAdd (outer x1 x1) (outer x1 a)) (outer a x1) := by
  funext i j; unfold matSub matAdd outer vecAdd
  rw [CRing.right_distrib, CRing.left_distrib, CRing.left_distrib,
      CRing.add_assoc (CRing.mul (a i) (a j)), CRing.add_comm (CRing.mul (a i) (a j)),
      CRing.add_sub_cancel, CRing.add_comm (CRing.mul (a i) (x1 j)),
      CRing.add_comm (CRing.mul (x1 i) (a j)) (CRing.mul (x1 i) (x1 j))]

/-- CORE IDENTITY 1 (Universal Rank-1 Completion of the Square for ALL `u >= 1` over ANY field `F`):
    When `X` is invertible and `A = X X^T`, `B = Y X^T + x_1 b^T` (symmetric), `C = (a + x_1)(a + x_1)^T + Y Y^T`,
    we have `J = v v^T` where `v = lam * x_1 + c`. -/
theorem square_tail_J_rank1 {u : Nat} (hu : 0 < u)
    (X Xinv : Mat u u F) (hX : IsMatInv X Xinv)
    (a b : Vec u F) :
    let Q := matMul (matTrans Xinv) Xinv
    let x1 := matCol X ⟨0, hu⟩
    let Y := tailY hu X b
    let B := matAdd (matMul Y (matTrans X)) (outer x1 b)
    let C := matAdd (outer (vecAdd a x1) (vecAdd a x1)) (matMul Y (matTrans Y))
    let v := vecAdd (vecScale (sqLam b Q) x1) (sqC a b B Q)
    sqJ a b B C Q = outer v v := by
  intro Q x1 Y B C v
  have ⟨_, hQsym, hXtQX⟩ := gram_inv_of_matInv hX
  -- Symmetry of B = X T_u X^T + x1 b^T + b x1^T
  have hB_alt : B = matAdd (matAdd (matMul X (matMul (pathAdj u) (matTrans X))) (outer x1 b)) (outer b x1) :=
    tailY_mul_trans_add hu X b
  have hBsym : matTrans B = B := by
    rw [hB_alt]
    funext i j; unfold matTrans matAdd outer
    have hXTX_sym : matTrans (matMul X (matMul (pathAdj u) (matTrans X))) =
                    matMul X (matMul (pathAdj u) (matTrans X)) := by
      rw [matTrans_mul, matTrans_mul, matTrans_trans, pathAdj_sym, matMul_assoc]
    have hs := congrFun (congrFun hXTX_sym i) j
    unfold matTrans at hs; rw [hs, CRing.mul_comm (x1 j) (b i), CRing.mul_comm (b j) (x1 i),
                              CRing.add_assoc, CRing.add_comm (CRing.mul (b i) (x1 j)), ← CRing.add_assoc]
  -- Key identity: Y Y^T = (B - x1 b^T) Q (B - b x1^T)
  have hYXt : matMul Y (matTrans X) = matSub B (outer x1 b) := by
    unfold B; funext i j; exact (CRing.add_sub_cancel _ _).symm
  have hXYt : matMul X (matTrans Y) = matSub B (outer b x1) := by
    have h1 := congrArg matTrans hYXt
    rw [matTrans_mul, matTrans_trans] at h1
    rw [h1]
    funext i j; unfold matTrans matSub outer
    have hBij : B j i = B i j := congrFun (congrFun hBsym i) j
    rw [hBij, CRing.mul_comm (x1 j) (b i)]
  have hYYt : matMul Y (matTrans Y) = matMul (matSub B (outer x1 b)) (matMul Q (matSub B (outer b x1))) := by
    calc matMul Y (matTrans Y)
        = matMul Y (matMul (matId u) (matTrans Y)) := by rw [matMul_id_left]
      _ = matMul Y (matMul (matMul (matTrans X) (matMul Q X)) (matTrans Y)) := by rw [hXtQX]
      _ = matMul (matMul Y (matTrans X)) (matMul Q (matMul X (matTrans Y))) := by
            rw [matMul_assoc, matMul_assoc, ← matMul_assoc Y (matTrans X)]
      _ = matMul (matSub B (outer x1 b)) (matMul Q (matSub B (outer b x1))) := by rw [hYXt, hXYt]
  have hYYt_exp :
      matMul (matSub B (outer x1 b)) (matMul Q (matSub B (outer b x1))) =
      matAdd (matSub (matSub (matMul B (matMul Q B)) (outer x1 (matVec B (matVec Q b))))
                     (outer (matVec B (matVec Q b)) x1))
             (matScale (vecDot b (matVec Q b)) (outer x1 x1)) := by
    rw [matMul_sub_right, matMul_sub_left, matMul_sub_right, matMul_sub_right]
    have t1 : matMul (outer x1 b) (matMul Q B) = outer x1 (matVec B (matVec Q b)) := by
      rw [matMul_outer_left, matTrans_mul, hBsym, hQsym, matMul_vec]
    have t2 : matMul B (matMul Q (outer b x1)) = outer (matVec B (matVec Q b)) x1 := by
      rw [matMul_outer_right, matMul_outer_right]
    have t3 : matMul (outer x1 b) (matMul Q (outer b x1)) = matScale (vecDot b (matVec Q b)) (outer x1 x1) := by
      rw [matMul_outer_right, outer_mul_outer]
    rw [t1, t2, t3]
    funext i j; unfold matAdd matSub
    simp only [CRing.sub, CRing.neg_add, CRing.neg_neg, CRing.add_assoc]
    -- Both sides: BQB + (-(BQb x1^T) + (-(x1 (BQb)^T) + (b^T Q b) x1 x1^T))
    congr 1
    rw [CRing.add_comm (CRing.neg (outer (matVec B (matVec Q b)) x1 i j)), CRing.add_assoc]
    congr 1
    rw [CRing.add_comm]
  -- Substitute into C - a a^T - B Q B = lam (x1 x1^T) + x1 c^T + c x1^T!
  have hInner :
      matSub (matSub C (outer a a)) (matMul B (matMul Q B)) =
      matAdd (matAdd (matScale (sqLam b Q) (outer x1 x1)) (outer x1 (sqC a b B Q)))
             (outer (sqC a b B Q) x1) := by
    have hCsub : matSub C (outer a a) =
        matAdd (matSub (outer (vecAdd a x1) (vecAdd a x1)) (outer a a)) (matMul Y (matTrans Y)) := by
      unfold C; funext i j; simp only [matSub, matAdd, CRing.sub, CRing.add_assoc]
      rw [CRing.add_comm (matMul Y (matTrans Y) i j), ← CRing.add_assoc]
    rw [hCsub, outer_add_sub, hYYt, hYYt_exp]
    funext i j
    unfold matAdd matSub matScale outer sqLam sqC vecSub
    simp only [CRing.sub, CRing.left_distrib, CRing.right_distrib, CRing.one_mul, CRing.mul_neg, CRing.neg_mul]
    generalize matMul B (matMul Q B) i j = mBQB
    generalize CRing.mul (x1 i) (x1 j) = mx1x1
    generalize CRing.mul (x1 i) (a j) = mx1a
    generalize CRing.mul (a i) (x1 j) = max1
    generalize CRing.mul (x1 i) (matVec B (matVec Q b) j) = mx1B
    generalize CRing.mul (matVec B (matVec Q b) i) (x1 j) = mBx1
    generalize CRing.mul (vecDot b (matVec Q b)) mx1x1 = mbQb
    -- Cancel mBQB + (-mBQB) cleanly!
    have hcancel : CRing.add (CRing.add (CRing.add (CRing.add mx1x1 mx1a) max1)
                               (CRing.add (CRing.add (CRing.add mBQB (CRing.neg mx1B)) (CRing.neg mBx1)) mbQb))
                             (CRing.neg mBQB) =
                   CRing.add (CRing.add (CRing.add mx1x1 mbQb) (CRing.add mx1a (CRing.neg mx1B)))
                             (CRing.add max1 (CRing.neg mBx1)) := by
      have h1 : CRing.add (CRing.add (CRing.add mBQB (CRing.neg mx1B)) (CRing.neg mBx1)) mbQb =
                CRing.add (CRing.add (CRing.add (CRing.neg mx1B) (CRing.neg mBx1)) mbQb) mBQB := by
        rw [CRing.add_assoc mBQB, CRing.add_assoc mBQB, CRing.add_comm mBQB]
      rw [h1, CRing.add_assoc (CRing.add (CRing.add mx1x1 mx1a) max1),
          CRing.add_assoc (CRing.add (CRing.add (CRing.neg mx1B) (CRing.neg mBx1)) mbQb),
          CRing.add_neg_cancel, CRing.add_zero]
      -- Now LHS = ((mx1x1 + mx1a) + max1) + (((-mx1B) + (-mBx1)) + mbQb)
      --     RHS = ((mx1x1 + mbQb) + (mx1a + (-mx1B))) + (max1 + (-mBx1))
      calc CRing.add (CRing.add (CRing.add mx1x1 mx1a) max1) (CRing.add (CRing.add (CRing.neg mx1B) (CRing.neg mBx1)) mbQb)
          = CRing.add (CRing.add (CRing.add mx1x1 mx1a) (CRing.add (CRing.neg mx1B) (CRing.neg mBx1)))
                      (CRing.add max1 mbQb) := CRing.add_four_swap _ _ _ _
        _ = CRing.add (CRing.add (CRing.add mx1x1 (CRing.neg mx1B)) (CRing.add mx1a (CRing.neg mBx1)))
                      (CRing.add mbQb max1) := by rw [CRing.add_four_swap mx1x1 mx1a, CRing.add_comm max1 mbQb]
        _ = CRing.add (CRing.add (CRing.add mx1x1 (CRing.neg mx1B)) mbQb)
                      (CRing.add (CRing.add mx1a (CRing.neg mBx1)) max1) := CRing.add_four_swap _ _ _ _
        _ = CRing.add (CRing.add (CRing.add mx1x1 mbQb) (CRing.neg mx1B))
                      (CRing.add mx1a (CRing.add max1 (CRing.neg mBx1))) := by
              rw [CRing.add_assoc mx1x1, CRing.add_comm (CRing.neg mx1B) mbQb, ← CRing.add_assoc mx1x1,
                  CRing.add_assoc mx1a, CRing.add_comm (CRing.neg mBx1) max1]
        _ = CRing.add (CRing.add (CRing.add mx1x1 mbQb) (CRing.add mx1a (CRing.neg mx1B)))
                      (CRing.add max1 (CRing.neg mBx1)) := by
              rw [CRing.add_assoc (CRing.add mx1x1 mbQb), ← CRing.add_assoc (CRing.neg mx1B),
                  CRing.add_comm (CRing.neg mx1B) mx1a, ← CRing.add_assoc (CRing.add mx1x1 mbQb)]
    exact hcancel
  -- Complete the square: J = lam * inner + c c^T = (lam x1 + c)(lam x1 + c)^T!
  unfold sqJ
  dsimp only
  rw [hInner]
  funext i j
  unfold matAdd matScale outer v vecAdd vecScale
  simp only [CRing.left_distrib, CRing.right_distrib, CRing.mul_assoc]
  have h1 : CRing.mul (sqLam b Q) (CRing.mul (sqC a b B Q i) (x1 j)) =
            CRing.mul (sqC a b B Q i) (CRing.mul (sqLam b Q) (x1 j)) := by
    rw [← CRing.mul_assoc, CRing.mul_comm (sqLam b Q), CRing.mul_assoc]
  rw [h1]
  have h2 : CRing.mul (sqLam b Q) (CRing.mul (sqLam b Q) (CRing.mul (x1 i) (x1 j))) =
            CRing.mul (sqLam b Q) (CRing.mul (x1 i) (CRing.mul (sqLam b Q) (x1 j))) := by
    congr 1; rw [← CRing.mul_assoc, CRing.mul_comm (sqLam b Q), CRing.mul_assoc]
  rw [h2]
  rw [CRing.add_four_swap (CRing.mul (sqLam b Q) (CRing.mul (x1 i) (CRing.mul (sqLam b Q) (x1 j))))
                          (CRing.mul (sqC a b B Q i) (CRing.mul (sqLam b Q) (x1 j)))
                          (CRing.mul (sqLam b Q) (CRing.mul (x1 i) (sqC a b B Q j)))
                          (CRing.mul (sqC a b B Q i) (sqC a b B Q j))]
  rw [CRing.add_assoc (CRing.mul (sqLam b Q) (CRing.mul (x1 i) (CRing.mul (sqLam b Q) (x1 j)))),
      CRing.add_assoc (CRing.mul (sqLam b Q) (CRing.mul (x1 i) (CRing.mul (sqLam b Q) (x1 j)))),
      CRing.add_assoc (CRing.mul (sqLam b Q) (CRing.mul (x1 i) (sqC a b B Q j))),
      ← CRing.add_assoc (CRing.mul (sqLam b Q) (CRing.mul (x1 i) (CRing.mul (sqLam b Q) (x1 j))))]

/-- CORE IDENTITY 2 (Universal Trace-Beta Identity for ALL `u >= 1` over ANY field `F` with `2 != 0`):
    `sqBeta a b B Q = vecDot v (matVec Q b)` where `v = lam * x_1 + c`. -/
theorem square_tail_beta_eq {u : Nat} (hu : 0 < u)
    (X Xinv : Mat u u F) (hX : IsMatInv X Xinv)
    (a b : Vec u F) :
    let Q := matMul (matTrans Xinv) Xinv
    let x1 := matCol X ⟨0, hu⟩
    let Y := tailY hu X b
    let B := matAdd (matMul Y (matTrans X)) (outer x1 b)
    let v := vecAdd (vecScale (sqLam b Q) x1) (sqC a b B Q)
    sqBeta a b B Q = vecDot v (matVec Q b) := by
  intro Q x1 Y B v
  have ⟨_, hQsym, hXtQX⟩ := gram_inv_of_matInv hX
  have hB_alt : B = matAdd (matAdd (matMul X (matMul (pathAdj u) (matTrans X))) (outer x1 b)) (outer b x1) :=
    tailY_mul_trans_add hu X b
  -- tr(Q * X T_u X^T) = tr((X^T Q X) T_u) = tr(T_u) = 0!
  have htr0 : matTrace (matMul Q (matMul X (matMul (pathAdj u) (matTrans X)))) = CRing.zero := by
    calc matTrace (matMul Q (matMul X (matMul (pathAdj u) (matTrans X))))
        = matTrace (matMul (matMul Q X) (matMul (pathAdj u) (matTrans X))) := by rw [← matMul_assoc]
      _ = matTrace (matMul (matMul (pathAdj u) (matTrans X)) (matMul Q X)) := matTrace_mul_comm _ _
      _ = matTrace (matMul (pathAdj u) (matMul (matTrans X) (matMul Q X))) := by rw [matMul_assoc]
      _ = matTrace (matMul (pathAdj u) (matId u)) := by rw [hXtQX]
      _ = matTrace (pathAdj u) := by rw [matMul_id_right]
      _ = CRing.zero := matTrace_pathAdj u
  -- tr(Q * B) = 2 * (x1^T Q b)!
  have htrQB : matTrace (matMul Q B) = CRing.mul CRing.two (vecDot x1 (matVec Q b)) := by
    rw [hB_alt, matMul_add_right, matMul_add_right, matTrace_add, matTrace_add, htr0, CRing.zero_add,
        matTrace_outer, matTrace_outer]
    have hsym_dot : vecDot b (matVec Q x1) = vecDot x1 (matVec Q b) := by
      rw [vecDot_matVec, hQsym, vecDot_comm]
    rw [hsym_dot, CRing.two_mul]
  unfold sqBeta
  dsimp only
  rw [htrQB]
  have hhalf : CRing.mul (CRing.mul (sqLam b Q) (CField.inv CRing.two))
                         (CRing.mul CRing.two (vecDot x1 (matVec Q b))) =
               CRing.mul (sqLam b Q) (vecDot x1 (matVec Q b)) := by
    calc CRing.mul (CRing.mul (sqLam b Q) (CField.inv CRing.two)) (CRing.mul CRing.two (vecDot x1 (matVec Q b)))
        = CRing.mul (sqLam b Q) (CRing.mul (CRing.mul (CField.inv CRing.two) CRing.two) (vecDot x1 (matVec Q b))) := by
            rw [CRing.mul_assoc (sqLam b Q), ← CRing.mul_assoc (CField.inv CRing.two)]
      _ = CRing.mul (sqLam b Q) (CRing.mul CRing.one (vecDot x1 (matVec Q b))) := by
            rw [CField.inv_mul_cancel CRing.two CField.two_ne_zero]
      _ = CRing.mul (sqLam b Q) (vecDot x1 (matVec Q b)) := by rw [CRing.one_mul]
  rw [hhalf]
  unfold v
  rw [vecDot_add_left, vecDot_scale_left]

/-- CORE IDENTITY 3 (Universal Vanishing-Beta `gamma`-Invariant for ALL `u >= 1` over ANY field `F`):
    `sqGamma a b B C Q = vecDot c (matVec Q v)`. -/
theorem square_tail_gamma_eq {u : Nat} (hu : 0 < u)
    (X Xinv : Mat u u F) (hX : IsMatInv X Xinv)
    (a b : Vec u F) :
    let Q := matMul (matTrans Xinv) Xinv
    let x1 := matCol X ⟨0, hu⟩
    let Y := tailY hu X b
    let B := matAdd (matMul Y (matTrans X)) (outer x1 b)
    let C := matAdd (outer (vecAdd a x1) (vecAdd a x1)) (matMul Y (matTrans Y))
    let v := vecAdd (vecScale (sqLam b Q) x1) (sqC a b B Q)
    sqGamma a b B C Q = vecDot (sqC a b B Q) (matVec Q v) := by
  intro Q x1 Y B C v
  have ⟨_, hQsym, hXtQX⟩ := gram_inv_of_matInv hX
  have hJ := square_tail_J_rank1 hu X Xinv hX a b
  -- First prove x1^T Q x1 = (X^T Q X)_{0, 0} = 1!
  have hx1Qx1 : vecDot x1 (matVec Q x1) = CRing.one := by
    have h00 := congrFun (congrFun hXtQX ⟨0, hu⟩) ⟨0, hu⟩
    have hmat : matMul (matTrans X) (matMul Q X) ⟨0, hu⟩ ⟨0, hu⟩ = vecDot x1 (matVec Q x1) := by
      unfold matMul matTrans vecDot matVec x1 matCol; rfl
    rw [← hmat, h00]; unfold matId; simp
  -- Next tr(Q J) = v^T Q v!
  have htrQJ : matTrace (matMul Q (sqJ a b B C Q)) = vecDot v (matVec Q v) := by
    rw [hJ, matTrace_outer]
  -- Expand v^T Q v + c^T Q c - lam^2 = 2 * c^T Q v!
  have h2gamma :
      CRing.sub (CRing.add (vecDot v (matVec Q v)) (vecDot (sqC a b B Q) (matVec Q (sqC a b B Q))))
                (CRing.mul (sqLam b Q) (sqLam b Q)) =
      CRing.mul CRing.two (vecDot (sqC a b B Q) (matVec Q v)) := by
    have hvQv : vecDot v (matVec Q v) =
        CRing.add (CRing.mul (sqLam b Q) (sqLam b Q))
                  (CRing.add (CRing.mul CRing.two (CRing.mul (sqLam b Q) (vecDot (sqC a b B Q) (matVec Q x1))))
                             (vecDot (sqC a b B Q) (matVec Q (sqC a b B Q)))) := by
      unfold v
      rw [matVec_add, matVec_scale, vecDot_add_left, vecDot_add_right, vecDot_add_right,
          vecDot_scale_left, vecDot_scale_right, vecDot_scale_left, vecDot_scale_right, hx1Qx1,
          CRing.mul_one, ← CRing.mul_assoc]
      have hsym : vecDot x1 (matVec Q (sqC a b B Q)) = vecDot (sqC a b B Q) (matVec Q x1) := by
        rw [vecDot_matVec, hQsym, vecDot_comm]
      rw [hsym, CRing.add_assoc, ← CRing.add_assoc (CRing.mul (sqLam b Q) (vecDot (sqC a b B Q) (matVec Q x1))),
          ← CRing.two_mul, ← CRing.mul_assoc]
    have hcQv : vecDot (sqC a b B Q) (matVec Q v) =
        CRing.add (CRing.mul (sqLam b Q) (vecDot (sqC a b B Q) (matVec Q x1)))
                  (vecDot (sqC a b B Q) (matVec Q (sqC a b B Q))) := by
      unfold v
      rw [matVec_add, matVec_scale, vecDot_add_right, vecDot_scale_right]
    rw [hvQv, hcQv, CRing.left_distrib, CRing.add_assoc (CRing.mul (sqLam b Q) (sqLam b Q)),
        CRing.add_comm (CRing.mul (sqLam b Q) (sqLam b Q)), CRing.add_sub_cancel,
        CRing.add_assoc, ← CRing.two_mul]
  unfold sqGamma
  dsimp only
  rw [htrQJ, h2gamma, ← CRing.mul_assoc, CField.inv_mul_cancel CRing.two CField.two_ne_zero, CRing.one_mul]

/-- Closed-form recovery of `x_1` from `beta != 0`, `gamma != 0`, or `J = 0`! -/
theorem square_tail_x1_of_beta {u : Nat} (hu : 0 < u)
    (X Xinv : Mat u u F) (hX : IsMatInv X Xinv) (a b : Vec u F) :
    let Q := matMul (matTrans Xinv) Xinv
    let x1 := matCol X ⟨0, hu⟩
    let Y := tailY hu X b
    let B := matAdd (matMul Y (matTrans X)) (outer x1 b)
    let C := matAdd (outer (vecAdd a x1) (vecAdd a x1)) (matMul Y (matTrans Y))
    sqLam b Q ≠ CRing.zero → sqBeta a b B Q ≠ CRing.zero →
    vecScale (CField.inv (sqLam b Q))
      (vecSub (vecScale (CField.inv (sqBeta a b B Q)) (matVec (sqJ a b B C Q) (matVec Q b)))
              (sqC a b B Q)) = x1 := by
  intro Q x1 Y B C hlam hbeta
  have hJ := square_tail_J_rank1 hu X Xinv hX a b
  have hb := square_tail_beta_eq hu X Xinv hX a b
  rw [hJ, matVec_outer, ← hb]
  funext i
  unfold vecScale vecSub
  dsimp only
  rw [← CRing.mul_assoc, CField.inv_mul_cancel _ hbeta, CRing.one_mul]
  change CRing.mul (CField.inv (sqLam b Q))
    (CRing.sub (CRing.add (CRing.mul (sqLam b Q) (x1 i)) (sqC a b B Q i)) (sqC a b B Q i)) = x1 i
  rw [CRing.add_sub_cancel, ← CRing.mul_assoc, CField.inv_mul_cancel _ hlam, CRing.one_mul]

theorem square_tail_x1_of_gamma {u : Nat} (hu : 0 < u)
    (X Xinv : Mat u u F) (hX : IsMatInv X Xinv) (a b : Vec u F) :
    let Q := matMul (matTrans Xinv) Xinv
    let x1 := matCol X ⟨0, hu⟩
    let Y := tailY hu X b
    let B := matAdd (matMul Y (matTrans X)) (outer x1 b)
    let C := matAdd (outer (vecAdd a x1) (vecAdd a x1)) (matMul Y (matTrans Y))
    sqLam b Q ≠ CRing.zero → sqGamma a b B C Q ≠ CRing.zero →
    vecScale (CField.inv (sqLam b Q))
      (vecSub (vecScale (CField.inv (sqGamma a b B C Q)) (matVec (sqJ a b B C Q) (matVec Q (sqC a b B Q))))
              (sqC a b B Q)) = x1 := by
  intro Q x1 Y B C hlam hgamma
  have ⟨_, hQsym, _⟩ := gram_inv_of_matInv hX
  have hJ := square_tail_J_rank1 hu X Xinv hX a b
  have hg := square_tail_gamma_eq hu X Xinv hX a b
  have hsym : vecDot (vecAdd (vecScale (sqLam b Q) x1) (sqC a b B Q)) (matVec Q (sqC a b B Q)) =
              vecDot (sqC a b B Q) (matVec Q (vecAdd (vecScale (sqLam b Q) x1) (sqC a b B Q))) := by
    rw [vecDot_matVec, hQsym, vecDot_comm]
  rw [hJ, matVec_outer, hsym, ← hg]
  funext i
  unfold vecScale vecSub
  dsimp only
  rw [← CRing.mul_assoc, CField.inv_mul_cancel _ hgamma, CRing.one_mul]
  change CRing.mul (CField.inv (sqLam b Q))
    (CRing.sub (CRing.add (CRing.mul (sqLam b Q) (x1 i)) (sqC a b B Q i)) (sqC a b B Q i)) = x1 i
  rw [CRing.add_sub_cancel, ← CRing.mul_assoc, CField.inv_mul_cancel _ hlam, CRing.one_mul]

theorem square_tail_x1_of_J_zero {u : Nat} (hu : 0 < u)
    (X Xinv : Mat u u F) (hX : IsMatInv X Xinv) (a b : Vec u F) :
    let Q := matMul (matTrans Xinv) Xinv
    let x1 := matCol X ⟨0, hu⟩
    let Y := tailY hu X b
    let B := matAdd (matMul Y (matTrans X)) (outer x1 b)
    let C := matAdd (outer (vecAdd a x1) (vecAdd a x1)) (matMul Y (matTrans Y))
    sqLam b Q ≠ CRing.zero → sqJ a b B C Q = matZero u u →
    vecScale (CField.inv (sqLam b Q)) (vecNeg (sqC a b B Q)) = x1 := by
  intro Q x1 Y B C hlam hJ0
  have hJ := square_tail_J_rank1 hu X Xinv hX a b
  have hv0 : ∀ i : Fin u, vecAdd (vecScale (sqLam b Q) x1) (sqC a b B Q) i = CRing.zero := by
    intro i
    have hii := congrFun (congrFun (hJ.symm.trans hJ0) i) i
    unfold outer matZero at hii
    rcases CField.mul_eq_zero_iff.mp hii with h | h <;> exact h
  funext i
  unfold vecScale vecNeg
  have hvi := hv0 i
  unfold vecAdd vecScale at hvi
  have hneg : CRing.neg (sqC a b B Q i) = CRing.mul (sqLam b Q) (x1 i) := by
    rw [CRing.add_comm] at hvi
    exact (CRing.neg_eq_of_add_eq_zero hvi).symm
  rw [hneg, ← CRing.mul_assoc, CField.inv_mul_cancel _ hlam, CRing.one_mul]

/-- CORE IDENTITY 4 (Shift Operator `K_op = (B - x_1 b^T) Q = Y X^{-1}` and Three-Term Tail Recurrence):
    Recovers EVERY column `x_1, ..., x_u` of `X` from `(B, Q, b, x_1)`! -/
def sqKop {u : Nat} (B Q : Mat u u F) (b x1 : Vec u F) : Mat u u F :=
  matMul (matSub B (outer x1 b)) Q

theorem square_tail_Kop_mul_X {u : Nat} (hu : 0 < u)
    (X Xinv : Mat u u F) (hX : IsMatInv X Xinv) (b : Vec u F) :
    let Q := matMul (matTrans Xinv) Xinv
    let x1 := matCol X ⟨0, hu⟩
    let Y := tailY hu X b
    let B := matAdd (matMul Y (matTrans X)) (outer x1 b)
    matMul (sqKop B Q b x1) X = Y := by
  intro Q x1 Y B
  have ⟨_, _, hXtQX⟩ := gram_inv_of_matInv hX
  have hYXt : matMul Y (matTrans X) = matSub B (outer x1 b) := by
    unfold B; funext i j; exact (CRing.add_sub_cancel _ _).symm
  unfold sqKop
  rw [← hYXt, matMul_assoc, matMul_assoc, hXtQX, matMul_id_right]

/-- Three-term recurrence generating `x_1, x_2, ..., x_u`:
    `recTailCol K b x1 0 = x1`, `recTailCol K b x1 1 = K x1 - b`, `recTailCol K b x1 (t+2) = K x_{t+1} - x_t`. -/
def recTailCol {u : Nat} (K : Mat u u F) (b x1 : Vec u F) : Nat → Vec u F
  | 0 => x1
  | 1 => vecSub (matVec K x1) b
  | t + 2 => vecSub (matVec K (recTailCol K b x1 (t + 1))) (recTailCol K b x1 t)

theorem square_tail_recurrence_exact {u : Nat} (hu : 0 < u)
    (X Xinv : Mat u u F) (hX : IsMatInv X Xinv) (b : Vec u F) :
    ∀ (t : Nat) (ht : t < u),
      recTailCol (sqKop (matAdd (matMul (tailY hu X b) (matTrans X)) (outer (matCol X ⟨0, hu⟩) b))
                        (matMul (matTrans Xinv) Xinv) b (matCol X ⟨0, hu⟩))
                 b (matCol X ⟨0, hu⟩) t = matCol X ⟨t, ht⟩
  | 0, _ => rfl
  | 1, ht => by
    have hKX := square_tail_Kop_mul_X hu X Xinv hX b
    have hKcol : matVec (sqKop (matAdd (matMul (tailY hu X b) (matTrans X)) (outer (matCol X ⟨0, hu⟩) b))
                               (matMul (matTrans Xinv) Xinv) b (matCol X ⟨0, hu⟩))
                        (matCol X ⟨0, hu⟩) = matCol (tailY hu X b) ⟨0, hu⟩ := by
      rw [← matCol_mul, hKX]
    simp only [recTailCol]
    rw [hKcol]
    funext i
    unfold vecSub tailY matCol matAdd outer stdBasis
    rw [matMul_pathAdj_entry]
    have hnotpos : ¬ (0 < (⟨0, hu⟩ : Fin u).val) := by simp
    have hlt1 : (⟨0, hu⟩ : Fin u).val + 1 < u := ht
    rw [dite_F hnotpos, dite_T hlt1, CRing.zero_add, ite_T rfl, CRing.mul_one, CRing.add_sub_cancel]
  | r + 2, ht => by
    have hKX := square_tail_Kop_mul_X hu X Xinv hX b
    have hKcol : matVec (sqKop (matAdd (matMul (tailY hu X b) (matTrans X)) (outer (matCol X ⟨0, hu⟩) b))
                               (matMul (matTrans Xinv) Xinv) b (matCol X ⟨0, hu⟩))
                        (matCol X ⟨r + 1, by omega⟩) = matCol (tailY hu X b) ⟨r + 1, by omega⟩ := by
      rw [← matCol_mul, hKX]
    have ih1 := square_tail_recurrence_exact hu X Xinv hX b (r + 1) (by omega)
    have ih0 := square_tail_recurrence_exact hu X Xinv hX b r (by omega)
    simp only [recTailCol]
    rw [ih1, ih0, hKcol]
    funext i
    unfold vecSub tailY matCol matAdd outer stdBasis
    rw [matMul_pathAdj_entry]
    have hpos : 0 < (⟨r + 1, by omega⟩ : Fin u).val := by simp
    have hlt2 : (⟨r + 1, by omega⟩ : Fin u).val + 1 < u := ht
    have hne0 : (⟨r + 1, by omega⟩ : Fin u) ≠ ⟨0, hu⟩ := fun hc => by
      have hv : r + 1 = 0 := congrArg Fin.val hc; omega
    rw [dite_T hpos, dite_T hlt2, ite_F hne0, CRing.mul_zero, CRing.add_zero]
    have hprev : X i ⟨(⟨r + 1, by omega⟩ : Fin u).val - 1, by omega⟩ = X i ⟨r, by omega⟩ :=
      congrArg (X i) (Fin.ext (by simp))
    have hnext : X i ⟨(⟨r + 1, by omega⟩ : Fin u).val + 1, hlt2⟩ = X i ⟨r + 2, ht⟩ :=
      congrArg (X i) (Fin.ext (by simp))
    rw [hprev, hnext, CRing.add_comm, CRing.add_sub_cancel]

/-- FLAGSHIP END-TO-END THEOREM (Universal All-`(u, L)` Square-Tail Recovery & Uniqueness):
    For ALL `u >= 2`, `p >= 4` (so `L = p + u >= u + 4`, depth `K_sq = p + 2 = L - u + 2`),
    and ANY field `F` of characteristic != 2:
    Suppose `H1, H2 : Mat u (p + u) F` agree on all boundary moments `R_0 .. R_{K_sq}`,
    have invertible square tails `X1, X2`, and satisfy `lam != 0` and `(beta != 0 \/ gamma != 0 \/ J = 0)`.
    Then `H1 = H2` identically! (Constant depth `K = 6` when `p = 4`, i.e., `L = u + 4`.) -/
theorem universal_square_tail_uniqueness {u p : Nat} (hu : 2 ≤ u) (hp : 4 ≤ p)
    (H1 H2 : Mat u (p + u) F)
    (X1inv X2inv : Mat u u F)
    (hX1 : IsMatInv (tailMat H1) X1inv)
    (hX2 : IsMatInv (tailMat H2) X2inv)
    (hobs : ∀ k, k ≤ p + 2 → obsBlock (by omega : 0 < p + u) H1 k = obsBlock (by omega : 0 < p + u) H2 k)
    (hlam : sqLam (prefCol H1 ⟨p - 1, by omega⟩) (matMul (matTrans X1inv) X1inv) ≠ CRing.zero)
    (hreg :
      let Q1 := matMul (matTrans X1inv) X1inv
      let a1 := prefCol H1 ⟨p - 2, by omega⟩
      let b1 := prefCol H1 ⟨p - 1, by omega⟩
      let B1 := obsResB (obsBlock (by omega : 0 < p + u) H1) p
      let C1 := obsResC (obsBlock (by omega : 0 < p + u) H1) p
      sqBeta a1 b1 B1 Q1 ≠ CRing.zero ∨
      sqGamma a1 b1 B1 C1 Q1 ≠ CRing.zero ∨
      sqJ a1 b1 B1 C1 Q1 = matZero u u) :
    H1 = H2 := by
  have hu0 : 0 < u := by omega
  have hp0 : 0 < p := by omega
  have hp2 : 2 ≤ p := by omega
  have hL : 0 < p + u := by omega
  -- 1. First p columns match identically by Krylov prefix peeling!
  have hpref_all : ∀ (j : Fin (p + u)), j.val < p → matCol H1 j = matCol H2 j :=
    fun j hj => prefix_uniqueness_general hL H1 H2 p hobs j hj
  -- In particular a1 = a2 and b1 = b2!
  have ha_eq : prefCol H1 ⟨p - 2, by omega⟩ = prefCol H2 ⟨p - 2, by omega⟩ :=
    hpref_all ⟨p - 2, by omega⟩ (by dsimp only; omega)
  have hb_eq : prefCol H1 ⟨p - 1, by omega⟩ = prefCol H2 ⟨p - 1, by omega⟩ :=
    hpref_all ⟨p - 1, by omega⟩ (by dsimp only; omega)
  -- 2. Residuals (A, B, C) depend ONLY on obs 0 .. obs (p + 2) (since p >= 4 => 6 <= p + 2)!
  have hpeel_eq : ∀ j : Nat, j < p → peelCol (obsBlock hL H1) j = peelCol (obsBlock hL H2) j := by
    intro j hj
    rw [peelCol_exact hL H1 ⟨j, by omega⟩, peelCol_exact hL H2 ⟨j, by omega⟩]
    exact hpref_all ⟨j, by omega⟩ hj
  have hA_obs_eq : obsResA (obsBlock hL H1) p = obsResA (obsBlock hL H2) p := by
    unfold obsResA
    rw [hobs 4 (by omega)]
    congr 1; funext i j; simp only [matSum_entry]
    exact sumFin_congr p (fun k => by rw [hpeel_eq k.val k.isLt])
  have hB_obs_eq : obsResB (obsBlock hL H1) p = obsResB (obsBlock hL H2) p := by
    unfold obsResB
    rw [hobs 5 (by omega)]
    congr 1; funext i j; simp only [matSum_entry]
    exact sumFin_congr (p - 1) (fun k => by rw [hpeel_eq k.val (by omega), hpeel_eq (k.val + 1) (by omega)])
  have hC_obs_eq : obsResC (obsBlock hL H1) p = obsResC (obsBlock hL H2) p := by
    unfold obsResC; dsimp only
    rw [hobs 6 (by omega), hobs 4 (by omega), hpeel_eq 0 (by omega)]
    congr 1; funext i j; simp only [matSum_entry]
    refine sumFin_congr (p - 1) (fun k => ?_)
    have hk : knownHTCol (obsBlock hL H1) k.val = knownHTCol (obsBlock hL H2) k.val := by
      unfold knownHTCol
      by_cases hk0 : k.val = 0
      · rw [ite_T hk0, ite_T hk0, hpeel_eq 1 (by omega)]
      · rw [ite_F hk0, ite_F hk0, hpeel_eq (k.val - 1) (by omega), hpeel_eq (k.val + 1) (by omega)]
    rw [hk]
  -- 3. Therefore A1 = A2 => Q1 = Q2 (unique matrix inverse)!
  have hA1 := obsResA_eq hu0 hp0 H1
  have hA2 := obsResA_eq hu0 hp0 H2
  have hA_eq : matMul (tailMat H1) (matTrans (tailMat H1)) = matMul (tailMat H2) (matTrans (tailMat H2)) :=
    hA1.symm.trans (hA_obs_eq.trans hA2)
  have hQ1_inv := (gram_inv_of_matInv hX1).1
  have hQ2_inv := (gram_inv_of_matInv hX2).1
  rw [← hA_eq] at hQ2_inv
  have hQ_eq : matMul (matTrans X1inv) X1inv = matMul (matTrans X2inv) X2inv :=
    isMatInv_unique hQ1_inv hQ2_inv
  -- 4. Identify B1, B2 and C1, C2 with their tailY forms!
  have hB1 : obsResB (obsBlock hL H1) p =
      matAdd (matMul (tailY hu0 (tailMat H1) (prefCol H1 ⟨p - 1, by omega⟩)) (matTrans (tailMat H1)))
             (outer (matCol (tailMat H1) ⟨0, hu0⟩) (prefCol H1 ⟨p - 1, by omega⟩)) :=
    (obsResB_eq hu0 hp2 H1).trans (tailY_mul_trans_add hu0 (tailMat H1) (prefCol H1 ⟨p - 1, by omega⟩)).symm
  have hB2 : obsResB (obsBlock hL H2) p =
      matAdd (matMul (tailY hu0 (tailMat H2) (prefCol H2 ⟨p - 1, by omega⟩)) (matTrans (tailMat H2)))
             (outer (matCol (tailMat H2) ⟨0, hu0⟩) (prefCol H2 ⟨p - 1, by omega⟩)) :=
    (obsResB_eq hu0 hp2 H2).trans (tailY_mul_trans_add hu0 (tailMat H2) (prefCol H2 ⟨p - 1, by omega⟩)).symm
  have hC1 := obsResC_eq hu0 hp H1
  have hC2 := obsResC_eq hu0 hp H2
  -- 5. Recover x1 identically on both H1 and H2 via whichever branch of hreg holds!
  have hx1_eq : matCol (tailMat H1) ⟨0, hu0⟩ = matCol (tailMat H2) ⟨0, hu0⟩ := by
    rcases hreg with hbeta | hgamma | hJ0
    · have h1 := square_tail_x1_of_beta hu0 (tailMat H1) X1inv hX1 (prefCol H1 ⟨p - 2, by omega⟩) (prefCol H1 ⟨p - 1, by omega⟩) hlam (hB1 ▸ hbeta)
      have hlam2 : sqLam (prefCol H2 ⟨p - 1, by omega⟩) (matMul (matTrans X2inv) X2inv) ≠ CRing.zero := by
        rw [← hb_eq, ← hQ_eq]; exact hlam
      have hbeta2 : sqBeta (prefCol H2 ⟨p - 2, by omega⟩) (prefCol H2 ⟨p - 1, by omega⟩)
                           (obsResB (obsBlock hL H2) p) (matMul (matTrans X2inv) X2inv) ≠ CRing.zero := by
        rw [← ha_eq, ← hb_eq, ← hB_obs_eq, ← hQ_eq]; exact hbeta
      have h2 := square_tail_x1_of_beta hu0 (tailMat H2) X2inv hX2 (prefCol H2 ⟨p - 2, by omega⟩) (prefCol H2 ⟨p - 1, by omega⟩) hlam2 (hB2 ▸ hbeta2)
      rw [← h1, ← h2, ← hB1, ← hB2, ← hC1, ← hC2, ha_eq, hb_eq, hB_obs_eq, hC_obs_eq, hQ_eq]
    · have h1 := square_tail_x1_of_gamma hu0 (tailMat H1) X1inv hX1 (prefCol H1 ⟨p - 2, by omega⟩) (prefCol H1 ⟨p - 1, by omega⟩) hlam (hB1 ▸ hC1 ▸ hgamma)
      have hlam2 : sqLam (prefCol H2 ⟨p - 1, by omega⟩) (matMul (matTrans X2inv) X2inv) ≠ CRing.zero := by
        rw [← hb_eq, ← hQ_eq]; exact hlam
      have hgamma2 : sqGamma (prefCol H2 ⟨p - 2, by omega⟩) (prefCol H2 ⟨p - 1, by omega⟩)
                             (obsResB (obsBlock hL H2) p) (obsResC (obsBlock hL H2) p) (matMul (matTrans X2inv) X2inv) ≠ CRing.zero := by
        rw [← ha_eq, ← hb_eq, ← hB_obs_eq, ← hC_obs_eq, ← hQ_eq]; exact hgamma
      have h2 := square_tail_x1_of_gamma hu0 (tailMat H2) X2inv hX2 (prefCol H2 ⟨p - 2, by omega⟩) (prefCol H2 ⟨p - 1, by omega⟩) hlam2 (hB2 ▸ hC2 ▸ hgamma2)
      rw [← h1, ← h2, ← hB1, ← hB2, ← hC1, ← hC2, ha_eq, hb_eq, hB_obs_eq, hC_obs_eq, hQ_eq]
    · have h1 := square_tail_x1_of_J_zero hu0 (tailMat H1) X1inv hX1 (prefCol H1 ⟨p - 2, by omega⟩) (prefCol H1 ⟨p - 1, by omega⟩) hlam (hB1 ▸ hC1 ▸ hJ0)
      have hlam2 : sqLam (prefCol H2 ⟨p - 1, by omega⟩) (matMul (matTrans X2inv) X2inv) ≠ CRing.zero := by
        rw [← hb_eq, ← hQ_eq]; exact hlam
      have hJ0_2 : sqJ (prefCol H2 ⟨p - 2, by omega⟩) (prefCol H2 ⟨p - 1, by omega⟩)
                       (obsResB (obsBlock hL H2) p) (obsResC (obsBlock hL H2) p) (matMul (matTrans X2inv) X2inv) = matZero u u := by
        rw [← ha_eq, ← hb_eq, ← hB_obs_eq, ← hC_obs_eq, ← hQ_eq]; exact hJ0
      have h2 := square_tail_x1_of_J_zero hu0 (tailMat H2) X2inv hX2 (prefCol H2 ⟨p - 2, by omega⟩) (prefCol H2 ⟨p - 1, by omega⟩) hlam2 (hB2 ▸ hC2 ▸ hJ0_2)
      rw [← h1, ← h2, ← hB1, ← hB2, ha_eq, hb_eq, hB_obs_eq, hQ_eq]
  -- 6. Three-term recurrence recovers EVERY tail column identically => tailMat H1 = tailMat H2 => H1 = H2!
  funext i j
  by_cases hj : j.val < p
  · exact congrFun (hpref_all j hj) i
  · have ht : j.val - p < u := by omega
    have hr1 := square_tail_recurrence_exact hu0 (tailMat H1) X1inv hX1 (prefCol H1 ⟨p - 1, by omega⟩) (j.val - p) ht
    have hr2 := square_tail_recurrence_exact hu0 (tailMat H2) X2inv hX2 (prefCol H2 ⟨p - 1, by omega⟩) (j.val - p) ht
    have hrec_eq : matCol (tailMat H1) ⟨j.val - p, ht⟩ = matCol (tailMat H2) ⟨j.val - p, ht⟩ := by
      rw [← hr1, ← hr2, ← hB1, ← hB2, hb_eq, hB_obs_eq, hQ_eq, hx1_eq]
    have h1j : H1 i j = matCol (tailMat H1) ⟨j.val - p, ht⟩ i := by
      unfold matCol tailMat; exact congrArg (H1 i) (Fin.ext (by dsimp only; omega))
    have h2j : H2 i j = matCol (tailMat H2) ⟨j.val - p, ht⟩ i := by
      unfold matCol tailMat; exact congrArg (H2 i) (Fin.ext (by dsimp only; omega))
    rw [h1j, h2j, hrec_eq]

end SquareTailCore


-- ============================================================================
-- PART 6: Constructive All-(u, L) Zariski-Genericity Witness (ALL u >= 2, p >= 4)
-- ============================================================================

section GenericityWitness

variable {F : Type} [CField F]

/-- Explicit all-(u, L) integer witness `H_wit`:
    `h_1 .. h_{p-2} = 0`, `a = 2 e_1`, `b = e_1`, `X = I_u`! -/
def H_wit (u p : Nat) (_hu : 2 ≤ u) (_hp : 4 ≤ p) : Mat u (p + u) F :=
  fun i j =>
    if j.val = p - 2 ∧ i.val = 0 then CRing.two
    else if j.val = p - 1 ∧ i.val = 0 then CRing.one
    else if p ≤ j.val ∧ i.val + p = j.val then CRing.one
    else CRing.zero

/-- Theorem (Constructive All-`(u, L)` Nondegeneracy Witness):
    For EVERY `u >= 2`, `p >= 4` (`L = p + u >= u + 4`), and ANY field `F` of char != 2,
    `H_wit u p` has invertible tail `X = I_u` (`Q = I_u`), `lam = 2 != 0`, `beta = 2 != 0`, `gamma = 1 != 0`!
    Certifies that the Zariski-open regular locus of the Universal Square-Tail Theorem is
    strictly nonempty in EVERY admissible dimension `(u, L)`. -/
theorem constructive_all_u_L_genericity_witness (u p : Nat) (hu : 2 ≤ u) (hp : 4 ≤ p) :
    have hu0 : 0 < u := by omega
    let H : Mat u (p + u) F := H_wit u p hu hp
    let X := tailMat H
    let a := prefCol H ⟨p - 2, by omega⟩
    let b := prefCol H ⟨p - 1, by omega⟩
    let Q := matId (R := F) u
    let B := matAdd (matMul (tailY hu0 X b) (matTrans X)) (outer (matCol X ⟨0, hu0⟩) b)
    let C := matAdd (outer (vecAdd a (matCol X ⟨0, hu0⟩)) (vecAdd a (matCol X ⟨0, hu0⟩)))
                    (matMul (tailY hu0 X b) (matTrans (tailY hu0 X b)))
    X = matId u ∧
    IsMatInv X (matId u) ∧
    sqLam b Q = CRing.two ∧
    sqLam b Q ≠ CRing.zero ∧
    sqBeta a b B Q = CRing.two ∧
    sqBeta a b B Q ≠ CRing.zero ∧
    sqGamma a b B C Q = CRing.one ∧
    sqGamma a b B C Q ≠ CRing.zero := by
  intro hu0 H X a b Q B C
  have hX_id : X = matId u := by
    funext i t; unfold X tailMat H H_wit matId
    have h1 : ¬ (p + t.val = p - 2 ∧ i.val = 0) := by omega
    have h2 : ¬ (p + t.val = p - 1 ∧ i.val = 0) := by omega
    rw [ite_F h1, ite_F h2]
    by_cases hit : i = t
    · subst hit
      have h3 : p ≤ p + i.val ∧ i.val + p = p + i.val := ⟨by omega, by omega⟩
      rw [ite_T h3, ite_T rfl]
    · have h3 : ¬ (p ≤ p + t.val ∧ i.val + p = p + t.val) := by
        intro hc; exact hit (Fin.ext (by omega))
      rw [ite_F h3, ite_F hit]
  have ha_eq : a = vecScale CRing.two (stdBasis u ⟨0, hu0⟩) := by
    funext i; unfold a prefCol matCol H H_wit vecScale stdBasis
    by_cases hi0 : i.val = 0
    · have hieq : i = ⟨0, hu0⟩ := Fin.ext hi0
      have hc : p - 2 = p - 2 ∧ i.val = 0 := ⟨rfl, hi0⟩
      rw [ite_T hc, ite_T hieq, CRing.mul_one]
    · have hine : i ≠ ⟨0, hu0⟩ := fun hc => hi0 (congrArg Fin.val hc)
      have hc1 : ¬ (p - 2 = p - 2 ∧ i.val = 0) := by omega
      have hc2 : ¬ (p - 2 = p - 1 ∧ i.val = 0) := by omega
      have hc3 : ¬ (p ≤ p - 2 ∧ i.val + p = p - 2) := by omega
      rw [ite_F hc1, ite_F hc2, ite_F hc3, ite_F hine, CRing.mul_zero]
  have hb_eq : b = stdBasis u ⟨0, hu0⟩ := by
    funext i; unfold b prefCol matCol H H_wit stdBasis
    have hc1 : ¬ (p - 1 = p - 2 ∧ i.val = 0) := by omega
    have hc3 : ¬ (p ≤ p - 1 ∧ i.val + p = p - 1) := by omega
    rw [ite_F hc1]
    by_cases hi0 : i.val = 0
    · have hieq : i = ⟨0, hu0⟩ := Fin.ext hi0
      have hc2 : p - 1 = p - 1 ∧ i.val = 0 := ⟨rfl, hi0⟩
      rw [ite_T hc2, ite_T hieq]
    · have hine : i ≠ ⟨0, hu0⟩ := fun hc => hi0 (congrArg Fin.val hc)
      have hc2 : ¬ (p - 1 = p - 1 ∧ i.val = 0) := by omega
      rw [ite_F hc2, ite_F hc3, ite_F hine]
  have hXinv : IsMatInv X (matId u) := by
    rw [hX_id]; exact ⟨matMul_id_left _, matMul_id_left _⟩
  have hQ_eq : matMul (matTrans (matId (R := F) u)) (matId u) = Q := by
    rw [matMul_id_right]; funext i j; unfold matTrans Q matId
    by_cases h : j = i <;> (try subst h; simp) <;> simp [h, Ne.symm h]
  have hdot_e0 : vecDot (stdBasis (R := F) u ⟨0, hu0⟩) (stdBasis u ⟨0, hu0⟩) = CRing.one := by
    unfold vecDot stdBasis
    rw [sumFin_congr u (g := fun t => if t = ⟨0, hu0⟩ then (CRing.one : F) else CRing.zero)]
    · exact sumFin_ite_eq' u ⟨0, hu0⟩ (fun _ => CRing.one)
    · intro t; by_cases h : t = ⟨0, hu0⟩ <;> simp [h, CRing.one_mul, CRing.zero_mul]
  have hlam : sqLam b Q = CRing.two := by
    unfold sqLam Q; rw [matVec_id, hb_eq, hdot_e0]; rfl
  have hx1_eq : matCol X ⟨0, hu0⟩ = stdBasis u ⟨0, hu0⟩ := by
    rw [hX_id]; funext i; unfold matCol matId stdBasis; rfl
  have matTrans_id_aux : matTrans (matId (R := F) u) = matId u := by
    funext i j; unfold matTrans matId; by_cases h : j = i <;> (try subst h; simp) <;> simp [h, Ne.symm h]
  have hBe0 : matVec B (stdBasis u ⟨0, hu0⟩) =
      vecAdd (vecScale CRing.two (stdBasis u ⟨0, hu0⟩)) (stdBasis u ⟨1, hu⟩) := by
    have hBalt : B = matAdd (matAdd (matMul X (matMul (pathAdj u) (matTrans X)))
                                    (outer (matCol X ⟨0, hu0⟩) b))
                            (outer b (matCol X ⟨0, hu0⟩)) := tailY_mul_trans_add hu0 X b
    rw [hBalt, hX_id, matMul_id_left, matTrans_id_aux, matMul_id_right, hb_eq]
    rw [show matCol (matId (R := F) u) ⟨0, hu0⟩ = stdBasis u ⟨0, hu0⟩ by funext t; rfl]
    rw [matVec_matAdd, matVec_matAdd, matVec_stdBasis, matVec_outer, hdot_e0]
    funext i
    unfold vecAdd vecScale matCol pathAdj stdBasis
    have hT : (if i.val + 1 = 0 ∨ 0 + 1 = i.val then (CRing.one : F) else CRing.zero) =
              (if i = ⟨1, hu⟩ then CRing.one else CRing.zero) := by
      by_cases hi1 : i.val = 1
      · have heq : i = ⟨1, hu⟩ := Fin.ext hi1
        have hor : i.val + 1 = 0 ∨ 0 + 1 = i.val := Or.inr (by omega)
        rw [ite_T hor, ite_T heq]
      · have hne : i ≠ ⟨1, hu⟩ := fun hc => hi1 (congrArg Fin.val hc)
        have hnor : ¬ (i.val + 1 = 0 ∨ 0 + 1 = i.val) := by omega
        rw [ite_F hnor, ite_F hne]
    rw [hT, CRing.one_mul, CRing.add_assoc, ← CRing.two_mul, CRing.add_comm]
  have hc_eq : sqC a b B Q = vecNeg (stdBasis u ⟨1, hu⟩) := by
    unfold sqC Q; rw [matVec_id, hb_eq, hBe0, ha_eq]
    funext i; unfold vecSub vecAdd vecNeg
    rw [CRing.sub, CRing.neg_add, ← CRing.add_assoc, CRing.add_neg_cancel, CRing.zero_add]
  have hdot_e10 : vecDot (stdBasis (R := F) u ⟨1, hu⟩) (stdBasis u ⟨0, hu0⟩) = CRing.zero := by
    unfold vecDot stdBasis
    have hne : (⟨1, hu⟩ : Fin u) ≠ ⟨0, hu0⟩ := fun hc => by have hv : (1 : Nat) = 0 := congrArg Fin.val hc; omega
    rw [sumFin_congr u (g := fun _ => (CRing.zero : F))]
    · exact sumFin_zero u
    · intro t; by_cases h : t = ⟨1, hu⟩
      · subst h; rw [ite_T rfl, ite_F hne, CRing.mul_zero]
      · rw [ite_F h, CRing.zero_mul]
  have hdot_e11 : vecDot (stdBasis (R := F) u ⟨1, hu⟩) (stdBasis u ⟨1, hu⟩) = CRing.one := by
    unfold vecDot stdBasis
    rw [sumFin_congr u (g := fun t => if t = ⟨1, hu⟩ then (CRing.one : F) else CRing.zero)]
    · exact sumFin_ite_eq' u ⟨1, hu⟩ (fun _ => CRing.one)
    · intro t; by_cases h : t = ⟨1, hu⟩ <;> simp [h, CRing.one_mul, CRing.zero_mul]
  have hbeta : sqBeta a b B Q = CRing.two := by
    have hb := square_tail_beta_eq hu0 X (matId u) hXinv a b
    rw [hQ_eq] at hb
    rw [hb]
    change vecDot (vecAdd (vecScale (sqLam b Q) (matCol X ⟨0, hu0⟩)) (sqC a b B Q)) (matVec Q b) = CRing.two
    rw [hlam, hc_eq, hx1_eq]
    unfold Q; rw [matVec_id, hb_eq, vecDot_add_left, vecDot_scale_left, hdot_e0, CRing.mul_one]
    have hneg0 : vecDot (vecNeg (stdBasis (R := F) u ⟨1, hu⟩)) (stdBasis u ⟨0, hu0⟩) = CRing.zero := by
      unfold vecDot vecNeg; rw [sumFin_congr u (g := fun t => CRing.neg (CRing.mul (stdBasis (R := F) u ⟨1, hu⟩ t) (stdBasis u ⟨0, hu0⟩ t))) (fun _ => CRing.neg_mul _ _),
        sumFin_neg, show sumFin u _ = vecDot (stdBasis (R := F) u ⟨1, hu⟩) (stdBasis u ⟨0, hu0⟩) from rfl, hdot_e10, CRing.neg_zero]
    rw [hneg0, CRing.add_zero]
  have hgamma : sqGamma a b B C Q = CRing.one := by
    have hg := square_tail_gamma_eq hu0 X (matId u) hXinv a b
    rw [hQ_eq] at hg
    rw [hg]
    change vecDot (sqC a b B Q) (matVec Q (vecAdd (vecScale (sqLam b Q) (matCol X ⟨0, hu0⟩)) (sqC a b B Q))) = CRing.one
    rw [hlam, hc_eq, hx1_eq]
    unfold Q; rw [matVec_id, vecDot_add_right, vecDot_scale_right]
    have hneg0 : vecDot (vecNeg (stdBasis (R := F) u ⟨1, hu⟩)) (stdBasis u ⟨0, hu0⟩) = CRing.zero := by
      unfold vecDot vecNeg; rw [sumFin_congr u (g := fun t => CRing.neg (CRing.mul (stdBasis (R := F) u ⟨1, hu⟩ t) (stdBasis u ⟨0, hu0⟩ t))) (fun _ => CRing.neg_mul _ _),
        sumFin_neg, show sumFin u _ = vecDot (stdBasis (R := F) u ⟨1, hu⟩) (stdBasis u ⟨0, hu0⟩) from rfl, hdot_e10, CRing.neg_zero]
    have hneg1 : vecDot (vecNeg (stdBasis (R := F) u ⟨1, hu⟩)) (vecNeg (stdBasis u ⟨1, hu⟩)) = CRing.one := by
      unfold vecDot vecNeg; rw [sumFin_congr u (g := fun t => CRing.mul (stdBasis (R := F) u ⟨1, hu⟩ t) (stdBasis u ⟨1, hu⟩ t)) (fun _ => CRing.neg_mul_neg _ _)]
      exact hdot_e11
    rw [hneg0, CRing.mul_zero, CRing.zero_add, hneg1]
  exact ⟨hX_id, hXinv, hlam, hlam ▸ CField.two_ne_zero, hbeta, hbeta ▸ CField.two_ne_zero, hgamma, hgamma ▸ CField.one_ne_zero⟩

end GenericityWitness


-- ============================================================================
-- PART 7: General-u Ordered-Domain Singular-Tail Kernel Annihilation (over Int)
-- ============================================================================

section GeneralKernelAnnihilation

instance : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hm := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hm; exact hm

theorem sumFin_sq_nonneg (n : Nat) (f : Fin n → Int) :
    0 ≤ sumFin n (fun i => f i * f i) := by
  induction n with
  | zero => simp [sumFin, CRing.zero]
  | succ k ih =>
    change 0 ≤ sumFin k (fun i => f i.castSucc * f i.castSucc) + f (Fin.last k) * f (Fin.last k)
    have h1 := ih (fun i => f i.castSucc)
    have h2 := int_sq_nonneg (f (Fin.last k))
    omega

theorem sumFin_sq_eq_zero (n : Nat) (f : Fin n → Int)
    (h : sumFin n (fun i => f i * f i) = 0) : ∀ i : Fin n, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    change sumFin k (fun i => f i.castSucc * f i.castSucc) + f (Fin.last k) * f (Fin.last k) = 0 at h
    have h1 := sumFin_sq_nonneg k (fun i => f i.castSucc)
    have h2 := int_sq_nonneg (f (Fin.last k))
    have hz1 : sumFin k (fun i => f i.castSucc * f i.castSucc) = 0 := by omega
    have hz2 : f (Fin.last k) * f (Fin.last k) = 0 := by omega
    intro i
    by_cases hi : i = Fin.last k
    · subst hi; rcases Int.mul_eq_zero.mp hz2 with h0 | h0 <;> exact h0
    · have hlt : i.val < k := by have := i.isLt; have : i.val ≠ k := fun hc => hi (Fin.ext hc); omega
      have hres := ih (fun t => f t.castSucc) hz1 ⟨i.val, hlt⟩
      exact hres

/-- Theorem (Universal All-`u` Ordered-Domain Singular-Tail Kernel Annihilation over `Int`, hence `Q`/`R`):
    For ANY `u >= 2`, ANY `X : Mat u u Int`, and ANY `a, b, n : Vec u Int`:
    if `n^T (X X^T) n = 0`, then `n^T x_t = 0` for EVERY column `t : Fin u`,
    and consequently `B n = (b^T n) x_1` and `C n = (a^T n)(a + x_1) + (b^T n)(b + x_2)`! -/
theorem general_u_kernel_annihilation {u : Nat} (hu : 2 ≤ u)
    (X : Mat u u Int) (a b n : Vec u Int)
    (hAn : vecDot n (matVec (matMul X (matTrans X)) n) = 0) :
    have hu0 : 0 < u := by omega
    let x1 := matCol X ⟨0, hu0⟩
    let x2 := matCol X ⟨1, hu⟩
    let Y := tailY hu0 X b
    let B := matAdd (matMul Y (matTrans X)) (outer x1 b)
    let C := matAdd (outer (vecAdd a x1) (vecAdd a x1)) (matMul Y (matTrans Y))
    (∀ t : Fin u, vecDot (matCol X t) n = 0) ∧
    matVec B n = vecScale (vecDot b n) x1 ∧
    matVec C n = vecAdd (vecScale (vecDot a n) (vecAdd a x1))
                        (vecScale (vecDot b n) (vecAdd b x2)) := by
  intro hu0 x1 x2 Y B C
  -- Rewrite n^T (X X^T) n = sum_t (x_t^T n)^2 = 0!
  have hXt_n : matVec (matTrans X) n = vecZero u := by
    have hquad : vecDot n (matVec (matMul X (matTrans X)) n) =
                 sumFin u (fun t => matVec (matTrans X) n t * matVec (matTrans X) n t) := by
      rw [matMul_vec, vecDot_matVec]; rfl
    rw [hquad] at hAn
    funext t
    exact sumFin_sq_eq_zero u (matVec (matTrans X) n) hAn t
  have hcols_zero : ∀ t : Fin u, vecDot (matCol X t) n = 0 := by
    intro t
    have ht := congrFun hXt_n t
    exact ht
  have hBn : matVec B n = vecScale (vecDot b n) x1 := by
    unfold B
    rw [matVec_matAdd, matMul_vec, hXt_n, matVec_zero, matVec_outer, vecAdd_zero_left]
  have hYt_n : matVec (matTrans Y) n = vecScale (vecDot b n) (stdBasis u ⟨0, hu0⟩) := by
    unfold Y tailY
    have htrans : matTrans (matAdd (matMul X (pathAdj u)) (outer b (stdBasis u ⟨0, hu0⟩))) =
                  matAdd (matMul (pathAdj u) (matTrans X)) (outer (stdBasis u ⟨0, hu0⟩) b) := by
      funext r c; unfold matTrans matAdd; congr 1
      · have hm := congrFun (congrFun (matTrans_mul X (pathAdj u)) r) c
        rw [pathAdj_sym] at hm; exact hm
      · exact congrFun (congrFun (matTrans_outer b (stdBasis u ⟨0, hu0⟩)) r) c
    rw [htrans, matVec_matAdd, matMul_vec, hXt_n, matVec_zero, matVec_outer, vecAdd_zero_left]
  have hY_e0 : matVec Y (stdBasis u ⟨0, hu0⟩) = vecAdd b x2 := by
    rw [matVec_stdBasis]
    funext i
    unfold Y tailY matCol matAdd outer stdBasis x2
    rw [matMul_pathAdj_entry]
    have hnotpos : ¬ (0 < (⟨0, hu0⟩ : Fin u).val) := by simp
    have hlt1 : (⟨0, hu0⟩ : Fin u).val + 1 < u := hu
    rw [dite_F hnotpos, dite_T hlt1, CRing.zero_add, ite_T rfl, CRing.mul_one, CRing.add_comm]
    rfl
  have hCn : matVec C n = vecAdd (vecScale (vecDot a n) (vecAdd a x1))
                                 (vecScale (vecDot b n) (vecAdd b x2)) := by
    unfold C
    rw [matVec_matAdd, matVec_outer, vecDot_add_left, hcols_zero ⟨0, hu0⟩,
        show (0 : Int) = CRing.zero from rfl, CRing.add_zero,
        matMul_vec, hYt_n, matVec_scale, hY_e0]
  exact ⟨hcols_zero, hBn, hCn⟩

end GeneralKernelAnnihilation

-- Axiom cleanliness audit on all new general all-(u, L) flagship theorems
#print axioms applyM_sym_general
#print axioms L4_eq
#print axioms L5_eq
#print axioms L6_eq
#print axioms worst_case_recovery_general
#print axioms prefix_uniqueness_general
#print axioms obsResA_eq
#print axioms obsResB_eq
#print axioms obsResC_eq
#print axioms square_tail_J_rank1
#print axioms square_tail_beta_eq
#print axioms square_tail_gamma_eq
#print axioms square_tail_recurrence_exact
#print axioms universal_square_tail_uniqueness
#print axioms constructive_all_u_L_genericity_witness
#print axioms general_u_kernel_annihilation

end SharedAxisGeneral
