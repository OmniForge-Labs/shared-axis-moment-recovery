import SharedAxisAllU

/-!
# Depth-Five Fiber Geometry, Partial Sixth-Order Recovery, and All-u Positive Obstructions
# — Standalone Core Lean 4 Formalization (v4.0.0)

Strictly standalone Core Lean 4 (v4.36.0):
  - ZERO Mathlib
  - ZERO `sorry` / `admit`
  - ZERO `native_decide`
  - ZERO custom axioms (verified by `#print axioms` and `lake env leanchecker --fresh`)

Formally certifies 23 principal algebraic theorems covering the pure-algebraic cores of
the v4.0.0 balanced-family extensions (`L = u + 4`) over arbitrary commutative rings
`CRing` and exact integers `Int` for ALL `u >= 1` / `u >= 2`:

  Part 1 — Exact `alpha_6` depth-five redundancy:
    1. `alpha6_eq_depth5` (`∀ u ≥ 1, L ≥ 3`, `CRing`)
    2. `alpha6_determined_by_R0_to_R5` (`∀ u ≥ 1, L ≥ 3`, `CRing`)

  Part 2 — Claim A quadric-pencil isotropy bijection & witness decomposition:
    3. `quadD_sym`, `quadE_sym` (`∀ u ≥ 1`, `CRing`)
    4. `quadric_isotropy_D_iff` (`Z_Y^T D Z_Y = 0 ↔ Y Y^T = A_5`, `∀ u ≥ 1`, `CRing`)
    5. `quadric_isotropy_E_iff` (`Z_Y^T E Z_Y = 0 ↔ Y T_{u+1} Y^T + a (Y e_0)^T + (Y e_0) a^T = B_5`)
    6. `pencil_at_witness_block_diag` (`D_0^2 = I` and `D_0 E_0 = diag(T_u, T_{u+1})`)

  Part 3 — Claim C `L_6`-free block conjugation, Krylov intertwining & unit witness:
    7. `matP_mul_matPInv` (`P P^{-1} = P^{-1} P = I_{2u}`)
    8. `claimC_block_conjugation` (`P^{-1} N P` block-upper-triangular with transpose-similar diagonal blocks)
    9. `claimC_W_conjugation` (`B Q = X M_u(z) X^{-1}`)
   10. `claimC_krylov_intertwining` (`K(B Q, b) = X K(M_u(z), z)`)
   11. `claimC_krylov_recovery` (`X = K(B Q, b) K(M_u(z), z)^{-1}`)
   12. `claimC_unit_witness_upper_tri` (`K(M_u(e_0), e_0)` is unit upper-triangular for ALL `u ≥ 1`)

  Part 4 — Claim D `GL_u`-equivariance of the reduced depth-five map:
   13. `reduced_depth5_GL_equivariant` (`A_5(G Y) = G A_5 G^T`, `B_5(G a, G Y) = G B_5 G^T`, `(G Y) e_0 = G (Y e_0)`)

  Part 5 — Claim E unified all-`u ≥ 2` strictly positive integer Householder obstructions:
   14. `claimE_all_entries_pos` & `claimE_distinct` (`H_E, H'_E > 0`, `H_E ≠ H'_E` for ALL `u ≥ 2`)
   15. `claimE_X_explicit_inv` & `claimE_Xprime_explicit_inv` (exact integer adjugates, `det ≠ 0` ∀ `u ≥ 2`)
   16. `claimE_preserves_R0_to_R5_m6_alpha6` (ambient `obsBlock k` ∀ `k ≤ 5`, `m_6`, `alpha_6` match ∀ `u ≥ 2`)
   17. `claimE_L6_gap_exact` (`(L_6(H_E) - L_6(H'_E))_{0,0} = 168 / 744 / 1224` ∀ `u ≥ 2`)
   18. `claimE_beta_cleared_exact` (`125 β = -75` at `u = 2`, `-475` for `u ≥ 3`)
   19. `claimE_S_eigenvector_v0_ne_zero` & `claimE_normal_eigenvector_identity` (`(5 n)^T v = (-4 - 5 t)(-2 t^2 + 3 t + 1) v_0` ∀ `u ≥ 2`)

  Part 6 — Positive-dimensional rank-1 strictly positive singular fibers (v4.1.0, ∀ `u ≥ 2`, `CRing`/`Int`):
   20. `rank1_A5_eq_scalar_outer` & `rank1_B5_eq_scalar_outer` (`A_5 = (x^T x) c c^T`, `B_5 = (x^T T_{u+1} x + 2 α x_0) c c^T`)
   21. `rank1_ambient_R0_to_R5_eq` (ambient `obsBlock k` ∀ `k ≤ 5` depends only on `(f(x), g(x))`)
   22. `rank1_all_u_positive_int_pair` (all-`u ≥ 2` strictly positive integer pair matching `R_0..R_5`, separating at `m_6`)

  Part 7 — All-`u ≥ 2` constructive unimodular Hankel-rank witness (v4.1.0, Remark 7.1, ∀ `CRing`):
   23. `hankel_witness_krylov_states` (exact ambient `V_0, V_1, V_2`, and `V_3[:, u-1], V_3[:, u]`)
   24. `hankel_minor_left_right_inv` (`D_u D_u^{-1} = D_u^{-1} D_u = I_{3u+5}` over ANY `CRing R`)
   25. `hankel_principal_minor_invertible` (principal `(3u+5)×(3u+5)` submatrix of `H_0 = [R_{i+j}]` is invertible over ANY `CRing R`)
-/

namespace SharedAxisDepthFive

open SharedAxisGeneral
open SharedAxisAllU

-- ============================================================================
-- PART 0: General Ring Helpers & Int CRing Bridges
-- ============================================================================

section Helpers

variable {R : Type} [CRing R]

def crNat : Nat → R
  | 0 => CRing.zero
  | n + 1 => CRing.add (crNat n) CRing.one

theorem crNat_two : crNat (R := R) 2 = CRing.two := by
  simp only [crNat, CRing.two, CRing.zero_add]

theorem matNeg_add {m n : Nat} (A B : Mat m n R) :
    matNeg (matAdd A B) = matAdd (matNeg A) (matNeg B) := by
  funext i j; exact CRing.neg_add (A i j) (B i j)

theorem matNeg_neg {m n : Nat} (A : Mat m n R) :
    matNeg (matNeg A) = A := by
  funext i j; exact CRing.neg_neg (A i j)

theorem matTrans_neg {m n : Nat} (A : Mat m n R) :
    matTrans (matNeg A) = matNeg (matTrans A) := rfl

theorem matAdd_neg_eq_zero_iff {m n : Nat} {A B : Mat m n R} :
    matAdd (matNeg A) B = matZero m n ↔ B = A := by
  constructor
  · intro h
    funext i j
    have hij := congrFun (congrFun h i) j
    unfold matAdd matNeg matZero at hij
    have h1 := congrArg (CRing.add (A i j)) hij
    rw [← CRing.add_assoc, CRing.add_neg_cancel, CRing.zero_add, CRing.add_zero] at h1
    exact h1
  · intro h; subst h
    funext i j; unfold matAdd matNeg matZero
    exact CRing.neg_add_cancel (B i j)

theorem matMul_zero_left {m k n : Nat} (B : Mat k n R) :
    matMul (matZero (R := R) m k) B = matZero m n := by
  funext i j; unfold matMul matZero
  rw [sumFin_congr k (g := fun _ => CRing.zero) (fun _ => CRing.zero_mul _)]
  exact sumFin_zero k

theorem matMul_zero_right {m k n : Nat} (A : Mat m k R) :
    matMul A (matZero (R := R) k n) = matZero m n := by
  funext i j; unfold matMul matZero
  rw [sumFin_congr k (g := fun _ => CRing.zero) (fun _ => CRing.mul_zero _)]
  exact sumFin_zero k

theorem matAdd_zero_left {m n : Nat} (A : Mat m n R) :
    matAdd (matZero m n) A = A := by
  funext i j; exact CRing.zero_add (A i j)

theorem matAdd_zero_right {m n : Nat} (A : Mat m n R) :
    matAdd A (matZero m n) = A := by
  funext i j; exact CRing.add_zero (A i j)

theorem matAdd_comm {m n : Nat} (A B : Mat m n R) :
    matAdd A B = matAdd B A := by
  funext i j; exact CRing.add_comm (A i j) (B i j)

theorem matAdd_assoc {m n : Nat} (A B C : Mat m n R) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact CRing.add_assoc (A i j) (B i j) (C i j)

theorem vecDot_stdBasis_left {n : Nat} (k : Fin n) (v : Vec n R) :
    vecDot (stdBasis n k) v = v k := by
  unfold vecDot stdBasis
  have hc : ∀ i : Fin n,
      CRing.mul (if i = k then (CRing.one : R) else CRing.zero) (v i) =
      if i = k then v i else CRing.zero := by
    intro i; by_cases h : i = k <;> simp [h, CRing.one_mul, CRing.zero_mul]
  rw [sumFin_congr n hc, sumFin_ite_eq']

theorem vecDot_stdBasis_right {n : Nat} (v : Vec n R) (k : Fin n) :
    vecDot v (stdBasis n k) = v k := by
  rw [vecDot_comm, vecDot_stdBasis_left]

theorem vecDot_vecZero_right {n : Nat} (v : Vec n R) :
    vecDot v (vecZero n) = CRing.zero := by
  unfold vecDot vecZero
  rw [sumFin_congr n (g := fun _ => CRing.zero) (fun _ => CRing.mul_zero _)]
  exact sumFin_zero n

theorem vecDot_vecZero_left {n : Nat} (v : Vec n R) :
    vecDot (vecZero n) v = CRing.zero := by
  rw [vecDot_comm, vecDot_vecZero_right]

theorem matVec_trans_col {u L : Nat} (H : Mat u L R) (v : Vec u R) (j : Fin L) :
    matVec (matTrans H) v j = vecDot v (matCol H j) := by
  unfold matVec matTrans vecDot matCol
  exact sumFin_congr u (fun i => CRing.mul_comm (H i j) (v i))

theorem sumFin_eq_cast {a b : Nat} (h : a = b) (f : Fin a → R) :
    sumFin a f = sumFin b (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

end Helpers

-- Clean `Int` bridges for `CRing Int`
private theorem crInt_zero : (CRing.zero : Int) = 0 := rfl
private theorem crInt_one : (CRing.one : Int) = 1 := rfl
private theorem crInt_add (a b : Int) : CRing.add a b = a + b := rfl
private theorem crInt_neg (a : Int) : CRing.neg a = -a := rfl
private theorem crInt_mul (a b : Int) : CRing.mul a b = a * b := rfl
private theorem crInt_sub (a b : Int) : CRing.sub a b = a - b := by
  unfold CRing.sub; rw [crInt_add, crInt_neg]; omega

private theorem sumFin_int_ite_eq' (n : Nat) (k : Fin n) (f : Fin n → Int) :
    sumFin (R := Int) n (fun i => if i = k then f i else 0) = f k :=
  sumFin_ite_eq' (R := Int) n k f

private theorem sumFin_int_add (n : Nat) (f g : Fin n → Int) :
    sumFin (R := Int) n (fun i => f i + g i) = sumFin (R := Int) n f + sumFin (R := Int) n g :=
  sumFin_add (R := Int) n f g

private theorem sumFin_int_sub (n : Nat) (f g : Fin n → Int) :
    sumFin (R := Int) n (fun i => f i - g i) = sumFin (R := Int) n f - sumFin (R := Int) n g := by
  have h : (fun i => f i - g i) = (fun i => CRing.sub (f i) (g i)) := by
    funext i; exact (crInt_sub (f i) (g i)).symm
  rw [h, sumFin_sub (R := Int) n f g, crInt_sub]


-- ============================================================================
-- PART 1: Exact `alpha_6` Depth-Five Redundancy (All u >= 1, L >= 3, CRing R)
-- ============================================================================

section Alpha6Redundancy

variable {R : Type} [CRing R]

/-- Principal Theorem 1 (`alpha_6` exact depth-five formula):
    For ALL `u >= 1`, `L >= 3`, and ANY `CRing R`,
    `alpha_6(H) = 5 + 4 h_1^T h_1 + h_2^T h_2 + 2 h_1^T h_3 + h_1^T L_4 h_1`. -/
theorem alpha6_eq_depth5 {u L : Nat} (hL3 : 3 ≤ L) (H : Mat u L R) :
    let hL : 0 < L := by omega
    let h1 := matCol H ⟨0, hL⟩
    let h2 := matCol H ⟨1, by omega⟩
    let h3 := matCol H ⟨2, by omega⟩
    alpha_val hL H 6 =
      CRing.add
        (CRing.add
          (CRing.add (crNat 5) (CRing.mul (crNat 4) (vecDot h1 h1)))
          (CRing.add (vecDot h2 h2) (CRing.mul (crNat 2) (vecDot h1 h3))))
        (vecDot h1 (matVec (L_block hL H 4) h1)) := by
  intro hL h1 h2 h3
  have h6 : (6 : Nat) = 3 + 3 := rfl
  rw [h6, alpha_val_eq_dot hL H 3 3, iterM_3_eSLast hL3 H, L4_eq hL H]
  unfold State.dot
  dsimp only
  rw [CRing.mul_zero, CRing.add_zero]
  let e0 : Vec L R := stdBasis L ⟨0, hL⟩
  let e2 : Vec L R := stdBasis L ⟨2, by omega⟩
  let y : Vec L R := matVec (matTrans H) h1
  have hy0 : y ⟨0, hL⟩ = vecDot h1 h1 := matVec_trans_col H h1 ⟨0, hL⟩
  have hy2 : y ⟨2, by omega⟩ = vecDot h1 h3 := matVec_trans_col H h1 ⟨2, by omega⟩
  have he0e0 : vecDot e0 e0 = CRing.one := by
    rw [vecDot_stdBasis_left]; unfold e0 stdBasis; simp
  have he2e2 : vecDot e2 e2 = CRing.one := by
    rw [vecDot_stdBasis_left]; unfold e2 stdBasis; simp
  have he0e2 : vecDot e0 e2 = CRing.zero := by
    rw [vecDot_stdBasis_left]; unfold e2 stdBasis
    have hne : (⟨0, hL⟩ : Fin L) ≠ ⟨2, by omega⟩ := fun hc => by
      have hv := congrArg Fin.val hc; dsimp only at hv; omega
    simp [hne]
  have he2e0 : vecDot e2 e0 = CRing.zero := by rw [vecDot_comm, he0e2]
  have he0y : vecDot e0 y = vecDot h1 h1 := by rw [vecDot_stdBasis_left, hy0]
  have hye0 : vecDot y e0 = vecDot h1 h1 := by rw [vecDot_comm, he0y]
  have he2y : vecDot e2 y = vecDot h1 h3 := by rw [vecDot_stdBasis_left, hy2]
  have hye2 : vecDot y e2 = vecDot h1 h3 := by rw [vecDot_comm, he2y]
  have hyy : vecDot y y = vecDot h1 (matVec (matMul H (matTrans H)) h1) := by
    change vecDot (matVec (matTrans H) h1) (matVec (matTrans H) h1) = _
    rw [vecDot_comm (matVec (matTrans H) h1), vecDot_matVec, matTrans_trans, vecDot_comm, ← matMul_vec]
  have hL4h1 : vecDot h1 (matVec (matAdd (matId u) (matMul H (matTrans H))) h1) =
               CRing.add (vecDot h1 h1) (vecDot y y) := by
    rw [matVec_matAdd, matVec_id, vecDot_add_right, hyy]
  have hww :
      vecDot (vecAdd (vecAdd (vecScale CRing.two e0) y) e2)
             (vecAdd (vecAdd (vecScale CRing.two e0) y) e2) =
      CRing.add (CRing.add (crNat 5) (CRing.mul (crNat 4) (vecDot h1 h1)))
                (CRing.add (CRing.mul (crNat 2) (vecDot h1 h3)) (vecDot y y)) := by
    simp only [vecDot_add_left, vecDot_add_right, vecDot_scale_left, vecDot_scale_right,
               he0e0, he0y, hye0, he0e2, he2e0, he2y, hye2, he2e2,
               CRing.mul_one, CRing.mul_zero, CRing.add_zero, CRing.zero_add,
               CRing.left_distrib]
    have h4eq : CRing.mul CRing.two CRing.two = crNat (R := R) 4 := by
      change CRing.mul (CRing.add CRing.one CRing.one) (CRing.add CRing.one CRing.one) =
             CRing.add (CRing.add (CRing.add (CRing.add CRing.zero CRing.one) CRing.one) CRing.one) CRing.one
      simp only [CRing.left_distrib, CRing.right_distrib, CRing.one_mul, CRing.zero_add, CRing.add_assoc]
    have h4add : CRing.add CRing.two CRing.two = crNat (R := R) 4 := by
      change CRing.add (CRing.add CRing.one CRing.one) (CRing.add CRing.one CRing.one) =
             CRing.add (CRing.add (CRing.add (CRing.add CRing.zero CRing.one) CRing.one) CRing.one) CRing.one
      simp only [CRing.zero_add, CRing.add_assoc]
    have h5eq : CRing.add (crNat (R := R) 4) CRing.one = crNat 5 := rfl
    have h4mul : ∀ x : R, CRing.add (CRing.mul CRing.two x) (CRing.mul CRing.two x) =
                          CRing.mul (crNat 4) x := by
      intro x; rw [← CRing.right_distrib, h4add]
    have h2mul : ∀ x : R, CRing.add x x = CRing.mul (crNat 2) x := by
      intro x; rw [crNat_two, CRing.two, CRing.right_distrib, CRing.one_mul]
    rw [h4eq]
    generalize vecDot h1 h1 = d1
    generalize vecDot h1 h3 = d3
    generalize vecDot y y = dyy
    calc CRing.add (CRing.add (CRing.add (crNat 4) (CRing.mul CRing.two d1))
                              (CRing.add (CRing.add (CRing.mul CRing.two d1) dyy) d3))
                   (CRing.add d3 CRing.one)
        = CRing.add (CRing.add (CRing.add (crNat 4) (CRing.mul CRing.two d1))
                               (CRing.add (CRing.mul CRing.two d1) dyy))
                    (CRing.add (CRing.add d3 d3) CRing.one) := by
            rw [← CRing.add_assoc (CRing.add (crNat 4) (CRing.mul CRing.two d1)),
                CRing.add_assoc _ d3 (CRing.add d3 CRing.one), ← CRing.add_assoc d3 d3 CRing.one]
      _ = CRing.add (CRing.add (CRing.add (crNat 4) (CRing.add (CRing.mul CRing.two d1) (CRing.mul CRing.two d1))) dyy)
                    (CRing.add (CRing.add d3 d3) CRing.one) := by
            rw [CRing.add_assoc (crNat 4), ← CRing.add_assoc (CRing.mul CRing.two d1) (CRing.mul CRing.two d1) dyy,
                ← CRing.add_assoc (crNat 4)]
      _ = CRing.add (CRing.add (CRing.add (crNat 4) (CRing.mul (crNat 4) d1)) dyy)
                    (CRing.add (CRing.mul (crNat 2) d3) CRing.one) := by
            rw [h4mul d1, h2mul d3]
      _ = CRing.add (CRing.add (CRing.add (crNat 4) CRing.one) (CRing.mul (crNat 4) d1))
                    (CRing.add (CRing.mul (crNat 2) d3) dyy) := by
            rw [CRing.add_comm (CRing.mul (crNat 2) d3) CRing.one]
            rw [CRing.add_four_swap (CRing.add (crNat 4) (CRing.mul (crNat 4) d1)) dyy CRing.one (CRing.mul (crNat 2) d3)]
            rw [CRing.add_comm dyy (CRing.mul (crNat 2) d3)]
            rw [CRing.add_assoc (crNat 4), CRing.add_comm (CRing.mul (crNat 4) d1) CRing.one, ← CRing.add_assoc (crNat 4)]
      _ = CRing.add (CRing.add (crNat 5) (CRing.mul (crNat 4) d1))
                    (CRing.add (CRing.mul (crNat 2) d3) dyy) := by rw [h5eq]
  change CRing.add (vecDot h1 h1) (CRing.add (vecDot h2 h2)
           (vecDot (vecAdd (vecAdd (vecScale CRing.two e0) y) e2)
                   (vecAdd (vecAdd (vecScale CRing.two e0) y) e2))) = _
  rw [hww, hL4h1]
  generalize crNat (R := R) 5 = c5
  generalize CRing.mul (crNat (R := R) 4) (vecDot h1 h1) = c4d1
  generalize CRing.mul (crNat (R := R) 2) (vecDot h1 h3) = c2d3
  generalize vecDot h1 h1 = d1
  generalize vecDot h2 h2 = d2
  generalize vecDot y y = dyy
  calc CRing.add d1 (CRing.add d2 (CRing.add (CRing.add c5 c4d1) (CRing.add c2d3 dyy)))
      = CRing.add d1 (CRing.add (CRing.add c5 c4d1) (CRing.add d2 (CRing.add c2d3 dyy))) := by
          rw [← CRing.add_assoc d2, CRing.add_comm d2 (CRing.add c5 c4d1), CRing.add_assoc (CRing.add c5 c4d1)]
    _ = CRing.add (CRing.add c5 c4d1) (CRing.add d1 (CRing.add (CRing.add d2 c2d3) dyy)) := by
          rw [← CRing.add_assoc d1, CRing.add_comm d1 (CRing.add c5 c4d1),
              CRing.add_assoc (CRing.add c5 c4d1), ← CRing.add_assoc d2 c2d3 dyy]
    _ = CRing.add (CRing.add c5 c4d1) (CRing.add (CRing.add d2 c2d3) (CRing.add d1 dyy)) := by
          rw [← CRing.add_assoc d1, CRing.add_comm d1 (CRing.add d2 c2d3), CRing.add_assoc (CRing.add d2 c2d3)]
    _ = CRing.add (CRing.add (CRing.add c5 c4d1) (CRing.add d2 c2d3)) (CRing.add d1 dyy) := by
          rw [← CRing.add_assoc]

theorem m3_eq_col0 {u L : Nat} (hL : 0 < L) (H : Mat u L R) :
    m_vec hL H 3 = matCol H ⟨0, hL⟩ := by
  funext i
  have h3 : (3 : Nat) = 2 + 1 := rfl
  rw [h3, m_vec_eq_dot, iterM_2_eS, iterM_1_eSLast]
  unfold State.dot eW
  rw [vecDot_vecZero_right, CRing.zero_mul, CRing.add_zero, vecDot_vecZero_left, CRing.zero_add,
      vecDot_stdBasis_right, CRing.zero_add]
  rfl

theorem m4_eq_col1 {u L : Nat} (hL2 : 2 ≤ L) (H : Mat u L R) :
    m_vec (by omega : 0 < L) H 4 = matCol H ⟨1, by omega⟩ := by
  funext i
  have h4 : (4 : Nat) = 2 + 2 := rfl
  rw [h4, m_vec_eq_dot, iterM_2_eS, iterM_2_eSLast hL2]
  unfold State.dot
  rw [vecDot_vecZero_right, CRing.zero_mul, CRing.add_zero, vecDot_vecZero_left, CRing.zero_add,
      vecDot_stdBasis_right, CRing.zero_add]
  rfl

theorem m5_eq_col2 {u L : Nat} (hL3 : 3 ≤ L) (H : Mat u L R) :
    let hL : 0 < L := by omega
    m_vec hL H 5 =
      vecAdd (vecAdd (matVec (L_block hL H 4) (matCol H ⟨0, hL⟩))
                     (vecScale CRing.two (matCol H ⟨0, hL⟩)))
             (matCol H ⟨2, by omega⟩) := by
  intro hL
  funext i
  have h5 : (5 : Nat) = 2 + 3 := rfl
  rw [h5, m_vec_eq_dot, iterM_2_eS, iterM_3_eSLast hL3, L4_eq hL H]
  unfold State.dot
  dsimp only
  rw [CRing.zero_mul, CRing.add_zero, vecDot_vecZero_left, CRing.zero_add,
      vecDot_stdBasis_left, vecDot_add_right, vecDot_add_right,
      vecDot_scale_right, vecDot_stdBasis_right, vecDot_stdBasis_right]
  have hH_dot : vecDot (matCol (matTrans H) i) (matVec (matTrans H) (matCol H ⟨0, hL⟩)) =
                matVec (matMul H (matTrans H)) (matCol H ⟨0, hL⟩) i := by
    rw [vecDot_matVec, matTrans_trans]
    change vecDot (matVec H (matCol (matTrans H) i)) (matCol H ⟨0, hL⟩) = _
    have hrow : matVec H (matCol (matTrans H) i) = matCol (matMul H (matTrans H)) i := rfl
    rw [hrow, vecDot_comm]
    unfold vecDot matCol matVec matMul matTrans
    refine sumFin_congr u (fun k => ?_)
    rw [CRing.mul_comm]
    congr 1
    exact sumFin_congr L (fun t => CRing.mul_comm (H k t) (H i t))
  rw [hH_dot]
  rw [matVec_matAdd, matVec_id]
  unfold vecAdd vecScale matCol matTrans
  generalize H i ⟨0, hL⟩ = a
  generalize matVec (matMul H (fun r k => H k r)) (fun r => H r ⟨0, hL⟩) i = b
  generalize H i ⟨2, by omega⟩ = c
  -- LHS: a + ((2 * a + b) + c) ; RHS: ((a + b) + 2 * a) + c
  rw [CRing.add_comm (CRing.mul CRing.two a) b, ← CRing.add_assoc a, ← CRing.add_assoc a b]

/-- Principal Theorem 2 (`alpha_6` determined purely by `R_0 .. R_5` for ALL `u >= 1, L >= 3`). -/
theorem alpha6_determined_by_R0_to_R5 {u L : Nat} (hL3 : 3 ≤ L) (H1 H2 : Mat u L R)
    (hR05 : ∀ k, k ≤ 5 → obsBlock (by omega : 0 < L) H1 k = obsBlock (by omega : 0 < L) H2 k) :
    alpha_val (by omega : 0 < L) H1 6 = alpha_val (by omega : 0 < L) H2 6 := by
  have hL : 0 < L := by omega
  have hL4 : L_block hL H1 4 = L_block hL H2 4 := congrArg Prod.fst (hR05 4 (by omega))
  have hm3 : m_vec hL H1 3 = m_vec hL H2 3 := congrArg (fun x => x.2.1) (hR05 3 (by omega))
  have hm4 : m_vec hL H1 4 = m_vec hL H2 4 := congrArg (fun x => x.2.1) (hR05 4 (by omega))
  have hm5 : m_vec hL H1 5 = m_vec hL H2 5 := congrArg (fun x => x.2.1) (hR05 5 (by omega))
  have hc0 : matCol H1 ⟨0, hL⟩ = matCol H2 ⟨0, hL⟩ := by
    rw [← m3_eq_col0 hL H1, ← m3_eq_col0 hL H2, hm3]
  have hc1 : matCol H1 ⟨1, by omega⟩ = matCol H2 ⟨1, by omega⟩ := by
    rw [← m4_eq_col1 (by omega) H1, ← m4_eq_col1 (by omega) H2, hm4]
  have hc2 : matCol H1 ⟨2, by omega⟩ = matCol H2 ⟨2, by omega⟩ := by
    rw [m5_eq_col2 hL3 H1, m5_eq_col2 hL3 H2, hL4, hc0] at hm5
    funext i
    exact CRing.add_left_cancel (congrFun hm5 i)
  rw [alpha6_eq_depth5 hL3 H1, alpha6_eq_depth5 hL3 H2, hL4, hc0, hc1, hc2]

end Alpha6Redundancy


-- ============================================================================
-- PART 2: Claim A — Quadric-Pencil Isotropy Bijection & Witness Decomposition
-- ============================================================================

section QuadricPencil

variable {R : Type} [CRing R]

/-- Block `(u + m) x (u + m)` matrix constructor `[[A, B], [C, D]]`. -/
def block22 {u m : Nat} (A : Mat u u R) (B : Mat u m R) (C : Mat m u R) (D : Mat m m R) :
    Mat (u + m) (u + m) R :=
  fun i j =>
    if hi : i.val < u then
      if hj : j.val < u then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - u, by omega⟩
    else
      if hj : j.val < u then C ⟨i.val - u, by omega⟩ ⟨j.val, hj⟩
      else D ⟨i.val - u, by omega⟩ ⟨j.val - u, by omega⟩

/-- Graph-chart matrix `Z_Y = [I_u; Y^T]` of size `(u + (u + 1)) x u`. -/
def graphZ {u : Nat} (Y : Mat u (u + 1) R) : Mat (u + (u + 1)) u R :=
  fun i j =>
    if hi : i.val < u then matId u ⟨i.val, hi⟩ j
    else Y j ⟨i.val - u, by omega⟩

/-- Quadric form `D = diag(-A_5, I_{u+1})` of size `(2u + 1) x (2u + 1)`. -/
def quadD {u : Nat} (A5 : Mat u u R) : Mat (u + (u + 1)) (u + (u + 1)) R :=
  block22 (matNeg A5) (matZero u (u + 1)) (matZero (u + 1) u) (matId (u + 1))

/-- Quadric form `E = [[-B_5, a e_0^T], [e_0 a^T, T_{u+1}]]` of size `(2u + 1) x (2u + 1)`. -/
def quadE {u : Nat} (a : Vec u R) (B5 : Mat u u R) : Mat (u + (u + 1)) (u + (u + 1)) R :=
  block22 (matNeg B5)
          (outer a (stdBasis (u + 1) ⟨0, by omega⟩))
          (outer (stdBasis (u + 1) ⟨0, by omega⟩) a)
          (pathAdj (u + 1))

theorem block22_mul {u m : Nat}
    (A1 : Mat u u R) (B1 : Mat u m R) (C1 : Mat m u R) (D1 : Mat m m R)
    (A2 : Mat u u R) (B2 : Mat u m R) (C2 : Mat m u R) (D2 : Mat m m R) :
    matMul (block22 A1 B1 C1 D1) (block22 A2 B2 C2 D2) =
      block22 (matAdd (matMul A1 A2) (matMul B1 C2))
              (matAdd (matMul A1 B2) (matMul B1 D2))
              (matAdd (matMul C1 A2) (matMul D1 C2))
              (matAdd (matMul C1 B2) (matMul D1 D2)) := by
  funext i j; unfold matMul
  rw [sumFin_add_split u m]
  by_cases hi : i.val < u <;> by_cases hj : j.val < u
  · unfold block22 matAdd
    simp only [hi, hj, dite_true]
    congr 1
    · refine sumFin_congr u (fun k => ?_); simp only [k.isLt, dite_true, Fin.eta]
    · refine sumFin_congr m (fun k => ?_)
      have hk : ¬ (u + k.val < u) := by omega
      have he : (⟨u + k.val - u, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
      simp only [hk, dite_false, he]
  · unfold block22 matAdd
    simp only [hi, hj, dite_true, dite_false]
    congr 1
    · refine sumFin_congr u (fun k => ?_); simp only [k.isLt, dite_true, Fin.eta]
    · refine sumFin_congr m (fun k => ?_)
      have hk : ¬ (u + k.val < u) := by omega
      have he : (⟨u + k.val - u, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
      simp only [hk, dite_false, he]
  · unfold block22 matAdd
    simp only [hi, hj, dite_true, dite_false]
    congr 1
    · refine sumFin_congr u (fun k => ?_); simp only [k.isLt, dite_true, Fin.eta]
    · refine sumFin_congr m (fun k => ?_)
      have hk : ¬ (u + k.val < u) := by omega
      have he : (⟨u + k.val - u, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
      simp only [hk, dite_false, he]
  · unfold block22 matAdd
    simp only [hi, hj, dite_false]
    congr 1
    · refine sumFin_congr u (fun k => ?_); simp only [k.isLt, dite_true, Fin.eta]
    · refine sumFin_congr m (fun k => ?_)
      have hk : ¬ (u + k.val < u) := by omega
      have he : (⟨u + k.val - u, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
      simp only [hk, dite_false, he]

theorem graphZ_quad_form {u : Nat}
    (M11 : Mat u u R) (M12 : Mat u (u + 1) R) (M21 : Mat (u + 1) u R) (M22 : Mat (u + 1) (u + 1) R)
    (Y : Mat u (u + 1) R) :
    matMul (matTrans (graphZ Y)) (matMul (block22 M11 M12 M21 M22) (graphZ Y)) =
      matAdd (matAdd M11 (matMul M12 (matTrans Y)))
             (matAdd (matMul Y M21) (matMul Y (matMul M22 (matTrans Y)))) := by
  funext i j
  unfold matMul matTrans matAdd
  have hinner_top : ∀ k : Fin u,
      sumFin (u + (u + 1)) (fun t => CRing.mul (block22 M11 M12 M21 M22 ⟨k.val, by omega⟩ t) (graphZ Y t j)) =
      CRing.add (M11 k j) (sumFin (u + 1) (fun r => CRing.mul (M12 k r) (Y j r))) := by
    intro k
    rw [sumFin_add_split u (u + 1)]
    congr 1
    · have hc : ∀ r : Fin u,
          CRing.mul (block22 M11 M12 M21 M22 ⟨k.val, by omega⟩ ⟨r.val, by omega⟩)
                    (graphZ Y ⟨r.val, by omega⟩ j) =
          CRing.mul (M11 k r) (if r = j then CRing.one else CRing.zero) := by
        intro r; unfold block22 graphZ matId
        simp only [k.isLt, r.isLt, dite_true, Fin.eta]
      rw [sumFin_congr u hc, sumFin_mul_delta u j (fun r => M11 k r)]
    · refine sumFin_congr (u + 1) (fun r => ?_)
      unfold block22 graphZ
      have hge : ¬ (u + r.val < u) := by omega
      simp only [k.isLt, hge, dite_true, dite_false, Fin.eta]
      have hr : (⟨u + r.val - u, by omega⟩ : Fin (u + 1)) = r := Fin.ext (by dsimp only; omega)
      rw [hr]
  have hinner_bot : ∀ k : Fin (u + 1),
      sumFin (u + (u + 1)) (fun t => CRing.mul (block22 M11 M12 M21 M22 ⟨u + k.val, by omega⟩ t) (graphZ Y t j)) =
      CRing.add (M21 k j) (sumFin (u + 1) (fun r => CRing.mul (M22 k r) (Y j r))) := by
    intro k
    rw [sumFin_add_split u (u + 1)]
    have hk_ge : ¬ (u + k.val < u) := by omega
    have hk_eq : (⟨u + k.val - u, by omega⟩ : Fin (u + 1)) = k := Fin.ext (by dsimp only; omega)
    congr 1
    · have hc : ∀ r : Fin u,
          CRing.mul (block22 M11 M12 M21 M22 ⟨u + k.val, by omega⟩ ⟨r.val, by omega⟩)
                    (graphZ Y ⟨r.val, by omega⟩ j) =
          CRing.mul (M21 k r) (if r = j then CRing.one else CRing.zero) := by
        intro r; unfold block22 graphZ matId
        simp only [hk_ge, r.isLt, dite_false, dite_true, hk_eq, Fin.eta]
      rw [sumFin_congr u hc, sumFin_mul_delta u j (fun r => M21 k r)]
    · refine sumFin_congr (u + 1) (fun r => ?_)
      unfold block22 graphZ
      have hr_ge : ¬ (u + r.val < u) := by omega
      have hr_eq : (⟨u + r.val - u, by omega⟩ : Fin (u + 1)) = r := Fin.ext (by dsimp only; omega)
      simp only [hk_ge, hr_ge, dite_false, hk_eq, hr_eq]
  rw [sumFin_add_split u (u + 1)]
  have htop :
      sumFin u (fun k =>
        CRing.mul (graphZ Y ⟨k.val, by omega⟩ i)
                  (sumFin (u + (u + 1)) (fun t => CRing.mul (block22 M11 M12 M21 M22 ⟨k.val, by omega⟩ t) (graphZ Y t j)))) =
      CRing.add (M11 i j) (sumFin (u + 1) (fun r => CRing.mul (M12 i r) (Y j r))) := by
    have hc : ∀ k : Fin u,
        CRing.mul (graphZ Y ⟨k.val, by omega⟩ i)
                  (sumFin (u + (u + 1)) (fun t => CRing.mul (block22 M11 M12 M21 M22 ⟨k.val, by omega⟩ t) (graphZ Y t j))) =
        if k = i then CRing.add (M11 k j) (sumFin (u + 1) (fun r => CRing.mul (M12 k r) (Y j r))) else CRing.zero := by
      intro k; rw [hinner_top k]; unfold graphZ matId; simp only [k.isLt, dite_true, Fin.eta]
      by_cases h : k = i <;> simp [h, CRing.one_mul, CRing.zero_mul]
    rw [sumFin_congr u hc, sumFin_ite_eq']
  have hbot :
      sumFin (u + 1) (fun k =>
        CRing.mul (graphZ Y ⟨u + k.val, by omega⟩ i)
                  (sumFin (u + (u + 1)) (fun t => CRing.mul (block22 M11 M12 M21 M22 ⟨u + k.val, by omega⟩ t) (graphZ Y t j)))) =
      CRing.add (sumFin (u + 1) (fun k => CRing.mul (Y i k) (M21 k j)))
                (sumFin (u + 1) (fun k => CRing.mul (Y i k) (sumFin (u + 1) (fun r => CRing.mul (M22 k r) (Y j r))))) := by
    rw [← sumFin_add]
    refine sumFin_congr (u + 1) (fun k => ?_)
    rw [hinner_bot k]
    unfold graphZ
    have hk_ge : ¬ (u + k.val < u) := by omega
    have hk_eq : (⟨u + k.val - u, by omega⟩ : Fin (u + 1)) = k := Fin.ext (by dsimp only; omega)
    simp only [hk_ge, dite_false, hk_eq, CRing.left_distrib]
  rw [htop, hbot]

/-- Principal Theorem 3 (`quadD` and `quadE` symmetry for all `u >= 1`, `CRing R`). -/
theorem quadD_sym {u : Nat} (A5 : Mat u u R) (hA : matTrans A5 = A5) :
    matTrans (quadD A5) = quadD A5 := by
  funext i j; unfold matTrans quadD block22 matNeg matZero matId
  by_cases hi : i.val < u <;> by_cases hj : j.val < u
  · simp only [hi, hj, dite_true]
    exact congrArg CRing.neg (congrFun (congrFun hA ⟨i.val, hi⟩) ⟨j.val, hj⟩)
  · simp only [hi, hj, dite_true, dite_false]
  · simp only [hi, hj, dite_true, dite_false]
  · simp only [hi, hj, dite_false]
    by_cases heq : j.val - u = i.val - u
    · have h1 : (⟨j.val - u, by omega⟩ : Fin (u + 1)) = ⟨i.val - u, by omega⟩ := Fin.ext heq
      rw [ite_T h1, ite_T h1.symm]
    · have h1 : (⟨j.val - u, by omega⟩ : Fin (u + 1)) ≠ ⟨i.val - u, by omega⟩ :=
        fun hc => heq (congrArg Fin.val hc)
      have h2 : (⟨i.val - u, by omega⟩ : Fin (u + 1)) ≠ ⟨j.val - u, by omega⟩ :=
        fun hc => h1 hc.symm
      rw [ite_F h1, ite_F h2]

theorem quadE_sym {u : Nat} (a : Vec u R) (B5 : Mat u u R) (hB : matTrans B5 = B5) :
    matTrans (quadE a B5) = quadE a B5 := by
  funext i j; unfold matTrans quadE block22 matNeg outer
  by_cases hi : i.val < u <;> by_cases hj : j.val < u
  · simp only [hi, hj, dite_true]
    exact congrArg CRing.neg (congrFun (congrFun hB ⟨i.val, hi⟩) ⟨j.val, hj⟩)
  · simp only [hi, hj, dite_true, dite_false]; exact CRing.mul_comm _ _
  · simp only [hi, hj, dite_true, dite_false]; exact CRing.mul_comm _ _
  · simp only [hi, hj, dite_false]
    exact congrFun (congrFun (pathAdj_sym (R := R) (u + 1)) ⟨i.val - u, by omega⟩) ⟨j.val - u, by omega⟩

/-- Principal Theorem 4 (Claim A — first quadric isotropy bijection `Z_Y^T D Z_Y = 0 ↔ Y Y^T = A_5`). -/
theorem quadric_isotropy_D_iff {u : Nat} (A5 : Mat u u R) (Y : Mat u (u + 1) R) :
    matMul (matTrans (graphZ Y)) (matMul (quadD A5) (graphZ Y)) = matZero u u ↔
    matMul Y (matTrans Y) = A5 := by
  unfold quadD
  rw [graphZ_quad_form, matMul_zero_left, matMul_zero_right, matAdd_zero_right,
      matAdd_zero_left, matMul_id_left]
  exact matAdd_neg_eq_zero_iff

/-- Principal Theorem 5 (Claim A — second quadric isotropy bijection
    `Z_Y^T E Z_Y = 0 ↔ Y T_{u+1} Y^T + a (Y e_0)^T + (Y e_0) a^T = B_5`). -/
theorem quadric_isotropy_E_iff {u : Nat} (a : Vec u R) (B5 : Mat u u R) (Y : Mat u (u + 1) R) :
    matMul (matTrans (graphZ Y)) (matMul (quadE a B5) (graphZ Y)) = matZero u u ↔
    matAdd (matMul Y (matMul (pathAdj (u + 1)) (matTrans Y)))
           (matAdd (outer a (matCol Y ⟨0, by omega⟩)) (outer (matCol Y ⟨0, by omega⟩) a)) = B5 := by
  unfold quadE
  rw [graphZ_quad_form]
  have h12 : matMul (outer a (stdBasis (u + 1) ⟨0, by omega⟩)) (matTrans Y) =
             outer a (matCol Y ⟨0, by omega⟩) := by
    funext i j; unfold matMul outer stdBasis matTrans matCol
    have hc : ∀ k : Fin (u + 1),
        CRing.mul (CRing.mul (a i) (if k = ⟨0, by omega⟩ then CRing.one else CRing.zero)) (Y j k) =
        if k = ⟨0, by omega⟩ then CRing.mul (a i) (Y j k) else CRing.zero := by
      intro k; by_cases h : k = ⟨0, by omega⟩
      · rw [ite_T h, ite_T h, CRing.mul_one]
      · rw [ite_F h, ite_F h, CRing.mul_zero, CRing.zero_mul]
    rw [sumFin_congr (u + 1) hc, sumFin_ite_eq']
  have h21 : matMul Y (outer (stdBasis (u + 1) ⟨0, by omega⟩) a) =
             outer (matCol Y ⟨0, by omega⟩) a := by
    funext i j; unfold matMul outer stdBasis matCol
    have hc : ∀ k : Fin (u + 1),
        CRing.mul (Y i k) (CRing.mul (if k = ⟨0, by omega⟩ then CRing.one else CRing.zero) (a j)) =
        if k = ⟨0, by omega⟩ then CRing.mul (Y i k) (a j) else CRing.zero := by
      intro k; by_cases h : k = ⟨0, by omega⟩
      · rw [ite_T h, ite_T h, CRing.one_mul]
      · rw [ite_F h, ite_F h, CRing.zero_mul, CRing.mul_zero]
    rw [sumFin_congr (u + 1) hc, sumFin_ite_eq']
  rw [h12, h21]
  have hrearr :
      matAdd (matAdd (matNeg B5) (outer a (matCol Y ⟨0, by omega⟩)))
             (matAdd (outer (matCol Y ⟨0, by omega⟩) a) (matMul Y (matMul (pathAdj (u + 1)) (matTrans Y)))) =
      matAdd (matNeg B5)
             (matAdd (matMul Y (matMul (pathAdj (u + 1)) (matTrans Y)))
                     (matAdd (outer a (matCol Y ⟨0, by omega⟩)) (outer (matCol Y ⟨0, by omega⟩) a))) := by
    funext i j; unfold matAdd
    generalize matNeg B5 i j = p
    generalize outer a (matCol Y ⟨0, by omega⟩) i j = q
    generalize outer (matCol Y ⟨0, by omega⟩) a i j = r
    generalize matMul Y (matMul (pathAdj (u + 1)) (matTrans Y)) i j = s
    rw [CRing.add_assoc p q, CRing.add_comm r s, ← CRing.add_assoc q s r, CRing.add_comm q s,
        CRing.add_assoc s q r]
  rw [hrearr]
  exact matAdd_neg_eq_zero_iff

/-- Principal Theorem 6 (Claim A — witness pencil `D_0^{-1} E_0 = diag(T_u, T_{u+1})` at `(a=0, Y_0=[I_u|0])`). -/
theorem pencil_at_witness_block_diag {u : Nat} :
    matMul (quadD (R := R) (matId u)) (quadD (matId u)) = matId (u + (u + 1)) ∧
    matMul (quadD (R := R) (matId u)) (quadE (vecZero u) (pathAdj u)) =
      block22 (pathAdj u) (matZero u (u + 1)) (matZero (u + 1) u) (pathAdj (u + 1)) := by
  have houter0L : outer (vecZero (R := R) u) (stdBasis (u + 1) ⟨0, by omega⟩) = matZero u (u + 1) := by
    funext i j; exact CRing.zero_mul _
  have houter0R : outer (stdBasis (R := R) (u + 1) ⟨0, by omega⟩) (vecZero u) = matZero (u + 1) u := by
    funext i j; exact CRing.mul_zero _
  have hnegZero : matNeg (matZero (R := R) (u + 1) u) = matZero (u + 1) u := by
    funext i j; exact CRing.neg_zero
  constructor
  · unfold quadD
    simp only [block22_mul, matMul_neg_right, matNeg_neg, hnegZero,
               matMul_id_right, matMul_zero_right,
               matAdd_zero_left, matAdd_zero_right]
    funext i j; unfold block22 matId matZero
    by_cases hi : i.val < u <;> by_cases hj : j.val < u
    · simp only [hi, hj, dite_true]
      by_cases h : i = j
      · subst h; simp
      · have h' : (⟨i.val, hi⟩ : Fin u) ≠ ⟨j.val, hj⟩ :=
          fun hc => h (Fin.ext (by have hv := congrArg Fin.val hc; exact hv))
        simp [h, h']
    · have hne : i ≠ j := fun hc => hj (hc ▸ hi)
      simp only [hi, hj, dite_true, dite_false, ite_F hne]
    · have hne : i ≠ j := fun hc => hi (hc.symm ▸ hj)
      simp only [hi, hj, dite_true, dite_false, ite_F hne]
    · simp only [hi, hj, dite_false]
      by_cases h : i = j
      · subst h; rw [ite_T rfl, ite_T rfl]
      · have h' : (⟨i.val - u, by omega⟩ : Fin (u + 1)) ≠ ⟨j.val - u, by omega⟩ :=
          fun hc => h (Fin.ext (by have hv := congrArg Fin.val hc; dsimp only at hv; omega))
        simp [h, h']
  · unfold quadD quadE
    rw [houter0L, houter0R]
    simp only [block22_mul, matMul_neg_left, matMul_neg_right, matNeg_neg, hnegZero,
               matMul_id_left, matMul_zero_left, matMul_zero_right,
               matAdd_zero_left, matAdd_zero_right]

end QuadricPencil


-- ============================================================================
-- PART 3: Claim C — L_6-Free Block Conjugation, Krylov Intertwining & Witness
-- ============================================================================

section PartialDepthSixRecovery

variable {R : Type} [CRing R]

/-- Observable `2u x 2u` matrix `N = [[Q B, -Q b e_0^T], [e_0 b^T, T_u]]`. -/
def matN {u : Nat} (hu : 0 < u) (Q B : Mat u u R) (b : Vec u R) : Mat (u + u) (u + u) R :=
  block22 (matMul Q B)
          (matNeg (outer (matVec Q b) (stdBasis u ⟨0, hu⟩)))
          (outer (stdBasis u ⟨0, hu⟩) b)
          (pathAdj u)

/-- Unipotent block shear `P = [[I_u, 0], [X^T, I_u]]` and its inverse `P^{-1} = [[I_u, 0], [-X^T, I_u]]`. -/
def matP {u : Nat} (X : Mat u u R) : Mat (u + u) (u + u) R :=
  block22 (matId u) (matZero u u) (matTrans X) (matId u)

def matPInv {u : Nat} (X : Mat u u R) : Mat (u + u) (u + u) R :=
  block22 (matId u) (matZero u u) (matNeg (matTrans X)) (matId u)

/-- Effective shifted path matrix `M_u(z) = T_u + e_0 z^T + z e_0^T`. -/
def matM {u : Nat} (hu : 0 < u) (z : Vec u R) : Mat u u R :=
  matAdd (pathAdj u) (matAdd (outer (stdBasis u ⟨0, hu⟩) z) (outer z (stdBasis u ⟨0, hu⟩)))

/-- Krylov matrix `K(D, v) = [v, D v, ..., D^{u-1} v]`. -/
def krylovMat {u : Nat} (D : Mat u u R) (v : Vec u R) : Mat u u R :=
  fun i j => matVec (matPow D j.val) v i

/-- Principal Theorem 7 (`P` and `P^{-1}` are exact two-sided inverses for all `u`, `CRing R`). -/
theorem matP_mul_matPInv {u : Nat} (X : Mat u u R) :
    matMul (matP X) (matPInv X) = block22 (matId u) (matZero u u) (matZero u u) (matId u) ∧
    matMul (matPInv X) (matP X) = block22 (matId u) (matZero u u) (matZero u u) (matId u) := by
  unfold matP matPInv
  constructor
  · simp only [block22_mul, matMul_id_left, matMul_id_right, matMul_zero_left, matMul_zero_right,
               matAdd_zero_left, matAdd_zero_right]
    have h0 : matAdd (matTrans X) (matNeg (matTrans X)) = matZero u u := by
      funext i j; exact CRing.add_neg_cancel _
    rw [h0]
  · simp only [block22_mul, matMul_id_left, matMul_id_right, matMul_zero_left, matMul_zero_right,
               matAdd_zero_left, matAdd_zero_right]
    have h0 : matAdd (matNeg (matTrans X)) (matTrans X) = matZero u u := by
      funext i j; exact CRing.neg_add_cancel _
    rw [h0]

/-- Helper: `A (u v^T) B = (A u) (B^T v)^T`. -/
private theorem matMul_outer_both {m k l n : Nat} (A : Mat m k R) (u : Vec k R) (v : Vec l R) (B : Mat l n R) :
    matMul A (matMul (outer u v) B) = outer (matVec A u) (matVec (matTrans B) v) := by
  rw [matMul_outer_left, matMul_outer_right]

/-- Principal Theorem 8 (Claim C — exact `2u x 2u` block conjugation `P^{-1} N P` for ALL `u >= 1`, `CRing R`). -/
theorem claimC_block_conjugation {u : Nat} (hu : 0 < u)
    (X Xinv : Mat u u R) (b : Vec u R)
    (hX_LR : matMul X Xinv = matId u) (hX_RL : matMul Xinv X = matId u) :
    let e0 := stdBasis (R := R) u ⟨0, hu⟩
    let z := matVec Xinv b
    let Q := matMul (matTrans Xinv) Xinv
    let B := matAdd (matMul X (matMul (pathAdj u) (matTrans X)))
                    (matAdd (outer b (matVec X e0)) (outer (matVec X e0) b))
    matMul (matPInv X) (matMul (matN hu Q B b) (matP X)) =
      block22
        (matMul (matTrans Xinv) (matMul (matAdd (pathAdj u) (outer e0 z)) (matTrans X)))
        (matNeg (outer (matVec Q b) e0))
        (matZero u u)
        (matAdd (pathAdj u) (outer z e0)) := by
  intro e0 z Q B
  have hXt_RL : matMul (matTrans X) (matTrans Xinv) = matId u := by
    rw [← matTrans_mul, hX_RL, matTrans_id]
  have hb_eq : matVec X z = b := by
    change matVec X (matVec Xinv b) = b
    rw [← matMul_vec, hX_LR, matVec_id]
  have hQb_eq : matVec Q b = matVec (matTrans Xinv) z := by
    change matVec (matMul (matTrans Xinv) Xinv) b = matVec (matTrans Xinv) (matVec Xinv b)
    rw [matMul_vec]
  have hXtQb : matVec (matTrans X) (matVec Q b) = z := by
    rw [hQb_eq, ← matMul_vec, hXt_RL, matVec_id]
  have hB_fact : B = matMul X (matMul (matM hu z) (matTrans X)) := by
    unfold B matM
    simp only [matMul_add_left, matMul_add_right, matMul_outer_both, matTrans_trans, hb_eq]
    congr 1; exact matAdd_comm _ _
  have hQB : matMul Q B = matMul (matTrans Xinv) (matMul (matM hu z) (matTrans X)) := by
    rw [hB_fact]
    change matMul (matMul (matTrans Xinv) Xinv) (matMul X (matMul (matM hu z) (matTrans X))) = _
    rw [matMul_assoc (matTrans Xinv), ← matMul_assoc Xinv X, hX_RL, matMul_id_left]
  have hTL :
      matAdd (matMul Q B) (matMul (matNeg (outer (matVec Q b) e0)) (matTrans X)) =
      matMul (matTrans Xinv) (matMul (matAdd (pathAdj u) (outer e0 z)) (matTrans X)) := by
    rw [hQB, matMul_neg_left, matMul_outer_left, matTrans_trans]
    have hZ : outer (matVec Q b) (matVec X e0) =
              matMul (matTrans Xinv) (matMul (outer z e0) (matTrans X)) := by
      rw [hQb_eq, matMul_outer_both, matTrans_trans]
    rw [hZ]
    unfold matM
    simp only [matMul_add_left, matMul_add_right]
    funext i j; unfold matAdd matNeg
    rw [CRing.add_assoc, CRing.add_assoc, CRing.add_neg_cancel, CRing.add_zero]
  have hBL_NP :
      matAdd (outer e0 b) (matMul (pathAdj u) (matTrans X)) =
      matMul (matAdd (pathAdj u) (outer e0 z)) (matTrans X) := by
    rw [matMul_add_left, matMul_outer_left, matTrans_trans, hb_eq, matAdd_comm]
  have hBR :
      matAdd (matMul (matNeg (matTrans X)) (matNeg (outer (matVec Q b) e0))) (pathAdj u) =
      matAdd (pathAdj u) (outer z e0) := by
    rw [matMul_neg_left, matMul_neg_right, matNeg_neg, matMul_outer_right, hXtQb, matAdd_comm]
  have hBL :
      matAdd (matMul (matNeg (matTrans X))
                     (matMul (matTrans Xinv) (matMul (matAdd (pathAdj u) (outer e0 z)) (matTrans X))))
             (matMul (matAdd (pathAdj u) (outer e0 z)) (matTrans X)) =
      matZero u u := by
    rw [matMul_neg_left, ← matMul_assoc (matTrans X), hXt_RL, matMul_id_left]
    funext i j; exact CRing.neg_add_cancel _
  unfold matPInv matN matP
  simp only [block22_mul, matMul_id_left, matMul_id_right, matMul_zero_left, matMul_zero_right,
             matAdd_zero_left, matAdd_zero_right]
  change block22 _ _ _ _ = block22 _ _ _ _
  rw [hTL, hBL_NP, hBL, hBR]

/-- Principal Theorem 9 (Claim C — similarity `W = B Q = X M_u(z) X^{-1}` for ALL `u >= 1`, `CRing R`). -/
theorem claimC_W_conjugation {u : Nat} (hu : 0 < u)
    (X Xinv : Mat u u R) (b : Vec u R)
    (hX_LR : matMul X Xinv = matId u) (hX_RL : matMul Xinv X = matId u) :
    let e0 := stdBasis (R := R) u ⟨0, hu⟩
    let z := matVec Xinv b
    let Q := matMul (matTrans Xinv) Xinv
    let B := matAdd (matMul X (matMul (pathAdj u) (matTrans X)))
                    (matAdd (outer b (matVec X e0)) (outer (matVec X e0) b))
    matMul B Q = matMul X (matMul (matM hu z) Xinv) := by
  intro e0 z Q B
  have hXt_RL : matMul (matTrans X) (matTrans Xinv) = matId u := by
    rw [← matTrans_mul, hX_RL, matTrans_id]
  have hb_eq : matVec X z = b := by
    change matVec X (matVec Xinv b) = b
    rw [← matMul_vec, hX_LR, matVec_id]
  have hB_fact : B = matMul X (matMul (matM hu z) (matTrans X)) := by
    unfold B matM
    simp only [matMul_add_left, matMul_add_right, matMul_outer_both, matTrans_trans, hb_eq]
    congr 1; exact matAdd_comm _ _
  rw [hB_fact]
  change matMul (matMul X (matMul (matM hu z) (matTrans X))) (matMul (matTrans Xinv) Xinv) = _
  rw [matMul_assoc X, matMul_assoc (matM hu z), ← matMul_assoc (matTrans X), hXt_RL, matMul_id_left]

theorem matPow_conj {u : Nat} (X Xinv M : Mat u u R)
    (hX_LR : matMul X Xinv = matId u) (hX_RL : matMul Xinv X = matId u) (k : Nat) :
    matPow (matMul X (matMul M Xinv)) k = matMul X (matMul (matPow M k) Xinv) := by
  induction k with
  | zero => simp only [matPow, matMul_id_left, hX_LR]
  | succ m ih =>
    simp only [matPow, ih]
    rw [matMul_assoc X, matMul_assoc M, ← matMul_assoc Xinv X, hX_RL, matMul_id_left, ← matMul_assoc M]

/-- Principal Theorem 10 (Claim C — exact Krylov intertwining `K(B Q, b) = X K(M_u(z), z)`). -/
theorem claimC_krylov_intertwining {u : Nat} (hu : 0 < u)
    (X Xinv : Mat u u R) (b : Vec u R)
    (hX_LR : matMul X Xinv = matId u) (hX_RL : matMul Xinv X = matId u) :
    let e0 := stdBasis (R := R) u ⟨0, hu⟩
    let z := matVec Xinv b
    let Q := matMul (matTrans Xinv) Xinv
    let B := matAdd (matMul X (matMul (pathAdj u) (matTrans X)))
                    (matAdd (outer b (matVec X e0)) (outer (matVec X e0) b))
    krylovMat (matMul B Q) b = matMul X (krylovMat (matM hu z) z) := by
  intro e0 z Q B
  have hW := claimC_W_conjugation hu X Xinv b hX_LR hX_RL
  funext i j
  unfold krylovMat
  change matVec (matPow (matMul B Q) j.val) b i = matCol (matMul X (krylovMat (matM hu z) z)) j i
  rw [hW, matPow_conj X Xinv (matM hu z) hX_LR hX_RL j.val, matCol_mul]
  rw [matMul_vec, matMul_vec]
  rfl

/-- Principal Theorem 11 (Claim C — exact rational recovery `X = K(B Q, b) K(M_u(z), z)^{-1}`). -/
theorem claimC_krylov_recovery {u : Nat} (hu : 0 < u)
    (X Xinv Kinv : Mat u u R) (b : Vec u R)
    (hX_LR : matMul X Xinv = matId u) (hX_RL : matMul Xinv X = matId u)
    (hK : matMul (krylovMat (matM hu (matVec Xinv b)) (matVec Xinv b)) Kinv = matId u) :
    let e0 := stdBasis (R := R) u ⟨0, hu⟩
    let Q := matMul (matTrans Xinv) Xinv
    let B := matAdd (matMul X (matMul (pathAdj u) (matTrans X)))
                    (matAdd (outer b (matVec X e0)) (outer (matVec X e0) b))
    matMul (krylovMat (matMul B Q) b) Kinv = X := by
  intro e0 Q B
  rw [claimC_krylov_intertwining hu X Xinv b hX_LR hX_RL, matMul_assoc, hK, matMul_id_right]

/-- Principal Theorem 12 (Claim C — universal unit upper-triangular witness `K(M_u(e_0), e_0)` for ALL `u >= 1`). -/
theorem claimC_unit_witness_upper_tri {u : Nat} (hu : 0 < u) :
    let e0 := stdBasis (R := R) u ⟨0, hu⟩
    let K := krylovMat (matM hu e0) e0
    ∀ (k : Fin u),
      K k k = CRing.one ∧ ∀ (i : Fin u), k.val < i.val → K i k = CRing.zero := by
  intro e0 K
  have hpow : ∀ k : Nat, (hk : k < u) →
      matVec (matPow (matM hu e0) k) e0 ⟨k, hk⟩ = CRing.one ∧
      ∀ (i : Fin u), k < i.val → matVec (matPow (matM hu e0) k) e0 i = CRing.zero := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [matPow, matVec_id]
      constructor
      · unfold e0 stdBasis; simp
      · intro i hi; unfold e0 stdBasis
        have hne : i ≠ ⟨0, hu⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        simp [hne]
    | succ m ih =>
      intro hmu
      have ⟨hm_diag, hm_below⟩ := ih (by omega)
      let v : Vec u R := matVec (matPow (matM hu e0) m) e0
      have hstep : matVec (matPow (matM hu e0) (m + 1)) e0 = matVec (matM hu e0) v := by
        simp only [matPow]; rw [matMul_vec]
      have hMv_entry : ∀ i : Fin u, 0 < i.val →
          matVec (matM hu e0) v i = matVec (pathAdj u) v i := by
        intro i hi
        unfold matM
        rw [matVec_matAdd, matVec_matAdd, matVec_outer]
        unfold vecAdd vecScale e0 stdBasis
        have hne : i ≠ ⟨0, hu⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        simp only [ite_F hne, CRing.mul_zero, CRing.add_zero]
      rw [hstep]
      constructor
      · rw [hMv_entry ⟨m + 1, hmu⟩ (by dsimp only; omega), matVec_pathAdj_entry]
        rw [dite_T (by dsimp only; omega : 0 < (⟨m + 1, hmu⟩ : Fin u).val)]
        have hprev : (⟨(⟨m + 1, hmu⟩ : Fin u).val - 1, by dsimp only; omega⟩ : Fin u) = ⟨m, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hprev]
        change CRing.add (matVec (matPow (matM hu e0) m) e0 ⟨m, by omega⟩) _ = CRing.one
        rw [hm_diag]
        by_cases hlt : (⟨m + 1, hmu⟩ : Fin u).val + 1 < u
        · rw [dite_T hlt]
          change CRing.add CRing.one (matVec (matPow (matM hu e0) m) e0 ⟨(⟨m + 1, hmu⟩ : Fin u).val + 1, hlt⟩) = CRing.one
          rw [hm_below ⟨(⟨m + 1, hmu⟩ : Fin u).val + 1, hlt⟩ (by dsimp only; omega), CRing.add_zero]
        · rw [dite_F hlt, CRing.add_zero]
      · intro i hi
        rw [hMv_entry i (by omega), matVec_pathAdj_entry]
        rw [dite_T (by omega : 0 < i.val)]
        change CRing.add (matVec (matPow (matM hu e0) m) e0 ⟨i.val - 1, by omega⟩) _ = CRing.zero
        rw [hm_below ⟨i.val - 1, by omega⟩ (by dsimp only; omega), CRing.zero_add]
        by_cases hlt : i.val + 1 < u
        · rw [dite_T hlt]
          exact hm_below ⟨i.val + 1, hlt⟩ (by dsimp only; omega)
        · rw [dite_F hlt]
  intro k
  exact hpow k.val k.isLt

end PartialDepthSixRecovery


-- ============================================================================
-- PART 4: Claim D — Full GL_u-Equivariance of Reduced Depth-Five Map
-- ============================================================================

section GLuEquivariance

variable {R : Type} [CRing R]

def redA5 {u : Nat} (Y : Mat u (u + 1) R) : Mat u u R :=
  matMul Y (matTrans Y)

def redB5 {u : Nat} (a : Vec u R) (Y : Mat u (u + 1) R) : Mat u u R :=
  matAdd (matMul Y (matMul (pathAdj (u + 1)) (matTrans Y)))
         (matAdd (outer a (matCol Y ⟨0, by omega⟩)) (outer (matCol Y ⟨0, by omega⟩) a))

/-- Principal Theorem 13 (Claim D — full `GL_u`-equivariance of the reduced depth-five map for ALL `u >= 1`, `CRing R`). -/
theorem reduced_depth5_GL_equivariant {u : Nat}
    (G : Mat u u R) (a : Vec u R) (Y : Mat u (u + 1) R) :
    redA5 (matMul G Y) = matMul G (matMul (redA5 Y) (matTrans G)) ∧
    redB5 (matVec G a) (matMul G Y) = matMul G (matMul (redB5 a Y) (matTrans G)) ∧
    matCol (matMul G Y) ⟨0, by omega⟩ = matVec G (matCol Y ⟨0, by omega⟩) := by
  refine ⟨?_, ?_, rfl⟩
  · unfold redA5
    rw [matTrans_mul, matMul_assoc, matMul_assoc]
  · unfold redB5
    simp only [matMul_add_left, matMul_add_right, matTrans_mul, matMul_assoc,
               matMul_outer_both, matTrans_trans]
    rfl

end GLuEquivariance


-- ============================================================================
-- PART 5: Claim E — Unified All-u (u >= 2) Strictly Positive Integer Householder Family
-- ============================================================================

section AllUPositiveObstructions

private theorem matInt_scale25_cancel {m n : Nat} {A B : Mat m n Int}
    (h : matScale (25 : Int) A = matScale (25 : Int) B) : A = B := by
  funext i j
  have hij : 25 * A i j = 25 * B i j := congrFun (congrFun h i) j
  omega

def z5Vec (u : Nat) : Vec u Int :=
  fun i => if i.val = 0 then 6 else if i.val = 1 then 3 else if i.val = 2 then 10 else 0

def dVec (u : Nat) : Vec u Int :=
  fun i => if i.val = 0 then 1 else if i.val = 1 then -2 else 0

def R5Mat (u : Nat) : Mat u u Int :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then 3
    else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 4
    else if i.val = 1 ∧ j.val = 1 then -3
    else if i = j then 5
    else 0

def X_E (u : Nat) : Mat u u Int :=
  fun i j => if i = j then 25 else 20

def X'_E (u : Nat) : Mat u u Int :=
  fun i j =>
    if j.val = 0 then
      if i.val = 0 then 31 else if i.val = 1 then 32 else 28
    else if j.val = 1 then
      if i.val = 0 then 8 else if i.val = 1 then 1 else 4
    else
      if i = j then 25 else 20

def b_E (u : Nat) : Vec u Int :=
  fun i =>
    if u = 2 then
      if i.val = 0 then 42 else 39
    else
      if i.val = 0 then 82 else if i.val = 1 then 79 else if i.val = 2 then 86 else 76

def consCol {R : Type} {u : Nat} (b : Vec u R) (X : Mat u u R) : Mat u (u + 1) R :=
  fun i j => if hj : j.val = 0 then b i else X i ⟨j.val - 1, by omega⟩

def fiveOnes (u : Nat) : Vec u Int := fun _ => 5

def H_E (u : Nat) : Mat u (u + 4) Int :=
  buildBalancedH (fiveOnes u) (fiveOnes u) (b_E u) (consCol (b_E u) (X_E u))

def H'_E (u : Nat) : Mat u (u + 4) Int :=
  buildBalancedH (fiveOnes u) (fiveOnes u) (b_E u) (consCol (b_E u) (X'_E u))

/-- Principal Theorem 14a (Claim E — strict positivity of ALL entries of `H_E(u)` and `H'_E(u)` for ALL `u >= 2`). -/
theorem claimE_all_entries_pos {u : Nat} (_hu : 2 ≤ u) :
    (∀ (i : Fin u) (j : Fin (u + 4)), 1 ≤ H_E u i j) ∧
    (∀ (i : Fin u) (j : Fin (u + 4)), 1 ≤ H'_E u i j) := by
  have hb_pos : ∀ i : Fin u, 1 ≤ b_E u i := by
    intro i; unfold b_E
    by_cases h2 : u = 2
    · by_cases hi0 : i.val = 0 <;> simp [h2, hi0]
    · by_cases hi0 : i.val = 0
      · simp [h2, hi0]
      · by_cases hi1 : i.val = 1
        · simp [h2, hi1]
        · by_cases hi2 : i.val = 2 <;> simp [h2, hi0, hi1, hi2]
  have hX_pos : ∀ i j : Fin u, 1 ≤ X_E u i j := by
    intro i j; unfold X_E; by_cases h : i = j <;> simp [h]
  have hXp_pos : ∀ i j : Fin u, 1 ≤ X'_E u i j := by
    intro i j; unfold X'_E
    by_cases hj0 : j.val = 0
    · by_cases hi0 : i.val = 0
      · simp [hj0, hi0]
      · by_cases hi1 : i.val = 1 <;> simp [hj0, hi0, hi1]
    · by_cases hj1 : j.val = 1
      · by_cases hi0 : i.val = 0
        · simp [hj1, hi0]
        · by_cases hi1 : i.val = 1 <;> simp [hj1, hi0, hi1]
      · by_cases hij : i = j <;> simp [hj0, hj1, hij]
  constructor
  · intro i j; unfold H_E buildBalancedH fiveOnes consCol
    by_cases j0 : j.val = 0
    · simp [j0]
    · by_cases j1 : j.val = 1
      · simp [j1]
      · by_cases j2 : j.val = 2
        · simp [j2]; exact hb_pos i
        · by_cases j3 : j.val - 3 = 0
          · simp [j0, j1, j2, j3]; exact hb_pos i
          · simp [j0, j1, j2, j3]; exact hX_pos i _
  · intro i j; unfold H'_E buildBalancedH fiveOnes consCol
    by_cases j0 : j.val = 0
    · simp [j0]
    · by_cases j1 : j.val = 1
      · simp [j1]
      · by_cases j2 : j.val = 2
        · simp [j2]; exact hb_pos i
        · by_cases j3 : j.val - 3 = 0
          · simp [j0, j1, j2, j3]; exact hb_pos i
          · simp [j0, j1, j2, j3]; exact hXp_pos i _

/-- Principal Theorem 14b (Claim E — strict distinctness `H_E(u) ≠ H'_E(u)` for ALL `u >= 2`). -/
theorem claimE_distinct {u : Nat} (hu : 2 ≤ u) : H_E u ≠ H'_E u := by
  intro heq
  have h04 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨4, by omega⟩
  have hL : H_E u ⟨0, by omega⟩ ⟨4, by omega⟩ = 25 := by
    unfold H_E buildBalancedH consCol X_E
    simp
  have hR : H'_E u ⟨0, by omega⟩ ⟨4, by omega⟩ = 31 := by
    unfold H'_E buildBalancedH consCol X'_E; simp
  rw [hL, hR] at h04
  omega

private theorem sumFin_int_const (n : Nat) (c : Int) :
    sumFin (R := Int) n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin, crInt_zero]
  | succ k ih =>
    change sumFin (R := Int) k (fun _ => c) + c = ((k + 1 : Nat) : Int) * c
    rw [ih]
    have hnat : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
    rw [hnat, Int.add_mul, Int.one_mul]

private theorem sumFin_int_support2 {u : Nat} (hu : 2 ≤ u) (f : Fin u → Int)
    (hzero : ∀ k : Fin u, 2 ≤ k.val → f k = 0) :
    sumFin (R := Int) u f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  have hsplit := sumFin_eq_cast (R := Int) (by omega : u = 2 + (u - 2)) f
  rw [hsplit, sumFin_add_split (R := Int) 2 (u - 2)]
  have htail : sumFin (R := Int) (u - 2) (fun k => f ⟨2 + k.val, by have := k.isLt; omega⟩) = 0 := by
    rw [sumFin_congr (R := Int) (u - 2) (g := fun _ => (0 : Int))
          (fun k => hzero ⟨2 + k.val, by have := k.isLt; omega⟩ (by dsimp only; omega))]
    exact sumFin_zero (R := Int) (u - 2)
  rw [htail]
  change (0 + f ⟨0, by omega⟩ + f ⟨1, by omega⟩) + 0 = f ⟨0, by omega⟩ + f ⟨1, by omega⟩
  omega

private theorem sumFin_int_support3 {u : Nat} (hu : 3 ≤ u) (f : Fin u → Int)
    (hzero : ∀ k : Fin u, 3 ≤ k.val → f k = 0) :
    sumFin (R := Int) u f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  have hsplit := sumFin_eq_cast (R := Int) (by omega : u = 3 + (u - 3)) f
  rw [hsplit, sumFin_add_split (R := Int) 3 (u - 3)]
  have htail : sumFin (R := Int) (u - 3) (fun k => f ⟨3 + k.val, by have := k.isLt; omega⟩) = 0 := by
    rw [sumFin_congr (R := Int) (u - 3) (g := fun _ => (0 : Int))
          (fun k => hzero ⟨3 + k.val, by have := k.isLt; omega⟩ (by dsimp only; omega))]
    exact sumFin_zero (R := Int) (u - 3)
  rw [htail]
  change (0 + f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩) + 0 =
         f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩
  omega

theorem claimE_five_Xprime_eq {u : Nat} (hu : 2 ≤ u) :
    matScale (5 : Int) (X'_E u) = matMul (X_E u) (R5Mat u) := by
  funext i j
  change 5 * X'_E u i j = sumFin (R := Int) u (fun k => X_E u i k * R5Mat u k j)
  by_cases hj0 : j.val = 0
  · rw [sumFin_int_support2 hu]
    · unfold X'_E X_E R5Mat
      by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1
      · omega
      · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi0
        have h1 : i ≠ ⟨1, by omega⟩ := fun hc => hi1 (congrArg Fin.val hc)
        simp [hj0, h0]
      · have h0 : i ≠ ⟨0, by omega⟩ := fun hc => hi0 (congrArg Fin.val hc)
        have h1 : i = ⟨1, by omega⟩ := Fin.ext hi1
        simp [hj0, h1]
      · have h0 : i ≠ ⟨0, by omega⟩ := fun hc => hi0 (congrArg Fin.val hc)
        have h1 : i ≠ ⟨1, by omega⟩ := fun hc => hi1 (congrArg Fin.val hc)
        simp [hj0, hi0, hi1, h0, h1]
    · intro k hk; unfold R5Mat
      have hk0 : k.val ≠ 0 := by omega
      have hk1 : k.val ≠ 1 := by omega
      have hkj : k ≠ j := fun hc => by have hv := congrArg Fin.val hc; omega
      simp [hk0, hk1, hkj]
  · by_cases hj1 : j.val = 1
    · rw [sumFin_int_support2 hu]
      · unfold X'_E X_E R5Mat
        by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1
        · omega
        · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi0
          have h1 : i ≠ ⟨1, by omega⟩ := fun hc => hi1 (congrArg Fin.val hc)
          simp [hj1, h0]
        · have h0 : i ≠ ⟨0, by omega⟩ := fun hc => hi0 (congrArg Fin.val hc)
          have h1 : i = ⟨1, by omega⟩ := Fin.ext hi1
          simp [hj1, h1]
        · have h0 : i ≠ ⟨0, by omega⟩ := fun hc => hi0 (congrArg Fin.val hc)
          have h1 : i ≠ ⟨1, by omega⟩ := fun hc => hi1 (congrArg Fin.val hc)
          simp [hj1, hi0, hi1, h0, h1]
      · intro k hk; unfold R5Mat
        have hk0 : k.val ≠ 0 := by omega
        have hk1 : k.val ≠ 1 := by omega
        have hkj : k ≠ j := fun hc => by have hv := congrArg Fin.val hc; omega
        simp [hk0, hk1, hkj]
    · have hcongr : ∀ k : Fin u,
          X_E u i k * R5Mat u k j = if k = j then X_E u i k * 5 else 0 := by
        intro k; unfold R5Mat
        by_cases hkj : k = j
        · subst hkj; simp [hj0, hj1]
        · simp [hj0, hj1, hkj]
      rw [sumFin_congr (R := Int) u hcongr, sumFin_int_ite_eq']
      unfold X'_E X_E
      by_cases hij : i = j <;> simp [hj0, hj1, hij]

theorem R5_sym {u : Nat} : matTrans (R5Mat u) = R5Mat u := by
  funext i j; unfold matTrans R5Mat
  by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
  by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1 <;>
  by_cases hij : i = j
  all_goals try omega
  all_goals try (subst hij; simp [hi0, hi1])
  all_goals try (have hji : j ≠ i := fun hc => hij hc.symm; simp [hi0, hj0, hi1, hj1, hij, hji])

theorem R5_sq {u : Nat} (hu : 2 ≤ u) : matMul (R5Mat u) (R5Mat u) = matScale (25 : Int) (matId u) := by
  funext i j
  change sumFin (R := Int) u (fun k => R5Mat u i k * R5Mat u k j) = 25 * (if i = j then (1 : Int) else 0)
  by_cases hi : i.val < 2
  · rw [sumFin_int_support2 hu]
    · unfold R5Mat
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1
      all_goals try omega
      · have hij : i = j := Fin.ext (by omega); simp [hj0, hij]
      · have hij : i ≠ j := fun hc => by have hv := congrArg Fin.val hc; omega
        simp [hi0, hj1, hij]
      · have hij : i ≠ j := fun hc => by have hv := congrArg Fin.val hc; omega
        have hi1 : i.val ≠ 1 := by omega
        have h0j : (⟨0, by omega⟩ : Fin u) ≠ j := fun hc => hj0 (congrArg Fin.val hc).symm
        have h1j : (⟨1, by omega⟩ : Fin u) ≠ j := fun hc => hj1 (congrArg Fin.val hc).symm
        simp [hi0, hj0, hj1, hij, h0j, h1j]
      · have hi1 : i.val = 1 := by omega
        have hij : i ≠ j := fun hc => by have hv := congrArg Fin.val hc; omega
        simp [hi1, hj0, hij]
      · have hi1 : i.val = 1 := by omega
        have hij : i = j := Fin.ext (by omega)
        simp [hj1, hij]
      · have hi1 : i.val = 1 := by omega
        have hij : i ≠ j := fun hc => by have hv := congrArg Fin.val hc; omega
        have h0j : (⟨0, by omega⟩ : Fin u) ≠ j := fun hc => hj0 (congrArg Fin.val hc).symm
        have h1j : (⟨1, by omega⟩ : Fin u) ≠ j := fun hc => hj1 (congrArg Fin.val hc).symm
        simp [hi1, hj0, hj1, hij, h0j, h1j]
    · intro k hk; unfold R5Mat
      have hk0 : k.val ≠ 0 := by omega
      have hk1 : k.val ≠ 1 := by omega
      have hik : i ≠ k := fun hc => by have hv := congrArg Fin.val hc; omega
      simp [hk0, hk1, hik]
  · have hi0 : i.val ≠ 0 := by omega
    have hi1 : i.val ≠ 1 := by omega
    have hc : ∀ k : Fin u, R5Mat u i k * R5Mat u k j = if k = i then 5 * R5Mat u i j else 0 := by
      intro k; unfold R5Mat
      by_cases hik : k = i
      · subst hik; simp [hi0, hi1]
      · have hne : i ≠ k := fun hc => hik hc.symm
        simp [hi0, hi1, hik, hne]
    rw [sumFin_congr (R := Int) u hc, sumFin_int_ite_eq']
    unfold R5Mat
    by_cases hij : i = j
    · subst hij; simp [hi0, hi1]
    · simp [hi0, hi1, hij]

/-- Principal Theorem 15 (Claim E — explicit exact integer adjugates proving `X_E(u)` and `X'_E(u)` invertible for ALL `u >= 2`). -/
def adjX_E (u : Nat) : Mat u u Int :=
  fun i j => if i = j then 1 + 4 * (u : Int) - 4 else -4

theorem claimE_X_explicit_inv {u : Nat} (_hu : 2 ≤ u) :
    matMul (X_E u) (adjX_E u) = matScale (5 * (1 + 4 * (u : Int))) (matId u) := by
  funext i j
  change sumFin (R := Int) u (fun k => X_E u i k * adjX_E u k j) =
         (5 * (1 + 4 * (u : Int))) * (if i = j then (1 : Int) else 0)
  have hdecomp : ∀ k : Fin u,
      X_E u i k * adjX_E u k j =
      ((-80 : Int) + (if k = i then (-20 : Int) else 0)) +
      (if k = j then (if i = j then 25 * (1 + 4 * (u : Int)) else 20 * (1 + 4 * (u : Int))) else 0) := by
    intro k; unfold X_E adjX_E
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki; subst hkj; simp; omega
    · subst hki
      have hij : k ≠ j := hkj
      simp [hij]
    · subst hkj
      have hik : i ≠ k := fun hc => hki hc.symm
      simp [hik, hki]; omega
    · have hik : i ≠ k := fun hc => hki hc.symm
      simp [hik, hki, hkj]
  rw [sumFin_congr (R := Int) u hdecomp, sumFin_int_add, sumFin_int_add,
      sumFin_int_const, sumFin_int_ite_eq', sumFin_int_ite_eq']
  by_cases hij : i = j
  · simp [hij]; omega
  · simp [hij]; omega

theorem claimE_Xprime_explicit_inv {u : Nat} (hu : 2 ≤ u) :
    matMul (X'_E u) (matMul (R5Mat u) (adjX_E u)) =
    matScale (25 * (1 + 4 * (u : Int))) (matId u) := by
  have h5 : matMul (matScale (5 : Int) (X'_E u)) (matMul (R5Mat u) (adjX_E u)) =
            matScale (5 * (25 * (1 + 4 * (u : Int)))) (matId u) := by
    rw [claimE_five_Xprime_eq hu, matMul_assoc, ← matMul_assoc (R5Mat u), R5_sq hu,
        matMul_scale_left, matMul_id_left, matMul_scale_right, claimE_X_explicit_inv hu]
    funext i j; unfold matScale matId
    by_cases hij : i = j
    · simp [hij, crInt_mul, crInt_one]; omega
    · simp [hij, crInt_mul, crInt_zero]
  rw [matMul_scale_left] at h5
  funext i j
  have hij : 5 * matMul (X'_E u) (matMul (R5Mat u) (adjX_E u)) i j =
             5 * (25 * (1 + 4 * (u : Int)) * (if i = j then (1 : Int) else 0)) := by
    have h0 := congrFun (congrFun h5 i) j
    change 5 * matMul (X'_E u) (matMul (R5Mat u) (adjX_E u)) i j =
           (5 * (25 * (1 + 4 * (u : Int)))) * (if i = j then (1 : Int) else 0) at h0
    by_cases hij' : i = j <;> simp [hij'] at h0 ⊢ <;> omega
  change matMul (X'_E u) (matMul (R5Mat u) (adjX_E u)) i j =
         25 * (1 + 4 * (u : Int)) * (if i = j then (1 : Int) else 0)
  omega

theorem claimE_R5_fixes_z5 {u : Nat} (hu : 2 ≤ u) :
    matVec (R5Mat u) (z5Vec u) = vecScale (5 : Int) (z5Vec u) := by
  funext i
  change sumFin (R := Int) u (fun k => R5Mat u i k * z5Vec u k) = 5 * z5Vec u i
  by_cases hi : i.val < 2
  · rw [sumFin_int_support2 hu]
    · unfold R5Mat z5Vec
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · have hi1 : i.val = 1 := by omega
        simp [hi1]
    · intro k hk; unfold R5Mat
      have hk0 : k.val ≠ 0 := by omega
      have hk1 : k.val ≠ 1 := by omega
      have hik : i ≠ k := fun hc => by have hv := congrArg Fin.val hc; omega
      simp [hk0, hk1, hik]
  · have hi0 : i.val ≠ 0 := by omega
    have hi1 : i.val ≠ 1 := by omega
    have hc : ∀ k : Fin u, R5Mat u i k * z5Vec u k = if k = i then 5 * z5Vec u i else 0 := by
      intro k; unfold R5Mat
      by_cases hki : k = i
      · subst hki; simp [hi0, hi1]
      · have hik : i ≠ k := fun hc => hki hc.symm
        simp [hi0, hi1, hki, hik]
    rw [sumFin_congr (R := Int) u hc, sumFin_int_ite_eq']

theorem claimE_X_z5_eq_5b {u : Nat} (hu : 2 ≤ u) :
    matVec (X_E u) (z5Vec u) = vecScale (5 : Int) (b_E u) := by
  funext i
  change sumFin (R := Int) u (fun k => X_E u i k * z5Vec u k) = 5 * b_E u i
  by_cases hu2 : u = 2
  · subst hu2
    rw [sumFin_int_support2 (by omega)]
    · unfold X_E z5Vec b_E
      by_cases hi0 : i.val = 0
      · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi0
        have h1 : i ≠ ⟨1, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        simp [h0]
      · have hi1 : i.val = 1 := by have := i.isLt; omega
        have h0 : i ≠ ⟨0, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        have h1 : i = ⟨1, by omega⟩ := Fin.ext hi1
        simp [h1]
    · intro k hk; have := k.isLt; omega
  · have hu3 : 3 ≤ u := by omega
    rw [sumFin_int_support3 hu3]
    · unfold X_E z5Vec b_E
      by_cases hi0 : i.val = 0
      · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi0
        have h1 : i ≠ ⟨1, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        have h2 : i ≠ ⟨2, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        simp [hu2, h0]
      · by_cases hi1 : i.val = 1
        · have h0 : i ≠ ⟨0, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
          have h1 : i = ⟨1, by omega⟩ := Fin.ext hi1
          have h2 : i ≠ ⟨2, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
          simp [hu2, h1]
        · by_cases hi2 : i.val = 2
          · have h0 : i ≠ ⟨0, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
            have h1 : i ≠ ⟨1, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
            have h2 : i = ⟨2, by omega⟩ := Fin.ext hi2
            simp [hu2, h2]
          · have h0 : i ≠ ⟨0, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
            have h1 : i ≠ ⟨1, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
            have h2 : i ≠ ⟨2, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
            simp [hu2, hi0, hi1, hi2, h0, h1, h2]
    · intro k hk; unfold z5Vec
      have hk0 : k.val ≠ 0 := by omega
      have hk1 : k.val ≠ 1 := by omega
      have hk2 : k.val ≠ 2 := by omega
      simp [hk0, hk1, hk2]

def M5Mat (u : Nat) (hu : 0 < u) : Mat u u Int :=
  matAdd (matScale (5 : Int) (pathAdj u))
         (matAdd (outer (stdBasis u ⟨0, hu⟩) (z5Vec u)) (outer (z5Vec u) (stdBasis u ⟨0, hu⟩)))

theorem claimE_R5_commutes_M5 {u : Nat} (hu : 2 ≤ u) :
    matMul (R5Mat u) (M5Mat u (by omega)) = matMul (M5Mat u (by omega)) (R5Mat u) := by
  have hM5d : matVec (M5Mat u (by omega)) (dVec u) = vecScale (-4 : Int) (dVec u) := by
    funext i
    change sumFin (R := Int) u (fun k => M5Mat u (by omega) i k * dVec u k) = -4 * dVec u i
    rw [sumFin_int_support2 hu]
    · unfold M5Mat matAdd matScale pathAdj outer stdBasis z5Vec dVec
      by_cases hi0 : i.val = 0
      · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi0
        have h1 : i ≠ ⟨1, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        simp [h0, crInt_add, crInt_mul, crInt_one, crInt_zero]
      · by_cases hi1 : i.val = 1
        · have h0 : i ≠ ⟨0, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
          have h1 : i = ⟨1, by omega⟩ := Fin.ext hi1
          simp [h1, crInt_add, crInt_mul, crInt_one, crInt_zero]
        · by_cases hi2 : i.val = 2
          · have h0 : i ≠ ⟨0, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
            have h1 : i ≠ ⟨1, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
            simp [hi2, h0, crInt_add, crInt_mul, crInt_one, crInt_zero]
          · have h0 : i ≠ ⟨0, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
            have h1 : i ≠ ⟨1, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
            have hne1 : ¬ (i.val + 1 = 0 ∨ 0 + 1 = i.val) := by omega
            have hne2 : ¬ (i.val + 1 = 1 ∨ 1 + 1 = i.val) := by omega
            have h0i : (⟨0, by omega⟩ : Fin u) ≠ i := fun hc => h0 hc.symm
            have h1i : (⟨1, by omega⟩ : Fin u) ≠ i := fun hc => h1 hc.symm
            have hne1' : ¬ (0 + 1 = i.val) := by omega
            have hne2' : ¬ (1 + 1 = i.val) := by omega
            simp [hi0, hi1, hi2, h0, hne1', hne2', crInt_add, crInt_mul, crInt_one, crInt_zero]
    · intro k hk; unfold dVec
      have hk0 : k.val ≠ 0 := by omega
      have hk1 : k.val ≠ 1 := by omega
      simp [hk0, hk1]
  have hR5_eq : R5Mat u = matSub (matScale (5 : Int) (matId u)) (matScale (2 : Int) (outer (dVec u) (dVec u))) := by
    funext i j; unfold R5Mat matSub matScale matId outer dVec
    rw [crInt_sub, crInt_mul, crInt_mul, crInt_mul]
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
    by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1 <;>
    by_cases hij : i = j
    all_goals try omega
    all_goals try (subst hij; simp [hi0, hi1, crInt_one])
    all_goals try (simp [hi0, hj0, hi1, hj1, hij, crInt_zero])
  have hM5_sym : matTrans (M5Mat u (by omega)) = M5Mat u (by omega) := by
    unfold M5Mat
    rw [matTrans_add, matTrans_scale, pathAdj_sym, matTrans_add, matTrans_outer, matTrans_outer,
        matAdd_comm (outer (z5Vec u) (stdBasis u ⟨0, by omega⟩))]
  rw [hR5_eq, matMul_sub_left, matMul_sub_right, matMul_scale_left, matMul_scale_right,
      matMul_id_left, matMul_id_right, matMul_scale_left, matMul_scale_right]
  congr 1; congr 1
  rw [matMul_outer_left, matMul_outer_right, hM5_sym, hM5d]
  funext i j; unfold outer vecScale
  change dVec u i * (-4 * dVec u j) = (-4 * dVec u i) * dVec u j
  rw [← Int.mul_assoc, Int.mul_comm (dVec u i) (-4), Int.mul_assoc]

theorem claimE_tail_AB_match {u : Nat} (hu : 2 ≤ u) :
    matMul (X_E u) (matTrans (X_E u)) = matMul (X'_E u) (matTrans (X'_E u)) ∧
    matAdd (matMul (X_E u) (matMul (pathAdj u) (matTrans (X_E u))))
           (matAdd (outer (b_E u) (matCol (X_E u) ⟨0, by omega⟩))
                   (outer (matCol (X_E u) ⟨0, by omega⟩) (b_E u))) =
    matAdd (matMul (X'_E u) (matMul (pathAdj u) (matTrans (X'_E u))))
           (matAdd (outer (b_E u) (matCol (X'_E u) ⟨0, by omega⟩))
                   (outer (matCol (X'_E u) ⟨0, by omega⟩) (b_E u))) := by
  have h25_mul : ∀ x : Int, 25 * x = 5 * (5 * x) := fun x => by omega
  have hA : matMul (X_E u) (matTrans (X_E u)) = matMul (X'_E u) (matTrans (X'_E u)) := by
    apply matInt_scale25_cancel
    have h25 : matScale (25 : Int) (matMul (X'_E u) (matTrans (X'_E u))) =
               matMul (matScale (5 : Int) (X'_E u)) (matTrans (matScale (5 : Int) (X'_E u))) := by
      rw [matTrans_scale, matMul_scale_left, matMul_scale_right]
      funext i j; exact h25_mul _
    rw [h25, claimE_five_Xprime_eq hu, matTrans_mul, R5_sym, matMul_assoc (X_E u),
        ← matMul_assoc (R5Mat u), R5_sq hu, matMul_scale_left, matMul_id_left, matMul_scale_right]
  have h5B : ∀ (X : Mat u u Int),
      matVec X (z5Vec u) = vecScale (5 : Int) (b_E u) →
      matScale (5 : Int)
        (matAdd (matMul X (matMul (pathAdj u) (matTrans X)))
                (matAdd (outer (b_E u) (matCol X ⟨0, by omega⟩))
                        (outer (matCol X ⟨0, by omega⟩) (b_E u)))) =
      matMul X (matMul (M5Mat u (by omega)) (matTrans X)) := by
    intro X hXz
    unfold M5Mat
    simp only [matMul_add_left, matMul_add_right, matMul_scale_left, matMul_scale_right,
               matMul_outer_both, matTrans_trans, matVec_stdBasis, hXz]
    funext i j; unfold matScale matAdd outer vecScale
    change 5 * (matMul X (matMul (pathAdj u) (matTrans X)) i j +
                (b_E u i * matCol X ⟨0, by omega⟩ j + matCol X ⟨0, by omega⟩ i * b_E u j)) =
           5 * matMul X (matMul (pathAdj u) (matTrans X)) i j +
           (matCol X ⟨0, by omega⟩ i * (5 * b_E u j) + (5 * b_E u i) * matCol X ⟨0, by omega⟩ j)
    rw [Int.mul_add, Int.mul_add, Int.add_comm (5 * (b_E u i * matCol X ⟨0, by omega⟩ j))]
    congr 1; congr 1
    · rw [← Int.mul_assoc, Int.mul_comm 5 (matCol X ⟨0, by omega⟩ i), Int.mul_assoc]
    · rw [Int.mul_assoc]
  have hXp_z5 : matVec (X'_E u) (z5Vec u) = vecScale (5 : Int) (b_E u) := by
    funext i
    have h5 : 5 * matVec (X'_E u) (z5Vec u) i = 5 * (5 * b_E u i) := by
      have h1 : matVec (matScale (5 : Int) (X'_E u)) (z5Vec u) i = 5 * matVec (X'_E u) (z5Vec u) i := by
        rw [matVec_matScale]; rfl
      rw [← h1, claimE_five_Xprime_eq hu, matMul_vec, claimE_R5_fixes_z5 hu]
      have h2 : matVec (X_E u) (vecScale (5 : Int) (z5Vec u)) =
                vecScale (5 : Int) (matVec (X_E u) (z5Vec u)) := by
        funext r; unfold matVec vecScale
        rw [← sumFin_mul_left (R := Int)]
        refine sumFin_congr (R := Int) u (fun k => ?_)
        change X_E u r k * (5 * z5Vec u k) = 5 * (X_E u r k * z5Vec u k)
        rw [← Int.mul_assoc, Int.mul_comm (X_E u r k) 5, Int.mul_assoc]
      rw [h2, claimE_X_z5_eq_5b hu]; rfl
    change matVec (X'_E u) (z5Vec u) i = 5 * b_E u i
    omega
  refine ⟨hA, ?_⟩
  have h125 :
      matScale (25 : Int)
        (matScale (5 : Int)
          (matAdd (matMul (X_E u) (matMul (pathAdj u) (matTrans (X_E u))))
                  (matAdd (outer (b_E u) (matCol (X_E u) ⟨0, by omega⟩))
                          (outer (matCol (X_E u) ⟨0, by omega⟩) (b_E u))))) =
      matScale (25 : Int)
        (matScale (5 : Int)
          (matAdd (matMul (X'_E u) (matMul (pathAdj u) (matTrans (X'_E u))))
                  (matAdd (outer (b_E u) (matCol (X'_E u) ⟨0, by omega⟩))
                          (outer (matCol (X'_E u) ⟨0, by omega⟩) (b_E u))))) := by
    rw [h5B (X_E u) (claimE_X_z5_eq_5b hu), h5B (X'_E u) hXp_z5]
    have hRHS :
        matScale (25 : Int) (matMul (X'_E u) (matMul (M5Mat u (by omega)) (matTrans (X'_E u)))) =
        matMul (matScale (5 : Int) (X'_E u)) (matMul (M5Mat u (by omega)) (matTrans (matScale (5 : Int) (X'_E u)))) := by
      rw [matTrans_scale, matMul_scale_right, matMul_scale_right, matMul_scale_left]
      funext i j; exact h25_mul _
    rw [hRHS, claimE_five_Xprime_eq hu, matTrans_mul, R5_sym, matMul_assoc (X_E u),
        ← matMul_assoc (R5Mat u), claimE_R5_commutes_M5 hu,
        matMul_assoc (M5Mat u (by omega)), ← matMul_assoc (R5Mat u), R5_sq hu,
        matMul_scale_left, matMul_id_left, matMul_scale_right, matMul_scale_right]
  funext i j
  have hij : 25 * (5 * (matAdd (matMul (X_E u) (matMul (pathAdj u) (matTrans (X_E u))))
                               (matAdd (outer (b_E u) (matCol (X_E u) ⟨0, by omega⟩))
                                       (outer (matCol (X_E u) ⟨0, by omega⟩) (b_E u))) i j)) =
             25 * (5 * (matAdd (matMul (X'_E u) (matMul (pathAdj u) (matTrans (X'_E u))))
                               (matAdd (outer (b_E u) (matCol (X'_E u) ⟨0, by omega⟩))
                                       (outer (matCol (X'_E u) ⟨0, by omega⟩) (b_E u))) i j)) :=
    congrFun (congrFun h125 i) j
  omega

/-- Principal Theorem 16 (Claim E — full ambient moment agreement `R_0 .. R_5`, `m_6`, AND `alpha_6` for ALL `u >= 2`). -/
theorem claimE_preserves_R0_to_R5_m6_alpha6 {u : Nat} (hu : 2 ≤ u) :
    let hL : 0 < u + 4 := by omega
    (∀ k, k ≤ 5 → obsBlock hL (H_E u) k = obsBlock hL (H'_E u) k) ∧
    m_vec hL (H_E u) 6 = m_vec hL (H'_E u) 6 ∧
    alpha_val hL (H_E u) 6 = alpha_val hL (H'_E u) 6 := by
  intro hL
  have ⟨hA_eq, hB_eq⟩ := claimE_tail_AB_match hu
  have hcol_prefix : ∀ (j : Fin (u + 4)), j.val < 4 → matCol (H_E u) j = matCol (H'_E u) j := by
    intro j hj; funext i
    unfold matCol H_E H'_E buildBalancedH consCol
    by_cases j0 : j.val = 0
    · simp [j0]
    · by_cases j1 : j.val = 1
      · simp [j1]
      · by_cases j2 : j.val = 2
        · simp [j2]
        · have hsub : j.val - 3 = 0 := by omega
          simp [j0, j1, j2, hsub]
  have htail1 : ∀ (r : Fin u) (k : Fin u), H_E u r ⟨4 + k.val, by have := k.isLt; omega⟩ = X_E u r k := by
    intro r k; unfold H_E buildBalancedH consCol
    have hn0 : 4 + k.val ≠ 0 := by omega
    have hn1 : 4 + k.val ≠ 1 := by omega
    have hn2 : 4 + k.val ≠ 2 := by omega
    have hn3 : 4 + k.val - 3 ≠ 0 := by omega
    simp only [ite_F hn0, ite_F hn1, ite_F hn2, dite_F hn3]
    exact congrArg (X_E u r) (Fin.ext (by dsimp only; omega))
  have htail2 : ∀ (r : Fin u) (k : Fin u), H'_E u r ⟨4 + k.val, by have := k.isLt; omega⟩ = X'_E u r k := by
    intro r k; unfold H'_E buildBalancedH consCol
    have hn0 : 4 + k.val ≠ 0 := by omega
    have hn1 : 4 + k.val ≠ 1 := by omega
    have hn2 : 4 + k.val ≠ 2 := by omega
    have hn3 : 4 + k.val - 3 ≠ 0 := by omega
    simp only [ite_F hn0, ite_F hn1, ite_F hn2, dite_F hn3]
    exact congrArg (X'_E u r) (Fin.ext (by dsimp only; omega))
  have hHHt : matMul (H_E u) (matTrans (H_E u)) = matMul (H'_E u) (matTrans (H'_E u)) := by
    funext i j; unfold matMul matTrans
    rw [sumFin_eq_cast (R := Int) (by omega : u + 4 = 4 + u),
        sumFin_eq_cast (R := Int) (by omega : u + 4 = 4 + u),
        sumFin_add_split (R := Int) 4 u, sumFin_add_split (R := Int) 4 u]
    have h1eq :
        sumFin (R := Int) 4 (fun k => CRing.mul (H_E u i ⟨k.val, by have := k.isLt; omega⟩)
                                                (H_E u j ⟨k.val, by have := k.isLt; omega⟩)) =
        sumFin (R := Int) 4 (fun k => CRing.mul (H'_E u i ⟨k.val, by have := k.isLt; omega⟩)
                                                (H'_E u j ⟨k.val, by have := k.isLt; omega⟩)) := by
      refine sumFin_congr (R := Int) 4 (fun k => ?_)
      have h1 := congrFun (hcol_prefix ⟨k.val, by have := k.isLt; omega⟩ (by dsimp only; have := k.isLt; omega)) i
      have h2 := congrFun (hcol_prefix ⟨k.val, by have := k.isLt; omega⟩ (by dsimp only; have := k.isLt; omega)) j
      unfold matCol at h1 h2; rw [h1, h2]
    have h2eq :
        sumFin (R := Int) u (fun k => CRing.mul (H_E u i ⟨4 + k.val, by have := k.isLt; omega⟩)
                                                (H_E u j ⟨4 + k.val, by have := k.isLt; omega⟩)) =
        sumFin (R := Int) u (fun k => CRing.mul (H'_E u i ⟨4 + k.val, by have := k.isLt; omega⟩)
                                                (H'_E u j ⟨4 + k.val, by have := k.isLt; omega⟩)) := by
      calc sumFin (R := Int) u (fun k => CRing.mul (H_E u i ⟨4 + k.val, by have := k.isLt; omega⟩)
                                                   (H_E u j ⟨4 + k.val, by have := k.isLt; omega⟩))
          = sumFin (R := Int) u (fun k => CRing.mul (X_E u i k) (X_E u j k)) :=
              sumFin_congr (R := Int) u (fun k => by rw [htail1 i k, htail1 j k])
        _ = sumFin (R := Int) u (fun k => CRing.mul (X'_E u i k) (X'_E u j k)) :=
              congrFun (congrFun hA_eq i) j
        _ = sumFin (R := Int) u (fun k => CRing.mul (H'_E u i ⟨4 + k.val, by have := k.isLt; omega⟩)
                                                    (H'_E u j ⟨4 + k.val, by have := k.isLt; omega⟩)) :=
              (sumFin_congr (R := Int) u (fun k => by rw [htail2 i k, htail2 j k])).symm
    rw [h1eq, h2eq]
  have hL4_eq : L_block hL (H_E u) 4 = L_block hL (H'_E u) 4 := by
    rw [L4_eq, L4_eq, hHHt]
  -- Prove `L_5` directly from `L5_eq` by decomposing `H T_{u+4} H^T` into prefix + tail `B`!
  have hL5_decomp : ∀ (X : Mat u u Int),
      let H := buildBalancedH (fiveOnes u) (fiveOnes u) (b_E u) (consCol (b_E u) X)
      matMul H (matMul (pathAdj (u + 4)) (matTrans H)) =
        matAdd
          (matAdd (matAdd (outer (fiveOnes u) (fiveOnes u)) (outer (fiveOnes u) (fiveOnes u)))
                  (matAdd (matAdd (outer (fiveOnes u) (b_E u)) (outer (b_E u) (fiveOnes u)))
                          (matAdd (outer (b_E u) (b_E u)) (outer (b_E u) (b_E u)))))
          (matAdd (matMul X (matMul (pathAdj u) (matTrans X)))
                  (matAdd (outer (b_E u) (matCol X ⟨0, by omega⟩))
                          (outer (matCol X ⟨0, by omega⟩) (b_E u)))) := by
    intro X H
    funext i j
    rw [← matMul_assoc, ← matMul_assoc]
    change sumFin (R := Int) (u + 4) (fun k => matMul H (pathAdj (u + 4)) i k * H j k) = _
    rw [sumFin_eq_cast (R := Int) (by omega : u + 4 = 4 + u), sumFin_add_split (R := Int) 4 u]
    have hH0 : ∀ r : Fin u, H r ⟨0, hL⟩ = 5 := fun _ => rfl
    have hH1 : ∀ r : Fin u, H r ⟨1, by omega⟩ = 5 := fun _ => rfl
    have hH2 : ∀ r : Fin u, H r ⟨2, by omega⟩ = b_E u r := fun _ => rfl
    have hH3 : ∀ r : Fin u, H r ⟨3, by omega⟩ = b_E u r := fun _ => rfl
    have hHt : ∀ (r : Fin u) (k : Fin u), H r ⟨4 + k.val, by have := k.isLt; omega⟩ = X r k := by
      intro r k; unfold H buildBalancedH consCol
      have hn0 : 4 + k.val ≠ 0 := by omega
      have hn1 : 4 + k.val ≠ 1 := by omega
      have hn2 : 4 + k.val ≠ 2 := by omega
      have hn3 : 4 + k.val - 3 ≠ 0 := by omega
      simp only [ite_F hn0, ite_F hn1, ite_F hn2, dite_F hn3]
      exact congrArg (X r) (Fin.ext (by dsimp only; omega))
    have hpref :
        sumFin (R := Int) 4 (fun k => matMul H (pathAdj (u + 4)) i ⟨k.val, by have := k.isLt; omega⟩ *
                                      H j ⟨k.val, by have := k.isLt; omega⟩) =
        ((5 * 5 + 5 * 5) + ((5 * b_E u j + b_E u i * 5) + (b_E u i * b_E u j + b_E u i * b_E u j))) +
        matCol X ⟨0, by omega⟩ i * b_E u j := by
      simp only [sumFin, Fin.val_castSucc, Fin.val_last, crInt_add, crInt_zero]
      have c0 : matMul H (pathAdj (u + 4)) i ⟨0, hL⟩ = 5 := by
        rw [matMul_pathAdj_entry, dite_F (by dsimp only; omega), dite_T (by dsimp only; omega), crInt_zero, crInt_add, Int.zero_add]
        exact hH1 i
      have c1 : matMul H (pathAdj (u + 4)) i ⟨1, by omega⟩ = 5 + b_E u i := by
        rw [matMul_pathAdj_entry, dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), crInt_add]
        dsimp only; rw [hH0 i, hH2 i]
      have c2 : matMul H (pathAdj (u + 4)) i ⟨2, by omega⟩ = 5 + b_E u i := by
        rw [matMul_pathAdj_entry, dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), crInt_add]
        dsimp only; rw [hH1 i, hH3 i]
      have c3 : matMul H (pathAdj (u + 4)) i ⟨3, by omega⟩ = b_E u i + matCol X ⟨0, by omega⟩ i := by
        rw [matMul_pathAdj_entry, dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), crInt_add]
        dsimp only; rw [hH2 i]; exact congrArg (b_E u i + ·) (hHt i ⟨0, by omega⟩)
      rw [c0, c1, c2, c3, hH0 j, hH1 j, hH2 j, hH3 j]
      rw [Int.add_mul, Int.add_mul, Int.add_mul]
      omega
    have htail :
        sumFin (R := Int) u (fun k => matMul H (pathAdj (u + 4)) i ⟨4 + k.val, by have := k.isLt; omega⟩ *
                                      H j ⟨4 + k.val, by have := k.isLt; omega⟩) =
        sumFin (R := Int) u (fun k => matMul X (pathAdj u) i k * X j k) + b_E u i * matCol X ⟨0, by omega⟩ j := by
      have hterm : ∀ k : Fin u,
          matMul H (pathAdj (u + 4)) i ⟨4 + k.val, by have := k.isLt; omega⟩ *
            H j ⟨4 + k.val, by have := k.isLt; omega⟩ =
          matMul X (pathAdj u) i k * X j k +
          (if k = ⟨0, by omega⟩ then b_E u i * X j k else 0) := by
        intro k
        rw [hHt j k, matMul_pathAdj_entry, matMul_pathAdj_entry]
        by_cases hk0 : k.val = 0
        · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
          rw [dite_T (by omega : 0 < 4 + k.val), dite_F (by omega : ¬ (0 < k.val)), ite_T hk_eq]
          have h3 : (⟨4 + k.val - 1, by have := k.isLt; omega⟩ : Fin (u + 4)) = ⟨3, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [h3, hH3 i]
          by_cases hlt : k.val + 1 < u
          · rw [dite_T (by omega : 4 + k.val + 1 < u + 4), dite_T hlt]
            have hp : (⟨4 + k.val + 1, by have := k.isLt; omega⟩ : Fin (u + 4)) =
                      ⟨4 + (k.val + 1), by have := k.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hp, hHt i ⟨k.val + 1, hlt⟩, crInt_zero, crInt_add, crInt_add, Int.zero_add, Int.add_mul, Int.add_comm]
          · rw [dite_F (by omega : ¬ (4 + k.val + 1 < u + 4)), dite_F hlt]
            rw [crInt_zero, crInt_add, crInt_add, Int.add_zero, Int.zero_add, Int.zero_mul, Int.zero_add]
        · have hk_ne : k ≠ ⟨0, by omega⟩ := fun hc => hk0 (congrArg Fin.val hc)
          rw [dite_T (by omega : 0 < 4 + k.val), dite_T (by omega : 0 < k.val), ite_F hk_ne, Int.add_zero]
          have hm : (⟨4 + k.val - 1, by have := k.isLt; omega⟩ : Fin (u + 4)) =
                    ⟨4 + (k.val - 1), by have := k.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hm, hHt i ⟨k.val - 1, by omega⟩]
          congr 1; congr 1
          by_cases hlt : k.val + 1 < u
          · rw [dite_T (by omega : 4 + k.val + 1 < u + 4), dite_T hlt]
            have hp : (⟨4 + k.val + 1, by have := k.isLt; omega⟩ : Fin (u + 4)) =
                      ⟨4 + (k.val + 1), by have := k.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hp, hHt i ⟨k.val + 1, hlt⟩]
          · rw [dite_F (by omega : ¬ (4 + k.val + 1 < u + 4)), dite_F hlt]
      rw [sumFin_congr (R := Int) u hterm, sumFin_int_add, sumFin_int_ite_eq']
      rfl
    rw [hpref, htail]
    unfold matAdd outer fiveOnes
    change ((5 * 5 + 5 * 5) + ((5 * b_E u j + b_E u i * 5) + (b_E u i * b_E u j + b_E u i * b_E u j)) +
             matCol X ⟨0, by omega⟩ i * b_E u j) +
           (sumFin (R := Int) u (fun k => matMul X (pathAdj u) i k * X j k) + b_E u i * matCol X ⟨0, by omega⟩ j) =
           ((5 * 5 + 5 * 5) + ((5 * b_E u j + b_E u i * 5) + (b_E u i * b_E u j + b_E u i * b_E u j))) +
           (sumFin (R := Int) u (fun k => matMul X (pathAdj u) i k * X j k) +
            (b_E u i * matCol X ⟨0, by omega⟩ j + matCol X ⟨0, by omega⟩ i * b_E u j))
    omega
  have hL5_eq : L_block hL (H_E u) 5 = L_block hL (H'_E u) 5 := by
    rw [L5_eq, L5_eq]
    unfold H_E H'_E
    rw [hL5_decomp (X_E u), hL5_decomp (X'_E u), hB_eq]
  have hc0 : matCol (H_E u) ⟨0, hL⟩ = matCol (H'_E u) ⟨0, hL⟩ := hcol_prefix ⟨0, hL⟩ (by dsimp only; omega)
  have hc1 : matCol (H_E u) ⟨1, by omega⟩ = matCol (H'_E u) ⟨1, by omega⟩ := hcol_prefix ⟨1, by omega⟩ (by dsimp only; omega)
  have hc2 : matCol (H_E u) ⟨2, by omega⟩ = matCol (H'_E u) ⟨2, by omega⟩ := hcol_prefix ⟨2, by omega⟩ (by dsimp only; omega)
  have hR05 : ∀ k, k ≤ 5 → obsBlock hL (H_E u) k = obsBlock hL (H'_E u) k := by
    intro k hk
    match k with
    | 0 =>
      unfold obsBlock L_block m_vec alpha_val iterM; rfl
    | 1 =>
      unfold obsBlock L_block m_vec alpha_val iterM applyM eS eSLast; rfl
    | 2 =>
      unfold obsBlock
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext i j
        change L_block hL (H_E u) (1 + 1) i j = L_block hL (H'_E u) (1 + 1) i j
        rw [L_block_eq_dot, L_block_eq_dot, iterM_1_eS, iterM_1_eS, iterM_1_eS, iterM_1_eS]
      · funext i; unfold m_vec; rw [iterM_2_eSLast (by omega), iterM_2_eSLast (by omega)]
      · unfold alpha_val; rw [iterM_2_eSLast (by omega), iterM_2_eSLast (by omega)]
    | 3 =>
      unfold obsBlock
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext i j
        change L_block hL (H_E u) (1 + 2) i j = L_block hL (H'_E u) (1 + 2) i j
        rw [L_block_eq_dot, L_block_eq_dot, iterM_1_eS, iterM_1_eS, iterM_2_eS, iterM_2_eS]
        unfold State.dot eU; simp [vecDot_vecZero_left, vecDot_vecZero_right]
      · rw [m3_eq_col0, m3_eq_col0, hc0]
      · unfold alpha_val; rw [iterM_3_eSLast (by omega), iterM_3_eSLast (by omega)]
    | 4 =>
      unfold obsBlock
      refine Prod.ext hL4_eq (Prod.ext ?_ ?_)
      · rw [m4_eq_col1 (by omega), m4_eq_col1 (by omega), hc1]
      · change alpha_val hL (H_E u) (2 + 2) = alpha_val hL (H'_E u) (2 + 2)
        rw [alpha_val_eq_dot, alpha_val_eq_dot, iterM_2_eSLast (by omega), iterM_2_eSLast (by omega), hc0]
    | 5 =>
      unfold obsBlock
      refine Prod.ext hL5_eq (Prod.ext ?_ ?_)
      · rw [m5_eq_col2 (by omega), m5_eq_col2 (by omega), hL4_eq, hc0, hc2]
      · change alpha_val hL (H_E u) (2 + 3) = alpha_val hL (H'_E u) (2 + 3)
        rw [alpha_val_eq_dot, alpha_val_eq_dot, iterM_2_eSLast (by omega), iterM_2_eSLast (by omega),
            iterM_3_eSLast (by omega), iterM_3_eSLast (by omega)]
        unfold State.dot; dsimp only
        have hdot_w : ∀ H : Mat u (u + 4) Int,
            vecDot (stdBasis (u + 4) ⟨1, by omega⟩)
                   (vecAdd (vecAdd (vecScale CRing.two (stdBasis (u + 4) ⟨0, hL⟩))
                                   (matVec (matTrans H) (matCol H ⟨0, hL⟩)))
                           (stdBasis (u + 4) ⟨2, by omega⟩)) =
            vecDot (matCol H ⟨0, hL⟩) (matCol H ⟨1, by omega⟩) := by
          intro H
          rw [vecDot_stdBasis_left]
          unfold vecAdd vecScale stdBasis
          have hne0 : (⟨1, by omega⟩ : Fin (u + 4)) ≠ ⟨0, hL⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
          have hne2 : (⟨1, by omega⟩ : Fin (u + 4)) ≠ ⟨2, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
          rw [ite_F hne0, ite_F hne2, CRing.mul_zero, CRing.zero_add, CRing.add_zero]
          exact matVec_trans_col H (matCol H ⟨0, hL⟩) ⟨1, by omega⟩
        rw [hdot_w (H_E u), hdot_w (H'_E u), hc0, hc1]
    | k' + 6 => omega
  have hm6_eq : m_vec hL (H_E u) 6 = m_vec hL (H'_E u) 6 := by
    rw [m6_eq, m6_eq, hL4_eq, hL5_eq,
        hcol_prefix ⟨0, hL⟩ (by dsimp only; omega), hcol_prefix ⟨1, by omega⟩ (by dsimp only; omega),
        hcol_prefix ⟨3, by omega⟩ (by dsimp only; omega)]
  have halpha6_eq : alpha_val hL (H_E u) 6 = alpha_val hL (H'_E u) 6 :=
    alpha6_determined_by_R0_to_R5 (by omega) (H_E u) (H'_E u) hR05
  exact ⟨hR05, hm6_eq, halpha6_eq⟩

/-- Principal Theorem 17 (Claim E — exact universal `L_6` entry `(0, 0)` separation for ALL `u >= 2`):
    `(L_6(H_E(u)) - L_6(H'_E(u)))_{0,0} = 168` (`u = 2`), `744` (`u = 3`), `1224` (`u >= 4`). -/
theorem claimE_L6_gap_exact {u : Nat} (hu : 2 ≤ u) :
    let hL : 0 < u + 4 := by omega
    L_block hL (H_E u) 6 ⟨0, by omega⟩ ⟨0, by omega⟩ -
    L_block hL (H'_E u) 6 ⟨0, by omega⟩ ⟨0, by omega⟩ =
      if u = 2 then 168 else if u = 3 then 744 else 1224 := by
  intro hL
  have hR05 := (claimE_preserves_R0_to_R5_m6_alpha6 hu).1
  have hL4_eq : L_block hL (H_E u) 4 = L_block hL (H'_E u) 4 := congrArg Prod.fst (hR05 4 (by omega))
  have hc0 : matCol (H_E u) ⟨0, hL⟩ = matCol (H'_E u) ⟨0, hL⟩ := by
    funext i; unfold matCol H_E H'_E buildBalancedH; rfl
  rw [L6_eq hL (H_E u), L6_eq hL (H'_E u), hL4_eq, hc0]
  unfold matAdd
  have hcancel : ∀ a b c : Int, (CRing.add a b) - (CRing.add a c) = b - c := fun _ _ _ => by
    rw [crInt_add, crInt_add]; omega
  rw [hcancel]
  change sumFin (R := Int) (u + 4) (fun k => matMul (H_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ k *
                                             matMul (H_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ k) -
         sumFin (R := Int) (u + 4) (fun k => matMul (H'_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ k *
                                             matMul (H'_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ k) = _
  rw [← sumFin_int_sub]
  have hrow1 : ∀ k : Fin (u + 4),
      H_E u ⟨0, by omega⟩ k =
        if k.val < 2 then 5
        else if k.val < 4 then (if u = 2 then 42 else 82)
        else if k.val = 4 then 25
        else 20 := by
    intro k; unfold H_E buildBalancedH fiveOnes b_E consCol X_E
    by_cases k0 : k.val = 0
    · simp [k0]
    · by_cases k1 : k.val = 1
      · simp [k1]
      · by_cases k2 : k.val = 2
        · simp [k2]
        · by_cases k3 : k.val = 3
          · have hsub : k.val - 3 = 0 := by omega
            simp [k3]
          · have hsub : k.val - 3 ≠ 0 := by omega
            have hlt2 : ¬ (k.val < 2) := by omega
            have hlt4 : ¬ (k.val < 4) := by omega
            by_cases k4 : k.val = 4
            · have heq : (⟨0, by omega⟩ : Fin u) = ⟨k.val - 3 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              simp [k4, heq]
            · have hne : (⟨0, by omega⟩ : Fin u) ≠ ⟨k.val - 3 - 1, by omega⟩ :=
                fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
              simp [k0, k1, k2, k4, hsub, hlt2, hlt4, hne]
  have hrow2 : ∀ k : Fin (u + 4),
      H'_E u ⟨0, by omega⟩ k =
        if k.val < 2 then 5
        else if k.val < 4 then (if u = 2 then 42 else 82)
        else if k.val = 4 then 31
        else if k.val = 5 then 8
        else 20 := by
    intro k; unfold H'_E buildBalancedH fiveOnes b_E consCol X'_E
    by_cases k0 : k.val = 0
    · simp [k0]
    · by_cases k1 : k.val = 1
      · simp [k1]
      · by_cases k2 : k.val = 2
        · simp [k2]
        · by_cases k3 : k.val = 3
          · have hsub : k.val - 3 = 0 := by omega
            simp [k3]
          · have hsub : k.val - 3 ≠ 0 := by omega
            have hlt2 : ¬ (k.val < 2) := by omega
            have hlt4 : ¬ (k.val < 4) := by omega
            by_cases k4 : k.val = 4
            · have h0 : k.val - 3 - 1 = 0 := by omega
              simp [k4]
            · by_cases k5 : k.val = 5
              · have h0 : k.val - 3 - 1 ≠ 0 := by omega
                have h1 : k.val - 3 - 1 = 1 := by omega
                simp [k5]
              · have h0 : k.val - 3 - 1 ≠ 0 := by omega
                have h1 : k.val - 3 - 1 ≠ 1 := by omega
                have hne : (⟨0, by omega⟩ : Fin u) ≠ ⟨k.val - 3 - 1, by omega⟩ :=
                  fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
                simp [k0, k1, k2, k4, k5, hsub, hlt2, hlt4, h0, h1, hne]
  have hdiff_zero_outer : ∀ k : Fin (u + 4), (k.val < 3 ∨ 7 ≤ k.val) →
      matMul (H_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ k *
        matMul (H_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ k -
      matMul (H'_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ k *
        matMul (H'_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ k = 0 := by
    intro k hk
    have hcell_eq : ∀ r : Fin (u + 4), (r.val < 4 ∨ 6 ≤ r.val) →
        H_E u ⟨0, by omega⟩ r = H'_E u ⟨0, by omega⟩ r := by
      intro r hr; rw [hrow1, hrow2]
      by_cases r2 : r.val < 2
      · simp [r2]
      · by_cases r4 : r.val < 4
        · simp [r2, r4]
        · have r6 : 6 ≤ r.val := by omega
          have rne4 : r.val ≠ 4 := by omega
          have rne5 : r.val ≠ 5 := by omega
          simp [r2, r4, rne4, rne5]
    have heq : matMul (H_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ k =
               matMul (H'_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ k := by
      rw [matMul_pathAdj_entry, matMul_pathAdj_entry]
      congr 1
      · by_cases hlt : 0 < k.val
        · rw [dite_T hlt, dite_T hlt]
          exact hcell_eq ⟨k.val - 1, by omega⟩ (by dsimp only; omega)
        · rw [dite_F hlt, dite_F hlt]
      · by_cases hlt : k.val + 1 < u + 4
        · rw [dite_T hlt, dite_T hlt]
          exact hcell_eq ⟨k.val + 1, hlt⟩ (by dsimp only; omega)
        · rw [dite_F hlt, dite_F hlt]
    rw [heq]; omega
  by_cases hu2 : u = 2
  · subst hu2
    simp only [ite_true]
    simp only [sumFin, Fin.val_castSucc, Fin.val_last, matMul_pathAdj_entry, hrow1, hrow2, crInt_add, crInt_zero]
    decide
  · by_cases hu3 : u = 3
    · subst hu3
      simp only [ite_true]
      simp only [sumFin, Fin.val_castSucc, Fin.val_last, matMul_pathAdj_entry, hrow1, hrow2, crInt_add, crInt_zero]
      decide
    · have hu4 : 4 ≤ u := by omega
      simp only [ite_F hu2, ite_F hu3]
      rw [sumFin_eq_cast (R := Int) (by omega : u + 4 = 7 + (u - 3)),
          sumFin_add_split (R := Int) 7 (u - 3)]
      have htail :
          sumFin (R := Int) (u - 3)
            (fun k =>
              matMul (H_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ ⟨7 + k.val, by have := k.isLt; omega⟩ *
              matMul (H_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ ⟨7 + k.val, by have := k.isLt; omega⟩ -
              matMul (H'_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ ⟨7 + k.val, by have := k.isLt; omega⟩ *
              matMul (H'_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ ⟨7 + k.val, by have := k.isLt; omega⟩) = 0 := by
        rw [sumFin_congr (R := Int) (u - 3) (g := fun _ => (0 : Int))
              (fun k => hdiff_zero_outer ⟨7 + k.val, by have := k.isLt; omega⟩ (Or.inr (by dsimp only; omega)))]
        exact sumFin_zero (R := Int) (u - 3)
      rw [htail, crInt_add, Int.add_zero]
      have he3 : matMul (H_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ ⟨3, by omega⟩ = 107 := by
        rw [matMul_pathAdj_entry, dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), hrow1, hrow1]; simp [hu2, crInt_add]
      have he4 : matMul (H_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ ⟨4, by omega⟩ = 102 := by
        rw [matMul_pathAdj_entry, dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), hrow1, hrow1]; simp [hu2, crInt_add]
      have he5 : matMul (H_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ ⟨5, by omega⟩ = 45 := by
        rw [matMul_pathAdj_entry, dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), hrow1, hrow1]; simp [crInt_add]
      have he6 : matMul (H_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ ⟨6, by omega⟩ = 40 := by
        rw [matMul_pathAdj_entry, dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), hrow1, hrow1]; simp [crInt_add]
      have hp3 : matMul (H'_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ ⟨3, by omega⟩ = 113 := by
        rw [matMul_pathAdj_entry, dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), hrow2, hrow2]; simp [hu2, crInt_add]
      have hp4 : matMul (H'_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ ⟨4, by omega⟩ = 90 := by
        rw [matMul_pathAdj_entry, dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), hrow2, hrow2]; simp [hu2, crInt_add]
      have hp5 : matMul (H'_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ ⟨5, by omega⟩ = 51 := by
        rw [matMul_pathAdj_entry, dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), hrow2, hrow2]; simp [crInt_add]
      have hp6 : matMul (H'_E u) (pathAdj (u + 4)) ⟨0, by omega⟩ ⟨6, by omega⟩ = 28 := by
        rw [matMul_pathAdj_entry, dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), hrow2, hrow2]; simp [crInt_add]
      simp only [sumFin, Fin.val_castSucc, Fin.val_last, crInt_add, crInt_zero]
      rw [hdiff_zero_outer ⟨0, by omega⟩ (Or.inl (by dsimp only; omega)),
          hdiff_zero_outer ⟨1, by omega⟩ (Or.inl (by dsimp only; omega)),
          hdiff_zero_outer ⟨2, by omega⟩ (Or.inl (by dsimp only; omega)),
          he3, he4, he5, he6, hp3, hp4, hp5, hp6]
      decide

/-- Principal Theorem 18 (Claim E — cleared-denominator regular-locus invariant `125 β ∈ {-75, -475} ≠ 0` for ALL `u >= 2`). -/
theorem claimE_beta_cleared_exact {u : Nat} (hu : 2 ≤ u) :
    let zz := vecDot (z5Vec u) (z5Vec u)
    let zTz := vecDot (z5Vec u) (matVec (pathAdj u) (z5Vec u))
    (25 - zz) * (z5Vec u ⟨0, by omega⟩) + 5 * zz - 5 * zTz =
      if u = 2 then -75 else -475 := by
  intro zz zTz
  by_cases hu2 : u = 2
  · subst hu2
    have hzz : zz = 45 := by
      unfold zz vecDot z5Vec; simp only [sumFin, Fin.val_castSucc, Fin.val_last, crInt_add, crInt_mul, crInt_zero]; decide
    have hzTz : zTz = 36 := by
      unfold zTz vecDot matVec pathAdj z5Vec; simp only [sumFin, Fin.val_castSucc, Fin.val_last, crInt_add, crInt_mul, crInt_one, crInt_zero]; decide
    rw [hzz, hzTz]; unfold z5Vec; simp
  · have hu3 : 3 ≤ u := by omega
    have hzz : zz = 145 := by
      unfold zz vecDot
      rw [sumFin_int_support3 hu3]
      · unfold z5Vec; simp [crInt_mul]
      · intro k hk; unfold z5Vec
        have hk0 : k.val ≠ 0 := by omega
        have hk1 : k.val ≠ 1 := by omega
        have hk2 : k.val ≠ 2 := by omega
        simp [hk0, hk1, hk2, crInt_mul]
    have hzTz : zTz = 96 := by
      unfold zTz vecDot
      rw [sumFin_int_support3 hu3]
      · rw [matVec_pathAdj_entry, matVec_pathAdj_entry, matVec_pathAdj_entry]
        rw [dite_F (by omega : ¬ (0 < 0)), dite_T (by omega : 0 + 1 < u),
            dite_T (by omega : 0 < 1), dite_T (by omega : 1 + 1 < u),
            dite_T (by omega : 0 < 2)]
        by_cases hlt3 : 2 + 1 < u
        · rw [dite_T hlt3]; unfold z5Vec; simp [crInt_add, crInt_mul, crInt_zero]
        · rw [dite_F hlt3]; unfold z5Vec; simp [crInt_add, crInt_mul, crInt_zero]
      · intro k hk; unfold z5Vec
        have hk0 : k.val ≠ 0 := by omega
        have hk1 : k.val ≠ 1 := by omega
        have hk2 : k.val ≠ 2 := by omega
        simp [hk0, hk1, hk2, crInt_mul]
    rw [hzz, hzTz]; unfold z5Vec; simp [hu2]

/-- Principal Theorem 19 (Claim E — modified path `S_E = T_{u+1} + e_0 e_0^T` endpoint cyclicity &
    exact algebraic-integer eigenvector formula `(5 n)^T v = (-4 - 5 t)(-2 t^2 + 3 t + 1) v_0` over ANY `CRing R`). -/
def matS_E {R : Type} [CRing R] (u : Nat) : Mat (u + 1) (u + 1) R :=
  matAdd (pathAdj (u + 1)) (outer (stdBasis (u + 1) ⟨0, by omega⟩) (stdBasis (u + 1) ⟨0, by omega⟩))

def n5Vec {R : Type} [CRing R] (u : Nat) : Vec (u + 1) R :=
  fun i =>
    if i.val = 0 then CRing.neg (crNat 5)
    else if i.val = 1 then crNat 6
    else if i.val = 2 then crNat 3
    else if i.val = 3 then crNat 10
    else CRing.zero

theorem claimE_S_eigenvector_v0_ne_zero {R : Type} [CRing R] {u : Nat} (t : R) (v : Vec (u + 1) R)
    (heig : matVec (matS_E u) v = vecScale t v) (hv0 : v ⟨0, by omega⟩ = CRing.zero) :
    v = vecZero (u + 1) := by
  have hrec : ∀ k : Nat, (hk : k < u + 1) → v ⟨k, hk⟩ = CRing.zero := by
    intro k
    refine Nat.strongRecOn (motive := fun m => (hm : m < u + 1) → v ⟨m, hm⟩ = CRing.zero) k ?_
    intro m ih hm
    match m with
    | 0 => exact hv0
    | 1 =>
      have h0 := congrFun heig ⟨0, by omega⟩
      unfold matS_E at h0
      rw [matVec_matAdd, matVec_outer, vecDot_stdBasis_left] at h0
      unfold vecAdd vecScale stdBasis at h0
      rw [matVec_pathAdj_entry, dite_F (by dsimp only; omega), dite_T (by dsimp only; omega),
          hv0, CRing.zero_add, CRing.zero_mul, CRing.add_zero, CRing.mul_zero] at h0
      exact h0
    | q + 2 =>
      have hq := congrFun heig ⟨q + 1, by omega⟩
      unfold matS_E at hq
      rw [matVec_matAdd, matVec_outer] at hq
      unfold vecAdd vecScale stdBasis at hq
      have hne : (⟨q + 1, by omega⟩ : Fin (u + 1)) ≠ ⟨0, by omega⟩ :=
        fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
      rw [matVec_pathAdj_entry, ite_F hne, CRing.mul_zero, CRing.add_zero,
          dite_T (by dsimp only; omega), dite_T (by dsimp only; omega)] at hq
      have hprev0 : v ⟨(⟨q + 1, by omega⟩ : Fin (u + 1)).val - 1, by dsimp only; omega⟩ = CRing.zero :=
        ih q (by omega) (by omega)
      have hprev1 : v ⟨q + 1, by omega⟩ = CRing.zero := ih (q + 1) (by omega) (by omega)
      rw [hprev0, hprev1, CRing.zero_add, CRing.mul_zero] at hq
      exact hq
  funext i; exact hrec i.val i.isLt

theorem claimE_normal_eigenvector_identity {R : Type} [CRing R] {u : Nat} (hu : 2 ≤ u)
    (t : R) (v : Vec (u + 1) R) (heig : matVec (matS_E u) v = vecScale t v) :
    let factor1 := CRing.sub (CRing.neg (crNat 4)) (CRing.mul (crNat 5) t)
    let factor2 := CRing.add (CRing.sub (CRing.mul (crNat 3) t)
                                        (CRing.mul (crNat 2) (CRing.mul t t))) CRing.one
    vecDot (n5Vec u) v = CRing.mul (CRing.mul factor1 factor2) (v ⟨0, by omega⟩) := by
  intro factor1 factor2
  let dExt : Vec (u + 1) R :=
    fun i => if i.val = 1 then CRing.one else if i.val = 2 then CRing.neg (crNat 2) else CRing.zero
  have hS_sym : matTrans (matS_E (R := R) u) = matS_E u := by
    unfold matS_E; rw [matTrans_add, pathAdj_sym, matTrans_outer]
  have hn5_eq : ∀ i : Fin (u + 1),
      n5Vec (R := R) u i =
      CRing.sub (CRing.mul (CRing.neg (crNat 4)) (dExt i))
                (CRing.mul (crNat 5) (matVec (matS_E u) dExt i)) := by
    intro i
    have hSd : matVec (matS_E u) dExt i =
        if i.val = 0 then CRing.one
        else if i.val = 1 then CRing.neg (crNat 2)
        else if i.val = 2 then CRing.one
        else if i.val = 3 then CRing.neg (crNat 2)
        else CRing.zero := by
      unfold matS_E
      rw [matVec_matAdd, matVec_outer, vecDot_stdBasis_left]
      unfold vecAdd vecScale stdBasis
      rw [matVec_pathAdj_entry]
      unfold dExt
      by_cases hi0 : i.val = 0
      · have he0 : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [ite_T he0, dite_F (by omega : ¬ (0 < i.val)), dite_T (by omega : i.val + 1 < u + 1)]
        simp [hi0, CRing.zero_add, CRing.zero_mul, CRing.add_zero]
      · have hne0 : i ≠ ⟨0, by omega⟩ := fun hc => hi0 (congrArg Fin.val hc)
        rw [ite_F hne0, CRing.mul_zero, CRing.add_zero, dite_T (by omega : 0 < i.val)]
        by_cases hi1 : i.val = 1
        · rw [dite_T (by omega : i.val + 1 < u + 1)]
          simp [hi1, CRing.zero_add]
        · by_cases hi2 : i.val = 2
          · by_cases hlt : i.val + 1 < u + 1
            · rw [dite_T hlt]; simp [hi2, CRing.add_zero]
            · rw [dite_F hlt]; simp [hi2, CRing.add_zero]
          · by_cases hi3 : i.val = 3
            · by_cases hlt : i.val + 1 < u + 1
              · rw [dite_T hlt]; simp [hi3, CRing.add_zero]
              · rw [dite_F hlt]; simp [hi3, CRing.add_zero]
            · have hm1 : i.val - 1 ≠ 1 := by omega
              have hm2 : i.val - 1 ≠ 2 := by omega
              by_cases hlt : i.val + 1 < u + 1
              · rw [dite_T hlt]
                have hp1 : i.val + 1 ≠ 1 := by omega
                have hp2 : i.val + 1 ≠ 2 := by omega
                simp [hi0, hi1, hi2, hi3, hm1, hm2, hp2, CRing.zero_add]
              · rw [dite_F hlt]
                simp [hi0, hi1, hi2, hi3, hm1, hm2, CRing.zero_add]
    rw [hSd]
    have hcr : ∀ a b : Nat, CRing.add (crNat (R := R) a) (crNat b) = crNat (a + b) := by
      intro a b; induction b with
      | zero => exact CRing.add_zero _
      | succ k ih =>
        change CRing.add (crNat a) (CRing.add (crNat k) CRing.one) = CRing.add (crNat (a + k)) CRing.one
        rw [← CRing.add_assoc, ih]
    have h5x2 : CRing.mul (crNat (R := R) 5) (crNat 2) = crNat 10 := by
      rw [crNat_two, CRing.two, CRing.left_distrib, CRing.mul_one, hcr]
    have h4x2 : CRing.mul (crNat (R := R) 4) (crNat 2) = crNat 8 := by
      rw [crNat_two, CRing.two, CRing.left_distrib, CRing.mul_one, hcr]
    unfold n5Vec dExt
    by_cases hi0 : i.val = 0
    · simp [hi0, CRing.mul_zero, CRing.mul_one, CRing.zero_sub]
    · by_cases hi1 : i.val = 1
      · simp [hi1, CRing.mul_one, CRing.mul_neg, h5x2]
        unfold CRing.sub; rw [CRing.neg_neg]
        have h10 : crNat (R := R) 10 = CRing.add (crNat 4) (crNat 6) := (hcr 4 6).symm
        rw [h10, ← CRing.add_assoc, CRing.neg_add_cancel, CRing.zero_add]
      · by_cases hi2 : i.val = 2
        · simp [hi2, CRing.mul_one, CRing.neg_mul_neg, h4x2]
          unfold CRing.sub
          have h8 : crNat (R := R) 8 = CRing.add (crNat 3) (crNat 5) := (hcr 3 5).symm
          rw [h8, CRing.add_assoc, CRing.add_neg_cancel, CRing.add_zero]
        · by_cases hi3 : i.val = 3
          · simp [hi3, CRing.mul_zero, CRing.mul_neg, h5x2]
            unfold CRing.sub; rw [CRing.neg_neg, CRing.zero_add]
          · simp [hi0, hi1, hi2, hi3, CRing.mul_zero, CRing.sub_self]
  have hdot_fact : vecDot (n5Vec u) v = CRing.mul factor1 (vecDot dExt v) := by
    have hvec : n5Vec (R := R) u =
        vecSub (vecScale (CRing.neg (crNat 4)) dExt)
               (vecScale (crNat 5) (matVec (matS_E u) dExt)) := by
      funext i; exact hn5_eq i
    rw [hvec]
    unfold vecDot vecSub vecScale
    rw [sumFin_congr (u + 1) (fun i => CRing.sub_mul _ _ _), sumFin_sub]
    have h1 : sumFin (u + 1) (fun i => CRing.mul (CRing.mul (CRing.neg (crNat 4)) (dExt i)) (v i)) =
              CRing.mul (CRing.neg (crNat 4)) (vecDot dExt v) := by
      unfold vecDot; rw [← sumFin_mul_left]
      exact sumFin_congr (u + 1) (fun i => CRing.mul_assoc _ _ _)
    have h2 : sumFin (u + 1) (fun i => CRing.mul (CRing.mul (crNat 5) (matVec (matS_E u) dExt i)) (v i)) =
              CRing.mul (CRing.mul (crNat 5) t) (vecDot dExt v) := by
      have ha : sumFin (u + 1) (fun i => CRing.mul (CRing.mul (crNat 5) (matVec (matS_E u) dExt i)) (v i)) =
                CRing.mul (crNat 5) (vecDot (matVec (matS_E u) dExt) v) := by
        unfold vecDot; rw [← sumFin_mul_left]
        exact sumFin_congr (u + 1) (fun i => CRing.mul_assoc _ _ _)
      rw [ha, vecDot_comm (matVec (matS_E u) dExt) v, vecDot_matVec, hS_sym, heig,
          vecDot_scale_left, vecDot_comm v dExt, CRing.mul_assoc]
    rw [h1, h2]
    exact (CRing.sub_mul _ _ _).symm
  have hdExt_dot : vecDot dExt v = CRing.sub (v ⟨1, by omega⟩) (CRing.mul (crNat 2) (v ⟨2, by omega⟩)) := by
    unfold vecDot dExt
    rw [sumFin_eq_cast (by omega : u + 1 = 3 + (u - 2)), sumFin_add_split 3 (u - 2)]
    have htail : sumFin (u - 2) (fun k => CRing.mul (if 3 + k.val = 1 then CRing.one
      else if 3 + k.val = 2 then CRing.neg (crNat 2) else CRing.zero) (v ⟨3 + k.val, by have := k.isLt; omega⟩)) = CRing.zero := by
      rw [sumFin_congr (u - 2) (g := fun _ => CRing.zero) (fun k => by
        have h1 : 3 + k.val ≠ 1 := by omega
        have h2 : 3 + k.val ≠ 2 := by omega
        simp only [ite_F h1, ite_F h2, CRing.zero_mul])]
      exact sumFin_zero (u - 2)
    rw [htail, CRing.add_zero]
    simp only [sumFin, Fin.val_castSucc, Fin.val_last]
    have h01 : (0 : Nat) ≠ 1 := by omega
    have h02 : (0 : Nat) ≠ 2 := by omega
    have h21 : (2 : Nat) ≠ 1 := by omega
    simp only [ite_F h01, ite_F h02, ite_true, ite_F h21, CRing.zero_mul, CRing.zero_add,
               CRing.one_mul, CRing.neg_mul]
    rfl
  have hv1 : v ⟨1, by omega⟩ = CRing.mul (CRing.sub t CRing.one) (v ⟨0, by omega⟩) := by
    have h0 := congrFun heig ⟨0, by omega⟩
    unfold matS_E at h0
    rw [matVec_matAdd, matVec_outer, vecDot_stdBasis_left] at h0
    unfold vecAdd vecScale stdBasis at h0
    rw [matVec_pathAdj_entry, dite_F (by dsimp only; omega), dite_T (by dsimp only; omega),
        ite_T rfl, CRing.zero_add, CRing.mul_one] at h0
    have h0' : CRing.add (v ⟨1, by omega⟩) (v ⟨0, by omega⟩) = CRing.mul t (v ⟨0, by omega⟩) := h0
    have hsub := congrArg (fun x => CRing.sub x (v ⟨0, by omega⟩)) h0'
    rw [CRing.add_sub_cancel] at hsub
    rw [hsub, CRing.sub_mul, CRing.one_mul]
  have hv2 : v ⟨2, by omega⟩ =
      CRing.mul (CRing.sub (CRing.sub (CRing.mul t t) t) CRing.one) (v ⟨0, by omega⟩) := by
    have h1 := congrFun heig ⟨1, by omega⟩
    unfold matS_E at h1
    rw [matVec_matAdd, matVec_outer] at h1
    unfold vecAdd vecScale stdBasis at h1
    have hne : (⟨1, by omega⟩ : Fin (u + 1)) ≠ ⟨0, by omega⟩ :=
      fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
    rw [matVec_pathAdj_entry, ite_F hne, CRing.mul_zero, CRing.add_zero,
        dite_T (by dsimp only; omega), dite_T (by dsimp only; omega)] at h1
    have h1' : CRing.add (v ⟨0, by omega⟩) (v ⟨2, by omega⟩) = CRing.mul t (v ⟨1, by omega⟩) := h1
    have hsub := congrArg (fun x => CRing.sub x (v ⟨0, by omega⟩)) h1'
    rw [CRing.add_comm (v ⟨0, by omega⟩), CRing.add_sub_cancel] at hsub
    rw [hsub, hv1, ← CRing.mul_assoc, CRing.mul_sub, CRing.mul_one, CRing.sub_mul,
        CRing.sub_mul, CRing.one_mul, CRing.sub_mul]
  have hcomb : vecDot dExt v = CRing.mul factor2 (v ⟨0, by omega⟩) := by
    rw [hdExt_dot, hv1, hv2, ← CRing.mul_assoc, ← CRing.sub_mul]
    congr 1
    have h2mul : ∀ x : R, CRing.mul (crNat 2) x = CRing.add x x := by
      intro x; rw [crNat_two, CRing.two, CRing.right_distrib, CRing.one_mul]
    have h3mul : CRing.mul (crNat 3) t = CRing.add (CRing.add t t) t := by
      change CRing.mul (CRing.add (crNat 2) CRing.one) t = _
      rw [CRing.right_distrib, h2mul, CRing.one_mul]
    unfold factor2 CRing.sub
    rw [h2mul (CRing.add (CRing.add (CRing.mul t t) (CRing.neg t)) (CRing.neg CRing.one))]
    rw [h2mul (CRing.mul t t), h3mul]
    simp only [CRing.neg_add, CRing.neg_neg]
    generalize CRing.mul t t = tt
    have hpair : ∀ a b : R, CRing.add (CRing.add a b) (CRing.add a b) = CRing.add (CRing.add a a) (CRing.add b b) :=
      fun a b => CRing.add_four_swap a b a b
    rw [hpair (CRing.add (CRing.neg tt) t) CRing.one, hpair (CRing.neg tt) t]
    -- LHS: (t + -1) + (((-tt + -tt) + (t + t)) + (1 + 1))
    -- RHS: (((t + t) + t) + (-tt + -tt)) + 1
    generalize CRing.add (CRing.neg tt) (CRing.neg tt) = m2
    generalize CRing.add t t = t2
    calc CRing.add (CRing.add t (CRing.neg CRing.one)) (CRing.add (CRing.add m2 t2) (CRing.add CRing.one CRing.one))
        = CRing.add (CRing.add t (CRing.add m2 t2)) (CRing.add (CRing.neg CRing.one) (CRing.add CRing.one CRing.one)) :=
            CRing.add_four_swap t (CRing.neg CRing.one) (CRing.add m2 t2) (CRing.add CRing.one CRing.one)
      _ = CRing.add (CRing.add t (CRing.add m2 t2)) CRing.one := by
            rw [← CRing.add_assoc (CRing.neg CRing.one), CRing.neg_add_cancel, CRing.zero_add]
      _ = CRing.add (CRing.add (CRing.add t2 t) m2) CRing.one := by
            congr 1
            rw [CRing.add_comm m2 t2, ← CRing.add_assoc t t2 m2, CRing.add_comm t t2]
  rw [hdot_fact, hcomb, CRing.mul_assoc]

end AllUPositiveObstructions

-- ============================================================================
-- PART 6: Positive-Dimensional Rank-1 Strictly Positive Singular Fibers (v4.1.0)
-- ============================================================================

section Rank1SingularFibers

variable {R : Type} [CRing R]

/-- Rank-1 tail matrix `c x^T : Mat u (u + 1) R`. -/
def rank1Tail {u : Nat} (c : Vec u R) (x : Vec (u + 1) R) : Mat u (u + 1) R :=
  outer c x

/-- Scalar `f(x) = x^T x`. -/
def scalarF {n : Nat} (x : Vec n R) : R := vecDot x x

/-- Scalar `g_α(x) = x^T T_{u+1} x + 2 α x_0`. -/
def scalarG {u : Nat} (alpha : R) (x : Vec (u + 1) R) : R :=
  CRing.add (vecDot x (matVec (pathAdj (u + 1)) x))
            (CRing.mul CRing.two (CRing.mul alpha (x ⟨0, Nat.zero_lt_succ u⟩)))

/-- Principal Theorem 20a (v4.1.0): `A_5(c x^T) = (x^T x) (c c^T)` for ALL `u >= 1` over any `CRing R`. -/
theorem rank1_A5_eq_scalar_outer {u : Nat} (c : Vec u R) (x : Vec (u + 1) R) :
    matMul (rank1Tail c x) (matTrans (rank1Tail c x)) =
    matScale (scalarF x) (outer c c) := by
  funext i j
  unfold matMul matTrans rank1Tail matScale scalarF outer vecDot
  rw [CRing.mul_comm (sumFin (u + 1) (fun k => CRing.mul (x k) (x k))) (CRing.mul (c i) (c j)),
      ← sumFin_mul_left (u + 1) (CRing.mul (c i) (c j)) (fun k => CRing.mul (x k) (x k))]
  refine sumFin_congr (u + 1) (fun k => ?_)
  rw [CRing.mul_assoc (c i), ← CRing.mul_assoc (x k) (c j),
      CRing.mul_comm (x k) (c j), CRing.mul_assoc (c j), ← CRing.mul_assoc (c i)]

/-- Principal Theorem 20b (v4.1.0): `B_5(α c, c x^T) = (x^T T_{u+1} x + 2 α x_0) (c c^T)` for ALL `u >= 1` over any `CRing R`. -/
theorem rank1_B5_eq_scalar_outer {u : Nat} (alpha : R) (c : Vec u R) (x : Vec (u + 1) R) :
    let a := vecScale alpha c
    let X := rank1Tail c x
    let xe0 := matCol X ⟨0, Nat.zero_lt_succ u⟩
    matAdd (matMul X (matMul (pathAdj (u + 1)) (matTrans X)))
           (matAdd (outer a xe0) (outer xe0 a)) =
    matScale (scalarG alpha x) (outer c c) := by
  intro a X xe0
  funext i j
  have h1 : matMul X (matMul (pathAdj (u + 1)) (matTrans X)) i j =
            CRing.mul (vecDot x (matVec (pathAdj (u + 1)) x)) (CRing.mul (c i) (c j)) := by
    unfold matMul matTrans X rank1Tail outer vecDot matVec
    have hinner : ∀ k : Fin (u + 1),
        sumFin (u + 1) (fun t => CRing.mul (pathAdj (u + 1) k t) (CRing.mul (c j) (x t))) =
        CRing.mul (c j) (sumFin (u + 1) (fun t => CRing.mul (pathAdj (u + 1) k t) (x t))) := by
      intro k
      rw [← sumFin_mul_left (u + 1) (c j)]
      refine sumFin_congr (u + 1) (fun t => ?_)
      rw [← CRing.mul_assoc, CRing.mul_comm (pathAdj (u + 1) k t) (c j), CRing.mul_assoc]
    rw [sumFin_congr (u + 1) (fun k => by rw [hinner k]),
        CRing.mul_comm _ (CRing.mul (c i) (c j)),
        ← sumFin_mul_left (u + 1) (CRing.mul (c i) (c j))]
    refine sumFin_congr (u + 1) (fun k => ?_)
    rw [CRing.mul_assoc (c i), ← CRing.mul_assoc (x k) (c j),
        CRing.mul_comm (x k) (c j), CRing.mul_assoc (c j), ← CRing.mul_assoc (c i)]
  have h2 : matAdd (outer a xe0) (outer xe0 a) i j =
            CRing.mul (CRing.mul CRing.two (CRing.mul alpha (x ⟨0, Nat.zero_lt_succ u⟩)))
                      (CRing.mul (c i) (c j)) := by
    unfold matAdd outer a xe0 matCol X rank1Tail outer vecScale
    have hterm1 : CRing.mul (CRing.mul alpha (c i)) (CRing.mul (c j) (x ⟨0, Nat.zero_lt_succ u⟩)) =
                  CRing.mul (CRing.mul alpha (x ⟨0, Nat.zero_lt_succ u⟩)) (CRing.mul (c i) (c j)) := by
      rw [CRing.mul_assoc alpha, ← CRing.mul_assoc (c i) (c j),
          CRing.mul_comm (CRing.mul (c i) (c j)), ← CRing.mul_assoc alpha]
    have hterm2 : CRing.mul (CRing.mul (c i) (x ⟨0, Nat.zero_lt_succ u⟩)) (CRing.mul alpha (c j)) =
                  CRing.mul (CRing.mul alpha (x ⟨0, Nat.zero_lt_succ u⟩)) (CRing.mul (c i) (c j)) := by
      rw [CRing.mul_comm (CRing.mul (c i) (x ⟨0, Nat.zero_lt_succ u⟩)),
          CRing.mul_assoc alpha, ← CRing.mul_assoc (c j) (c i),
          CRing.mul_comm (c j) (c i), CRing.mul_comm (CRing.mul (c i) (c j)), ← CRing.mul_assoc alpha]
    rw [hterm1, hterm2, ← CRing.two_mul, ← CRing.mul_assoc]
  change CRing.add (matMul X (matMul (pathAdj (u + 1)) (matTrans X)) i j)
                   (matAdd (outer a xe0) (outer xe0 a) i j) =
         CRing.mul (scalarG alpha x) (CRing.mul (c i) (c j))
  rw [h1, h2]
  unfold scalarG
  exact (CRing.right_distrib _ _ _).symm

/-- General decomposition of `H H^T` for `buildBalancedH h1 h2 h3 X` (any `h3`, any `CRing`). -/
theorem buildBalancedH_HHt_general {u : Nat} (h1 h2 h3 : Vec u R) (X : Mat u (u + 1) R) :
    let H := buildBalancedH h1 h2 h3 X
    matMul H (matTrans H) =
      matAdd (matAdd (matAdd (outer h1 h1) (outer h2 h2)) (outer h3 h3))
             (matMul X (matTrans X)) := by
  intro H
  funext i j
  unfold matMul matTrans matAdd outer
  rw [sumFin_eq_cast (by omega : u + 4 = 3 + (u + 1)), sumFin_add_split 3 (u + 1)]
  have hpref :
      sumFin 3 (fun k => CRing.mul (H i ⟨k.val, by have := k.isLt; omega⟩)
                                   (H j ⟨k.val, by have := k.isLt; omega⟩)) =
      CRing.add (CRing.add (CRing.mul (h1 i) (h1 j)) (CRing.mul (h2 i) (h2 j)))
                (CRing.mul (h3 i) (h3 j)) := by
    simp only [sumFin, CRing.zero_add, Fin.val_castSucc, Fin.val_last]
    unfold H buildBalancedH
    have h10 : (1 : Nat) ≠ 0 := by omega
    have h20 : (2 : Nat) ≠ 0 := by omega
    have h21 : (2 : Nat) ≠ 1 := by omega
    simp only [ite_true, ite_F h10, ite_F h20, ite_F h21]
  have htail :
      sumFin (u + 1) (fun t => CRing.mul (H i ⟨3 + t.val, by have := t.isLt; omega⟩)
                                         (H j ⟨3 + t.val, by have := t.isLt; omega⟩)) =
      sumFin (u + 1) (fun t => CRing.mul (X i t) (X j t)) := by
    refine sumFin_congr (u + 1) (fun t => ?_)
    unfold H buildBalancedH
    have hn0 : 3 + t.val ≠ 0 := by omega
    have hn1 : 3 + t.val ≠ 1 := by omega
    have hn2 : 3 + t.val ≠ 2 := by omega
    have hidx : (⟨3 + t.val - 3, by omega⟩ : Fin (u + 1)) = t := Fin.ext (by dsimp only; omega)
    simp only [ite_F hn0, ite_F hn1, ite_F hn2, hidx]
  rw [hpref, htail]

/-- General decomposition of `H T_{u+4} H^T` for `buildBalancedH h1 h2 h3 X` (any `h3`, any `CRing`). -/
theorem buildBalancedH_HTHt_general {u : Nat} (h1 h2 h3 : Vec u R) (X : Mat u (u + 1) R) :
    let H := buildBalancedH h1 h2 h3 X
    let xe0 := matCol X ⟨0, Nat.zero_lt_succ u⟩
    matMul H (matMul (pathAdj (u + 4)) (matTrans H)) =
      matAdd (matAdd (matAdd (outer h1 h2) (outer h2 h1))
                     (matAdd (outer h2 h3) (outer h3 h2)))
             (matAdd (matMul X (matMul (pathAdj (u + 1)) (matTrans X)))
                     (matAdd (outer h3 xe0) (outer xe0 h3))) := by
  intro H xe0
  funext i j
  rw [← matMul_assoc, ← matMul_assoc]
  change sumFin (u + 4) (fun k => CRing.mul (matMul H (pathAdj (u + 4)) i k) (H j k)) = _
  rw [sumFin_eq_cast (by omega : u + 4 = 3 + (u + 1)), sumFin_add_split 3 (u + 1)]
  have hH0 : ∀ r : Fin u, H r ⟨0, by omega⟩ = h1 r := fun _ => rfl
  have hH1 : ∀ r : Fin u, H r ⟨1, by omega⟩ = h2 r := fun _ => rfl
  have hH2 : ∀ r : Fin u, H r ⟨2, by omega⟩ = h3 r := fun _ => rfl
  have hHt : ∀ (r : Fin u) (t : Fin (u + 1)), H r ⟨3 + t.val, by have := t.isLt; omega⟩ = X r t := by
    intro r t; unfold H buildBalancedH
    have hn0 : 3 + t.val ≠ 0 := by omega
    have hn1 : 3 + t.val ≠ 1 := by omega
    have hn2 : 3 + t.val ≠ 2 := by omega
    rw [ite_F hn0, ite_F hn1, ite_F hn2]
    exact congrArg (X r) (Fin.ext (by dsimp only; omega))
  have hpref :
      sumFin 3 (fun k => CRing.mul (matMul H (pathAdj (u + 4)) i ⟨k.val, by have := k.isLt; omega⟩)
                                   (H j ⟨k.val, by have := k.isLt; omega⟩)) =
      CRing.add (CRing.add (CRing.add (CRing.mul (h1 i) (h2 j)) (CRing.mul (h2 i) (h1 j)))
                           (CRing.add (CRing.mul (h2 i) (h3 j)) (CRing.mul (h3 i) (h2 j))))
                (CRing.mul (xe0 i) (h3 j)) := by
    simp only [sumFin, CRing.zero_add, Fin.val_castSucc, Fin.val_last]
    have hc0 : matMul H (pathAdj (u + 4)) i ⟨0, by omega⟩ = h2 i := by
      rw [matMul_pathAdj_entry]; simp only [Nat.lt_irrefl, dite_false, CRing.zero_add]
      rw [dite_T (by omega : 0 + 1 < u + 4)]; exact hH1 i
    have hc1 : matMul H (pathAdj (u + 4)) i ⟨1, by omega⟩ = CRing.add (h1 i) (h3 i) := by
      rw [matMul_pathAdj_entry, dite_T (by omega : 0 < 1), dite_T (by omega : 1 + 1 < u + 4)]
      dsimp only; rw [hH0 i, hH2 i]
    have hc2 : matMul H (pathAdj (u + 4)) i ⟨2, by omega⟩ = CRing.add (h2 i) (xe0 i) := by
      rw [matMul_pathAdj_entry, dite_T (by omega : 0 < 2), dite_T (by omega : 2 + 1 < u + 4)]
      dsimp only; rw [hH1 i]
      exact congrArg (CRing.add (h2 i)) (hHt i ⟨0, Nat.zero_lt_succ u⟩)
    rw [hc0, hc1, hc2, hH0 j, hH1 j, hH2 j, CRing.right_distrib, CRing.right_distrib]
    generalize CRing.mul (h2 i) (h1 j) = a1
    generalize CRing.mul (h1 i) (h2 j) = a2
    generalize CRing.mul (h3 i) (h2 j) = a3
    generalize CRing.mul (h2 i) (h3 j) = a4
    generalize CRing.mul (xe0 i) (h3 j) = a5
    rw [← CRing.add_assoc a1 a2 a3, CRing.add_comm a1 a2,
        ← CRing.add_assoc (CRing.add (CRing.add a2 a1) a3) a4 a5,
        CRing.add_assoc (CRing.add a2 a1) a3 a4, CRing.add_comm a3 a4]
  have htail :
      sumFin (u + 1) (fun t => CRing.mul (matMul H (pathAdj (u + 4)) i ⟨3 + t.val, by have := t.isLt; omega⟩)
                                         (H j ⟨3 + t.val, by have := t.isLt; omega⟩)) =
      CRing.add (CRing.mul (h3 i) (xe0 j))
                (sumFin (u + 1) (fun t => CRing.mul (matMul X (pathAdj (u + 1)) i t) (X j t))) := by
    have hsplit : ∀ (t : Fin (u + 1)),
        CRing.mul (matMul H (pathAdj (u + 4)) i ⟨3 + t.val, by have := t.isLt; omega⟩)
                  (H j ⟨3 + t.val, by have := t.isLt; omega⟩) =
        CRing.add (if t.val = 0 then CRing.mul (h3 i) (xe0 j) else CRing.zero)
                  (CRing.mul (matMul X (pathAdj (u + 1)) i t) (X j t)) := by
      intro t
      rw [hHt j t, matMul_pathAdj_entry, matMul_pathAdj_entry]
      by_cases ht0 : t.val = 0
      · have hnotpos : ¬ (0 < t.val) := by omega
        rw [dite_T (by omega : 0 < 3 + t.val), dite_F hnotpos, ite_T ht0, CRing.zero_add]
        have hidx0 : (⟨3 + t.val - 1, by omega⟩ : Fin (u + 4)) = ⟨2, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx0, hH2 i]
        have htr : (if h : 3 + t.val + 1 < u + 4 then H i ⟨3 + t.val + 1, h⟩ else CRing.zero) =
                   (if h : t.val + 1 < u + 1 then X i ⟨t.val + 1, h⟩ else CRing.zero) := by
          by_cases ht1 : t.val + 1 < u + 1
          · rw [dite_T (by omega : 3 + t.val + 1 < u + 4), dite_T ht1]
            have hidx1 : (⟨3 + t.val + 1, by omega⟩ : Fin (u + 4)) = ⟨3 + (t.val + 1), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx1]; exact hHt i ⟨t.val + 1, ht1⟩
          · rw [dite_F (by omega : ¬ (3 + t.val + 1 < u + 4)), dite_F ht1]
        rw [htr, CRing.right_distrib]
        congr 1
        have htj : t = ⟨0, Nat.zero_lt_succ u⟩ := Fin.ext ht0
        rw [htj]; rfl
      · have hpos : 0 < t.val := by omega
        rw [dite_T (by omega : 0 < 3 + t.val), dite_T hpos, ite_F ht0, CRing.zero_add]
        congr 1; congr 1
        · have hidxm : (⟨3 + t.val - 1, by omega⟩ : Fin (u + 4)) = ⟨3 + (t.val - 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidxm]; exact hHt i ⟨t.val - 1, by omega⟩
        · by_cases ht1 : t.val + 1 < u + 1
          · rw [dite_T (by omega : 3 + t.val + 1 < u + 4), dite_T ht1]
            have hidxp : (⟨3 + t.val + 1, by omega⟩ : Fin (u + 4)) = ⟨3 + (t.val + 1), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidxp]; exact hHt i ⟨t.val + 1, ht1⟩
          · rw [dite_F (by omega : ¬ (3 + t.val + 1 < u + 4)), dite_F ht1]
    rw [sumFin_congr (u + 1) hsplit, sumFin_add]
    congr 1
    have hzero : ∀ t : Fin (u + 1),
        (if t.val = 0 then CRing.mul (h3 i) (xe0 j) else CRing.zero) =
        (if t = ⟨0, Nat.zero_lt_succ u⟩ then CRing.mul (h3 i) (xe0 j) else CRing.zero) := by
      intro t
      by_cases ht : t = ⟨0, Nat.zero_lt_succ u⟩
      · subst ht; rw [ite_T rfl, ite_T rfl]
      · have hne : t.val ≠ 0 := fun hc => ht (Fin.ext hc)
        rw [ite_F hne, ite_F ht]
    rw [sumFin_congr (u + 1) hzero, sumFin_ite_eq']
  rw [hpref, htail]
  unfold matAdd outer matMul matTrans
  generalize CRing.add (CRing.add (CRing.mul (h1 i) (h2 j)) (CRing.mul (h2 i) (h1 j)))
                       (CRing.add (CRing.mul (h2 i) (h3 j)) (CRing.mul (h3 i) (h2 j))) = P
  generalize sumFin (u + 1) (fun t => CRing.mul (sumFin (u + 1) (fun s => CRing.mul (X i s) (pathAdj (u + 1) s t))) (X j t)) = Q
  generalize CRing.mul (h3 i) (xe0 j) = A
  generalize CRing.mul (xe0 i) (h3 j) = B
  calc CRing.add (CRing.add P B) (CRing.add A Q)
      = CRing.add P (CRing.add B (CRing.add A Q)) := CRing.add_assoc P B (CRing.add A Q)
    _ = CRing.add P (CRing.add (CRing.add B A) Q) := by rw [← CRing.add_assoc B A Q]
    _ = CRing.add P (CRing.add Q (CRing.add A B)) := by rw [CRing.add_comm (CRing.add B A) Q, CRing.add_comm B A]

/-- Principal Theorem 21 (v4.1.0): Full ambient `R_0 .. R_5` invariance on the rank-1 locus for ALL `u >= 2`
    over ANY commutative ring `CRing R`. -/
theorem rank1_ambient_R0_to_R5_eq {u : Nat} (hu : 2 ≤ u)
    (h1 h2 c : Vec u R) (alpha : R) (x y : Vec (u + 1) R)
    (hf : scalarF x = scalarF y) (hg : scalarG alpha x = scalarG alpha y) :
    let hL : 0 < u + 4 := by omega
    let Hx := buildBalancedH h1 h2 (vecScale alpha c) (rank1Tail c x)
    let Hy := buildBalancedH h1 h2 (vecScale alpha c) (rank1Tail c y)
    ∀ k, k ≤ 5 → obsBlock hL Hx k = obsBlock hL Hy k := by
  intro hL Hx Hy
  have hL4_eq : L_block hL Hx 4 = L_block hL Hy 4 := by
    rw [L4_eq, L4_eq]
    unfold Hx Hy
    rw [buildBalancedH_HHt_general, buildBalancedH_HHt_general,
        rank1_A5_eq_scalar_outer, rank1_A5_eq_scalar_outer, hf]
  have hL5_eq : L_block hL Hx 5 = L_block hL Hy 5 := by
    rw [L5_eq, L5_eq]
    unfold Hx Hy
    rw [buildBalancedH_HTHt_general, buildBalancedH_HTHt_general,
        rank1_B5_eq_scalar_outer, rank1_B5_eq_scalar_outer, hg]
  have hc0 : matCol Hx ⟨0, hL⟩ = matCol Hy ⟨0, hL⟩ := rfl
  have hc1 : matCol Hx ⟨1, by omega⟩ = matCol Hy ⟨1, by omega⟩ := rfl
  have hc2 : matCol Hx ⟨2, by omega⟩ = matCol Hy ⟨2, by omega⟩ := rfl
  intro k hk
  match k with
  | 0 => unfold obsBlock L_block m_vec alpha_val iterM; rfl
  | 1 => unfold obsBlock L_block m_vec alpha_val iterM applyM eS eSLast; rfl
  | 2 =>
    unfold obsBlock
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i j
      change L_block hL Hx (1 + 1) i j = L_block hL Hy (1 + 1) i j
      rw [L_block_eq_dot, L_block_eq_dot, iterM_1_eS, iterM_1_eS, iterM_1_eS, iterM_1_eS]
    · funext i; unfold m_vec; rw [iterM_2_eSLast (by omega), iterM_2_eSLast (by omega)]
    · unfold alpha_val; rw [iterM_2_eSLast (by omega), iterM_2_eSLast (by omega)]
  | 3 =>
    unfold obsBlock
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i j
      change L_block hL Hx (1 + 2) i j = L_block hL Hy (1 + 2) i j
      rw [L_block_eq_dot, L_block_eq_dot, iterM_1_eS, iterM_1_eS, iterM_2_eS, iterM_2_eS]
      unfold State.dot eU; simp [vecDot_vecZero_left, vecDot_vecZero_right]
    · rw [m3_eq_col0, m3_eq_col0, hc0]
    · unfold alpha_val; rw [iterM_3_eSLast (by omega), iterM_3_eSLast (by omega)]
  | 4 =>
    unfold obsBlock
    refine Prod.ext hL4_eq (Prod.ext ?_ ?_)
    · rw [m4_eq_col1 (by omega), m4_eq_col1 (by omega), hc1]
    · change alpha_val hL Hx (2 + 2) = alpha_val hL Hy (2 + 2)
      rw [alpha_val_eq_dot, alpha_val_eq_dot, iterM_2_eSLast (by omega), iterM_2_eSLast (by omega), hc0]
  | 5 =>
    unfold obsBlock
    refine Prod.ext hL5_eq (Prod.ext ?_ ?_)
    · rw [m5_eq_col2 (by omega), m5_eq_col2 (by omega), hL4_eq, hc0, hc2]
    · change alpha_val hL Hx (2 + 3) = alpha_val hL Hy (2 + 3)
      rw [alpha_val_eq_dot, alpha_val_eq_dot, iterM_2_eSLast (by omega), iterM_2_eSLast (by omega),
          iterM_3_eSLast (by omega), iterM_3_eSLast (by omega)]
      unfold State.dot; dsimp only
      have hdot_w : ∀ H : Mat u (u + 4) R,
          vecDot (stdBasis (u + 4) ⟨1, by omega⟩)
                 (vecAdd (vecAdd (vecScale CRing.two (stdBasis (u + 4) ⟨0, hL⟩))
                                 (matVec (matTrans H) (matCol H ⟨0, hL⟩)))
                         (stdBasis (u + 4) ⟨2, by omega⟩)) =
          vecDot (matCol H ⟨0, hL⟩) (matCol H ⟨1, by omega⟩) := by
        intro H
        rw [vecDot_stdBasis_left]
        unfold vecAdd vecScale stdBasis
        have hne0 : (⟨1, by omega⟩ : Fin (u + 4)) ≠ ⟨0, hL⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        have hne2 : (⟨1, by omega⟩ : Fin (u + 4)) ≠ ⟨2, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        rw [ite_F hne0, ite_F hne2, CRing.mul_zero, CRing.zero_add, CRing.add_zero]
        exact matVec_trans_col H (matCol H ⟨0, hL⟩) ⟨1, by omega⟩
      rw [hdot_w Hx, hdot_w Hy, hc0, hc1]
  | k' + 6 => omega

end Rank1SingularFibers

section Rank1PositiveIntPair

private def onesVecInt (n : Nat) : Vec n Int := fun _ => 1
private def xIntA (u : Nat) : Vec (u + 1) Int := fun _ => 5
private def xIntB (u : Nat) : Vec (u + 1) Int :=
  fun k => if k.val = 0 then 7 else if k.val = u then 1 else 5

/-- Explicit all-`u ≥ 2` strictly positive integer rank-1 matrices sharing `R_0..R_5` and separating at `m_6`. -/
def H_rank1_A (u : Nat) : Mat u (u + 4) Int :=
  buildBalancedH (fiveOnes u) (fiveOnes u) (vecScale (5 : Int) (onesVecInt u)) (rank1Tail (onesVecInt u) (xIntA u))

def H_rank1_B (u : Nat) : Mat u (u + 4) Int :=
  buildBalancedH (fiveOnes u) (fiveOnes u) (vecScale (5 : Int) (onesVecInt u)) (rank1Tail (onesVecInt u) (xIntB u))

/-- Principal Theorem 22 (v4.1.0): For ALL `u >= 2`, `H_rank1_A u` and `H_rank1_B u` are strictly positive
    integer matrices, distinct, share all ambient moments `R_0..R_5`, and separate at `(m_6)_0` by `+2`. -/
theorem rank1_all_u_positive_int_pair {u : Nat} (hu : 2 ≤ u) :
    let hL : 0 < u + 4 := by omega
    (∀ i j, 0 < H_rank1_A u i j) ∧
    (∀ i j, 0 < H_rank1_B u i j) ∧
    H_rank1_A u ≠ H_rank1_B u ∧
    (∀ k, k ≤ 5 → obsBlock hL (H_rank1_A u) k = obsBlock hL (H_rank1_B u) k) ∧
    m_vec hL (H_rank1_B u) 6 ⟨0, by omega⟩ - m_vec hL (H_rank1_A u) 6 ⟨0, by omega⟩ = 2 := by
  intro hL
  have hposA : ∀ i j, 0 < H_rank1_A u i j := by
    intro i j; unfold H_rank1_A buildBalancedH fiveOnes vecScale onesVecInt rank1Tail outer xIntA
    by_cases j0 : j.val = 0
    · simp only [ite_T j0]; omega
    · by_cases j1 : j.val = 1
      · simp only [ite_F j0, ite_T j1]; omega
      · by_cases j2 : j.val = 2
        · simp only [ite_F j0, ite_F j1, ite_T j2, crInt_mul]; omega
        · simp only [ite_F j0, ite_F j1, ite_F j2, crInt_mul]; omega
  have hposB : ∀ i j, 0 < H_rank1_B u i j := by
    intro i j; unfold H_rank1_B buildBalancedH fiveOnes vecScale onesVecInt rank1Tail outer xIntB
    by_cases j0 : j.val = 0
    · simp only [ite_T j0]; omega
    · by_cases j1 : j.val = 1
      · simp only [ite_F j0, ite_T j1]; omega
      · by_cases j2 : j.val = 2
        · simp only [ite_F j0, ite_F j1, ite_T j2, crInt_mul]; omega
        · simp only [ite_F j0, ite_F j1, ite_F j2, crInt_mul]
          by_cases k0 : j.val - 3 = 0
          · simp only [ite_T k0]; omega
          · by_cases ku : j.val - 3 = u
            · simp only [ite_F k0, ite_T ku]; omega
            · simp only [ite_F k0, ite_F ku]; omega
  have hne : H_rank1_A u ≠ H_rank1_B u := by
    intro heq
    have h03 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨3, by omega⟩
    unfold H_rank1_A H_rank1_B buildBalancedH rank1Tail outer onesVecInt xIntA xIntB at h03
    dsimp only at h03
    have hn0 : (3 : Nat) ≠ 0 := by omega
    have hn1 : (3 : Nat) ≠ 1 := by omega
    have hn2 : (3 : Nat) ≠ 2 := by omega
    rw [ite_F hn0, ite_F hn1, ite_F hn2, ite_F hn0, ite_F hn1, ite_F hn2] at h03
    change (1 : Int) * 5 = (1 : Int) * (if (3 : Nat) - 3 = 0 then 7 else if 3 - 3 = u then 1 else 5) at h03
    simp only [Nat.sub_self, ite_true] at h03
    omega
  have hf : scalarF (xIntA u) = scalarF (xIntB u) := by
    unfold scalarF vecDot
    change sumFin (R := Int) (u + 1) (fun k => xIntA u k * xIntA u k) =
           sumFin (R := Int) (u + 1) (fun k => xIntB u k * xIntB u k)
    rw [sumFin_eq_cast (R := Int) (by omega : u + 1 = 1 + (u - 1) + 1),
        sumFin_eq_cast (R := Int) (by omega : u + 1 = 1 + (u - 1) + 1),
        sumFin_add_split (R := Int) (1 + (u - 1)) 1,
        sumFin_add_split (R := Int) 1 (u - 1),
        sumFin_add_split (R := Int) (1 + (u - 1)) 1,
        sumFin_add_split (R := Int) 1 (u - 1)]
    have hmid :
        sumFin (R := Int) (u - 1) (fun k => xIntA u ⟨1 + k.val, by have := k.isLt; omega⟩ *
                                            xIntA u ⟨1 + k.val, by have := k.isLt; omega⟩) =
        sumFin (R := Int) (u - 1) (fun k => xIntB u ⟨1 + k.val, by have := k.isLt; omega⟩ *
                                            xIntB u ⟨1 + k.val, by have := k.isLt; omega⟩) := by
      refine sumFin_congr (R := Int) (u - 1) (fun k => ?_)
      unfold xIntA xIntB
      have h2 : 1 + k.val ≠ u := by have := k.isLt; omega
      simp [h2]
    rw [hmid]
    simp only [sumFin, crInt_zero, crInt_add, Int.zero_add, Fin.val_last]
    unfold xIntA xIntB
    have h0u : (0 : Nat) ≠ u := by omega
    have hu0 : 1 + (u - 1) + 0 ≠ 0 := by omega
    have huu : 1 + (u - 1) + 0 = u := by omega
    simp only [ite_true, ite_F h0u, ite_F hu0, ite_T huu]
    omega
  have hg : scalarG (5 : Int) (xIntA u) = scalarG (5 : Int) (xIntB u) := by
    unfold scalarG vecDot
    change (sumFin (R := Int) (u + 1) (fun k => xIntA u k * matVec (pathAdj (u + 1)) (xIntA u) k)) +
           (2 * (5 * xIntA u ⟨0, Nat.zero_lt_succ u⟩)) =
           (sumFin (R := Int) (u + 1) (fun k => xIntB u k * matVec (pathAdj (u + 1)) (xIntB u) k)) +
           (2 * (5 * xIntB u ⟨0, Nat.zero_lt_succ u⟩))
    have hdiff :
        sumFin (R := Int) (u + 1) (fun k => xIntB u k * matVec (pathAdj (u + 1)) (xIntB u) k) -
        sumFin (R := Int) (u + 1) (fun k => xIntA u k * matVec (pathAdj (u + 1)) (xIntA u) k) = -20 := by
      have hsub :
          sumFin (R := Int) (u + 1) (fun k => xIntB u k * matVec (pathAdj (u + 1)) (xIntB u) k) -
          sumFin (R := Int) (u + 1) (fun k => xIntA u k * matVec (pathAdj (u + 1)) (xIntA u) k) =
          sumFin (R := Int) (u + 1) (fun k =>
            xIntB u k * matVec (pathAdj (u + 1)) (xIntB u) k -
            xIntA u k * matVec (pathAdj (u + 1)) (xIntA u) k) := by
        symm
        exact sumFin_sub (R := Int) (u + 1)
          (fun k => xIntB u k * matVec (pathAdj (u + 1)) (xIntB u) k)
          (fun k => xIntA u k * matVec (pathAdj (u + 1)) (xIntA u) k)
      rw [hsub]
      by_cases hu2 : u = 2
      · subst hu2
        decide
      · have hu3 : 3 ≤ u := by omega
        rw [sumFin_eq_cast (R := Int) (by omega : u + 1 = 2 + (u - 3) + 2),
            sumFin_add_split (R := Int) (2 + (u - 3)) 2,
            sumFin_add_split (R := Int) 2 (u - 3)]
        have hmid :
            sumFin (R := Int) (u - 3) (fun k =>
              xIntB u ⟨2 + k.val, by have := k.isLt; omega⟩ *
                matVec (pathAdj (u + 1)) (xIntB u) ⟨2 + k.val, by have := k.isLt; omega⟩ -
              xIntA u ⟨2 + k.val, by have := k.isLt; omega⟩ *
                matVec (pathAdj (u + 1)) (xIntA u) ⟨2 + k.val, by have := k.isLt; omega⟩) = 0 := by
          rw [sumFin_congr (R := Int) (u - 3) (g := fun _ => (0 : Int)) (fun k => by
            have hk_pos : 0 < 2 + k.val := by omega
            have hk_lt : 2 + k.val + 1 < u + 1 := by have := k.isLt; omega
            rw [matVec_pathAdj_entry, matVec_pathAdj_entry,
                dite_T hk_pos, dite_T hk_lt, dite_T hk_pos, dite_T hk_lt]
            unfold xIntA xIntB
            have c1 : 2 + k.val ≠ 0 := by omega
            have c2 : 2 + k.val ≠ u := by have := k.isLt; omega
            have c3 : 2 + k.val - 1 ≠ 0 := by omega
            have c4 : 2 + k.val - 1 ≠ u := by have := k.isLt; omega
            have c5 : 2 + k.val + 1 ≠ 0 := by omega
            have c6 : 2 + k.val + 1 ≠ u := by have := k.isLt; omega
            simp only [ite_F c1, ite_F c2, ite_F c3, ite_F c4, ite_F c5, ite_F c6, crInt_add]
            omega)]
          exact sumFin_zero (R := Int) (u - 3)
        rw [hmid, crInt_add, crInt_add, Int.add_zero]
        simp only [sumFin, crInt_zero, crInt_add, Int.zero_add, Fin.val_castSucc, Fin.val_last]
        rw [matVec_pathAdj_entry, matVec_pathAdj_entry, matVec_pathAdj_entry, matVec_pathAdj_entry,
            matVec_pathAdj_entry, matVec_pathAdj_entry, matVec_pathAdj_entry, matVec_pathAdj_entry]
        have lt0 : ¬ (0 < (0 : Nat)) := by omega
        have lt1 : (0 : Nat) + 1 < u + 1 := by omega
        have lt2 : 0 < (1 : Nat) := by omega
        have lt3 : (1 : Nat) + 1 < u + 1 := by omega
        have lt4 : 0 < 2 + (u - 3) + 0 := by omega
        have lt5 : 2 + (u - 3) + 0 + 1 < u + 1 := by omega
        have lt6 : 0 < 2 + (u - 3) + 1 := by omega
        have lt7 : ¬ (2 + (u - 3) + 1 + 1 < u + 1) := by omega
        simp only [dite_F lt0, dite_T lt1, dite_T lt2, dite_T lt3, dite_T lt4, dite_T lt5, dite_T lt6, dite_F lt7]
        unfold xIntA xIntB
        have p1 : (0 : Nat) + 1 ≠ 0 := by omega
        have p2 : (0 : Nat) + 1 ≠ u := by omega
        have p4 : (1 : Nat) ≠ u := by omega
        have p5 : (1 : Nat) - 1 = 0 := rfl
        have p6 : (1 : Nat) + 1 ≠ 0 := by omega
        have p7 : (1 : Nat) + 1 ≠ u := by omega
        have p8 : 2 + (u - 3) + 0 ≠ 0 := by omega
        have p9 : 2 + (u - 3) + 0 ≠ u := by omega
        have p10 : 2 + (u - 3) + 0 - 1 ≠ 0 := by omega
        have p11 : 2 + (u - 3) + 0 - 1 ≠ u := by omega
        have p12 : 2 + (u - 3) + 0 + 1 ≠ 0 := by omega
        have p13 : 2 + (u - 3) + 0 + 1 = u := by omega
        have p14 : 2 + (u - 3) + 1 ≠ 0 := by omega
        have p15 : 2 + (u - 3) + 1 = u := by omega
        have p16 : 2 + (u - 3) + 1 - 1 ≠ 0 := by omega
        have p17 : 2 + (u - 3) + 1 - 1 ≠ u := by omega
        simp only [ite_true, ite_F p1, ite_F p2, ite_F p6, ite_F p7,
                   ite_F p8, ite_F p9, ite_F p10, ite_F p11, ite_F p12, ite_T p13,
                   ite_F p16, ite_F p17, crInt_zero, crInt_add]
        omega
    have hxA0 : xIntA u ⟨0, Nat.zero_lt_succ u⟩ = 5 := rfl
    have hxB0 : xIntB u ⟨0, Nat.zero_lt_succ u⟩ = 7 := rfl
    rw [hxA0, hxB0]
    omega
  have hR05 : ∀ k, k ≤ 5 → obsBlock hL (H_rank1_A u) k = obsBlock hL (H_rank1_B u) k :=
    rank1_ambient_R0_to_R5_eq hu (fiveOnes u) (fiveOnes u) (onesVecInt u) (5 : Int) (xIntA u) (xIntB u) hf hg
  have hm6_gap : m_vec hL (H_rank1_B u) 6 ⟨0, by omega⟩ - m_vec hL (H_rank1_A u) 6 ⟨0, by omega⟩ = 2 := by
    have hL4_eq : L_block hL (H_rank1_A u) 4 = L_block hL (H_rank1_B u) 4 :=
      congrArg Prod.fst (hR05 4 (by omega))
    have hL5_eq : L_block hL (H_rank1_A u) 5 = L_block hL (H_rank1_B u) 5 :=
      congrArg Prod.fst (hR05 5 (by omega))
    have hc0 : matCol (H_rank1_A u) ⟨0, hL⟩ = matCol (H_rank1_B u) ⟨0, hL⟩ := rfl
    have hc1 : matCol (H_rank1_A u) ⟨1, by omega⟩ = matCol (H_rank1_B u) ⟨1, by omega⟩ := rfl
    rw [m6_eq, m6_eq, ← hL4_eq, ← hL5_eq, ← hc0, ← hc1]
    unfold vecAdd
    simp only [crInt_add]
    have hB3 : matCol (H_rank1_B u) ⟨3, by omega⟩ ⟨0, by omega⟩ = 7 := by
      unfold matCol H_rank1_B buildBalancedH rank1Tail outer onesVecInt xIntB; rfl
    have hA3 : matCol (H_rank1_A u) ⟨3, by omega⟩ ⟨0, by omega⟩ = 5 := by
      unfold matCol H_rank1_A buildBalancedH rank1Tail outer onesVecInt xIntA; rfl
    rw [hB3, hA3]; omega
  exact ⟨hposA, hposB, hne, hR05, hm6_gap⟩

end Rank1PositiveIntPair

-- ============================================================================
-- PART 7: All-u Constructive Unimodular Hankel-Rank Witness (v4.1.0, Remark 7.1)
-- ============================================================================

section AllUHankelRank

variable {R : Type} [CRing R]

/-- Sparse Remark 7.1 witness `H_sp = [0, 0, 0 | I_u | 0] : Mat u (u + 4) R`. -/
def H_hankel_wit (u : Nat) : Mat u (u + 4) R :=
  fun i j => if j.val = i.val + 3 then CRing.one else CRing.zero

/-- Basis state `e_{W_j}` (`j : Fin L`) in `State u L R`. -/
def eW {u L : Nat} (j : Fin L) : State u L R :=
  ⟨vecZero u, CRing.zero, vecZero u, stdBasis L j⟩

private theorem matVec_H_hankel_stdBasis {u : Nat} (j : Fin (u + 4)) :
    matVec (H_hankel_wit (R := R) u) (stdBasis (u + 4) j) =
    fun i => if j.val = i.val + 3 then CRing.one else CRing.zero := by
  funext i; unfold matVec H_hankel_wit stdBasis
  have hc : ∀ k : Fin (u + 4),
      CRing.mul (if k.val = i.val + 3 then (CRing.one : R) else CRing.zero)
                (if k = j then CRing.one else CRing.zero) =
      if k = j then (if j.val = i.val + 3 then CRing.one else CRing.zero) else CRing.zero := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp [CRing.mul_one]
    · simp [hkj, CRing.mul_zero]
  rw [sumFin_congr (u + 4) hc, sumFin_ite_eq']

private theorem matVec_H_hankel_trans_stdBasis {u : Nat} (i : Fin u) :
    matVec (matTrans (H_hankel_wit (R := R) u)) (stdBasis u i) =
    stdBasis (u + 4) ⟨i.val + 3, by have := i.isLt; omega⟩ := by
  funext j; unfold matVec matTrans H_hankel_wit stdBasis
  have hc : ∀ k : Fin u,
      CRing.mul (if j.val = k.val + 3 then (CRing.one : R) else CRing.zero)
                (if k = i then CRing.one else CRing.zero) =
      if k = i then (if j = ⟨i.val + 3, by have := i.isLt; omega⟩ then CRing.one else CRing.zero) else CRing.zero := by
    intro k
    by_cases hki : k = i
    · subst hki
      have hiff : (j.val = k.val + 3) ↔ (j = ⟨k.val + 3, by have := k.isLt; omega⟩) :=
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      by_cases hj : j = ⟨k.val + 3, by have := k.isLt; omega⟩
      · simp [hj, CRing.mul_one]
      · have hne : j.val ≠ k.val + 3 := fun hc => hj (hiff.mp hc)
        simp [hne, hj, CRing.zero_mul]
    · simp [hki, CRing.mul_zero]
  rw [sumFin_congr u hc, sumFin_ite_eq']

/-- Principal Theorem 23 (v4.1.0, Remark 7.1): Exact closed-form Krylov columns `V_0, V_1, V_2` and
    `V_3[:, u-1], V_3[:, u]` for `H_sp = [0, 0, 0 | I_u | 0]` for ALL `u >= 2` over ANY `CRing R`. -/
theorem hankel_witness_krylov_states {u : Nat} (hu : 2 ≤ u) :
    let hL : 0 < u + 4 := by omega
    let H := H_hankel_wit (R := R) u
    (∀ i : Fin u, iterM hL H 1 (eS i) = eU i) ∧
    (iterM hL H 1 eSLast = eW ⟨0, hL⟩) ∧
    (∀ i : Fin u, iterM hL H 2 (eS i) = State.add (eS i) (eW ⟨i.val + 3, by have := i.isLt; omega⟩)) ∧
    (iterM hL H 2 eSLast = State.add eSLast (eW ⟨1, by omega⟩)) ∧
    (iterM hL H 3 (eS ⟨u - 1, by omega⟩) =
      State.add (State.scale CRing.two (eU ⟨u - 1, by omega⟩))
                (State.add (eW ⟨u + 1, by omega⟩) (eW ⟨u + 3, by omega⟩))) ∧
    (iterM hL H 3 eSLast =
      State.add (State.scale CRing.two (eW ⟨0, hL⟩)) (eW ⟨2, by omega⟩)) := by
  intro hL H
  have hmatVec_zero : ∀ {m n : Nat} (A : Mat m n R), matVec A (vecZero n) = vecZero m := by
    intro m n A; funext r; unfold matVec vecZero
    rw [sumFin_congr n (g := fun _ => CRing.zero) (fun _ => CRing.mul_zero _)]; exact sumFin_zero n
  have hv1S : ∀ i : Fin u, iterM hL H 1 (eS i) = eU i := fun i => iterM_1_eS hL H i
  have hv1L : iterM hL H 1 eSLast = eW ⟨0, hL⟩ := by
    change applyM hL H eSLast = eW ⟨0, hL⟩
    unfold applyM eSLast eW
    rw [State.mk.injEq]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [hmatVec_zero]; funext i; unfold vecAdd vecZero; exact CRing.zero_add CRing.zero
    · rw [hmatVec_zero, hmatVec_zero]; funext j; unfold vecAdd vecZero stdBasis; dsimp only
      rw [CRing.add_zero, CRing.add_zero]
      have h0 : (j.val = 0) ↔ (j = ⟨0, hL⟩) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      by_cases hj : j = ⟨0, hL⟩
      · rw [ite_T (h0.mpr hj), ite_T hj]
      · rw [ite_F (fun hc => hj (h0.mp hc)), ite_F hj]
  have hv2S : ∀ i : Fin u, iterM hL H 2 (eS i) = State.add (eS i) (eW ⟨i.val + 3, by have := i.isLt; omega⟩) := by
    intro i
    change applyM hL H (iterM hL H 1 (eS i)) = _
    rw [hv1S i]
    unfold applyM eU State.add eS eW
    rw [State.mk.injEq]; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext r; unfold vecAdd vecZero; exact (CRing.add_zero _).symm
    · unfold vecZero; exact (CRing.add_zero _).symm
    · rw [hmatVec_zero]
    · rw [hmatVec_zero]; funext j; unfold vecAdd vecZero; dsimp only
      have h0 : (if j.val = 0 then (CRing.zero : R) else CRing.zero) = CRing.zero := by split <;> rfl
      rw [h0, CRing.zero_add, CRing.add_zero, CRing.zero_add]
      exact congrFun (matVec_H_hankel_trans_stdBasis (R := R) i) j
  have hv2L : iterM hL H 2 eSLast = State.add eSLast (eW ⟨1, by omega⟩) := by
    change applyM hL H (iterM hL H 1 eSLast) = _
    rw [hv1L]
    unfold applyM eW State.add eSLast
    rw [State.mk.injEq]; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext r; unfold vecAdd vecZero; exact (CRing.zero_add _).symm
    · unfold stdBasis; rw [ite_T rfl, CRing.add_zero]
    · funext r; unfold vecAdd vecZero
      rw [CRing.zero_add, CRing.zero_add, congrFun (matVec_H_hankel_stdBasis (R := R) ⟨0, hL⟩) r]
      exact ite_F (by omega : (0 : Nat) ≠ r.val + 3)
    · rw [hmatVec_zero]; funext j; unfold vecAdd vecZero; dsimp only
      have h0 : (if j.val = 0 then (CRing.zero : R) else CRing.zero) = CRing.zero := by split <;> rfl
      rw [h0, CRing.zero_add, CRing.zero_add, CRing.zero_add, matVec_pathAdj_entry]
      unfold stdBasis
      by_cases hj1 : j = ⟨1, by omega⟩
      · subst hj1
        rw [dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), ite_T rfl]
        have h10 : (⟨(1 : Nat) - 1, by omega⟩ : Fin (u + 4)) = ⟨0, hL⟩ := rfl
        have h20 : (⟨(1 : Nat) + 1, by omega⟩ : Fin (u + 4)) ≠ ⟨0, hL⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        rw [ite_T h10, ite_F h20, CRing.add_zero]
      · rw [ite_F hj1]
        have hleft : (if h : 0 < j.val then (if (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (u + 4)) = ⟨0, hL⟩ then (CRing.one : R) else CRing.zero) else CRing.zero) = CRing.zero := by
          by_cases hp : 0 < j.val
          · rw [dite_T hp]
            exact ite_F (fun hc => hj1 (Fin.ext (by have hv := congrArg Fin.val hc; dsimp only at hv ⊢; omega)))
          · exact dite_F hp
        have hright : (if h : j.val + 1 < u + 4 then (if (⟨j.val + 1, h⟩ : Fin (u + 4)) = ⟨0, hL⟩ then (CRing.one : R) else CRing.zero) else CRing.zero) = CRing.zero := by
          by_cases hp : j.val + 1 < u + 4
          · rw [dite_T hp]
            exact ite_F (fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega)
          · exact dite_F hp
        rw [hleft, hright, CRing.zero_add]
  have hv3U : iterM hL H 3 (eS ⟨u - 1, by omega⟩) =
      State.add (State.scale CRing.two (eU ⟨u - 1, by omega⟩))
                (State.add (eW ⟨u + 1, by omega⟩) (eW ⟨u + 3, by omega⟩)) := by
    change applyM hL H (iterM hL H 2 (eS ⟨u - 1, by omega⟩)) = _
    rw [hv2S ⟨u - 1, by omega⟩, applyM_add]
    have hidx : (⟨(u - 1) + 3, by omega⟩ : Fin (u + 4)) = ⟨u + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx]
    have hM_eS : applyM hL H (eS ⟨u - 1, by omega⟩) = eU ⟨u - 1, by omega⟩ := hv1S ⟨u - 1, by omega⟩
    rw [hM_eS]
    unfold applyM eU eW State.add State.scale
    rw [State.mk.injEq]; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext r; unfold vecAdd vecScale vecZero; rw [CRing.mul_zero, CRing.zero_add, CRing.zero_add]
    · unfold stdBasis
      rw [ite_F (fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega),
          CRing.mul_zero, CRing.zero_add, CRing.zero_add]
    · funext r; unfold vecAdd vecScale vecZero
      rw [CRing.zero_add, CRing.add_zero, CRing.add_zero,
          congrFun (matVec_H_hankel_stdBasis (R := R) ⟨u + 2, by omega⟩) r]
      unfold stdBasis
      have hiff : (u + 2 = r.val + 3) ↔ (r = ⟨u - 1, by omega⟩) :=
        ⟨fun h => Fin.ext (by dsimp only; omega), fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
      by_cases hr : r = ⟨u - 1, by omega⟩
      · rw [ite_T hr, ite_T (hiff.mpr hr), CRing.mul_one, CRing.two]
      · rw [ite_F hr, ite_F (fun hc => hr (hiff.mp hc)), CRing.zero_add, CRing.mul_zero]
    · rw [hmatVec_zero]; funext j; unfold vecAdd vecScale vecZero; dsimp only
      have h0 : (if j.val = 0 then (CRing.zero : R) else CRing.zero) = CRing.zero := by split <;> rfl
      rw [h0, CRing.zero_add, CRing.zero_add, CRing.zero_add, CRing.mul_zero, CRing.zero_add, matVec_pathAdj_entry]
      unfold stdBasis
      by_cases hj1 : j = ⟨u + 1, by omega⟩
      · subst hj1
        rw [dite_T (by dsimp only; omega), dite_T (by dsimp only; omega)]
        have hL1 : (⟨(u + 1) - 1, by omega⟩ : Fin (u + 4)) ≠ ⟨u + 2, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        have hR1 : (⟨(u + 1) + 1, by omega⟩ : Fin (u + 4)) = ⟨u + 2, by omega⟩ := rfl
        have hne2 : (⟨u + 1, by omega⟩ : Fin (u + 4)) ≠ ⟨u + 3, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        rw [ite_F hL1, ite_T hR1, ite_T rfl, ite_F hne2, CRing.zero_add, CRing.add_zero]
      · by_cases hj2 : j = ⟨u + 3, by omega⟩
        · subst hj2
          rw [dite_T (by dsimp only; omega), dite_F (by dsimp only; omega), ite_F hj1, ite_T rfl]
          have hL2 : (⟨(u + 3) - 1, by omega⟩ : Fin (u + 4)) = ⟨u + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [ite_T hL2, CRing.add_zero, CRing.zero_add]
        · rw [ite_F hj1, ite_F hj2, CRing.zero_add]
          have hL3 : (if h : 0 < j.val then (if (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (u + 4)) = ⟨u + 2, by omega⟩ then (CRing.one : R) else CRing.zero) else CRing.zero) = CRing.zero := by
            by_cases hp : 0 < j.val
            · rw [dite_T hp]
              exact ite_F (fun hc => hj2 (Fin.ext (by have hv := congrArg Fin.val hc; dsimp only at hv ⊢; omega)))
            · exact dite_F hp
          have hR3 : (if h : j.val + 1 < u + 4 then (if (⟨j.val + 1, h⟩ : Fin (u + 4)) = ⟨u + 2, by omega⟩ then (CRing.one : R) else CRing.zero) else CRing.zero) = CRing.zero := by
            by_cases hp : j.val + 1 < u + 4
            · rw [dite_T hp]
              exact ite_F (fun hc => hj1 (Fin.ext (by have hv := congrArg Fin.val hc; dsimp only at hv ⊢; omega)))
            · exact dite_F hp
          rw [hL3, hR3, CRing.zero_add]
  have hv3L : iterM hL H 3 eSLast =
      State.add (State.scale CRing.two (eW ⟨0, hL⟩)) (eW ⟨2, by omega⟩) := by
    change applyM hL H (iterM hL H 2 eSLast) = _
    rw [hv2L, applyM_add]
    have hM_sL : applyM hL H eSLast = eW ⟨0, hL⟩ := hv1L
    rw [hM_sL]
    unfold applyM eW State.add State.scale
    rw [State.mk.injEq]; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext r; unfold vecAdd vecScale vecZero; rw [CRing.mul_zero, CRing.zero_add]
    · unfold stdBasis
      rw [ite_F (fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega),
          CRing.mul_zero, CRing.zero_add]
    · funext r; unfold vecAdd vecScale vecZero
      rw [CRing.zero_add, CRing.zero_add, CRing.mul_zero, CRing.zero_add,
          congrFun (matVec_H_hankel_stdBasis (R := R) ⟨1, by omega⟩) r]
      exact ite_F (by omega : (1 : Nat) ≠ r.val + 3)
    · rw [hmatVec_zero]; funext j; unfold vecAdd vecScale vecZero; dsimp only
      have h0 : (if j.val = 0 then (CRing.zero : R) else CRing.zero) = CRing.zero := by split <;> rfl
      rw [h0, CRing.zero_add, CRing.zero_add, matVec_pathAdj_entry]
      unfold stdBasis
      by_cases hj0 : j = ⟨0, hL⟩
      · subst hj0
        rw [dite_F (by dsimp only; omega), dite_T (by dsimp only; omega), ite_T rfl]
        have hR0 : (⟨0 + 1, by omega⟩ : Fin (u + 4)) = ⟨1, by omega⟩ := rfl
        have hne2 : (⟨0, hL⟩ : Fin (u + 4)) ≠ ⟨2, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
        rw [ite_T hR0, ite_F hne2, CRing.zero_add, CRing.mul_one, CRing.add_zero, CRing.two]
      · by_cases hj2 : j = ⟨2, by omega⟩
        · subst hj2
          rw [dite_T (by dsimp only; omega), dite_T (by dsimp only; omega), ite_F hj0, ite_T rfl]
          have hL2 : (⟨2 - 1, by omega⟩ : Fin (u + 4)) = ⟨1, by omega⟩ := rfl
          have hR2 : (⟨2 + 1, by omega⟩ : Fin (u + 4)) ≠ ⟨1, by omega⟩ := fun hc => by have hv := congrArg Fin.val hc; dsimp only at hv; omega
          rw [ite_T hL2, ite_F hR2, CRing.add_zero, CRing.zero_add, CRing.mul_zero, CRing.zero_add]
        · rw [ite_F hj0, ite_F hj2, CRing.zero_add, CRing.mul_zero, CRing.zero_add]
          have hL3 : (if h : 0 < j.val then (if (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (u + 4)) = ⟨1, by omega⟩ then (CRing.one : R) else CRing.zero) else CRing.zero) = CRing.zero := by
            by_cases hp : 0 < j.val
            · rw [dite_T hp]
              exact ite_F (fun hc => hj2 (Fin.ext (by have hv := congrArg Fin.val hc; dsimp only at hv ⊢; omega)))
            · exact dite_F hp
          have hR3 : (if h : j.val + 1 < u + 4 then (if (⟨j.val + 1, h⟩ : Fin (u + 4)) = ⟨1, by omega⟩ then (CRing.one : R) else CRing.zero) else CRing.zero) = CRing.zero := by
            by_cases hp : j.val + 1 < u + 4
            · rw [dite_T hp]
              exact ite_F (fun hc => hj0 (Fin.ext (by have hv := congrArg Fin.val hc; dsimp only at hv ⊢; omega)))
            · exact dite_F hp
          rw [hL3, hR3, CRing.zero_add]
  exact ⟨hv1S, hv1L, hv2S, hv2L, hv3U, hv3L⟩

/-- Flatten a `State u (u + 4) R` into a coordinate vector of length `3u + 5`. -/
def stateToVec {u : Nat} (st : State u (u + 4) R) : Vec (3 * u + 5) R :=
  fun r =>
    if hr1 : r.val < u then st.s ⟨r.val, hr1⟩
    else if hru : r.val = u then st.sLast
    else if hr2 : r.val < 2 * u + 1 then st.uVec ⟨r.val - (u + 1), by omega⟩
    else st.w ⟨r.val - (2 * u + 1), by have := r.isLt; omega⟩

/-- The `(3u+5)` selected Krylov columns `D_u = [V_0, V_1, V_2, V_3[:, u-1], V_3[:, u]]` as states. -/
def hankelSelectedState {u : Nat} (hu : 2 ≤ u) (c : Fin (3 * u + 5)) : State u (u + 4) R :=
  let hL : 0 < u + 4 := by omega
  let H := H_hankel_wit (R := R) u
  if hc0 : c.val < u then iterM hL H 0 (eS ⟨c.val, hc0⟩)
  else if hcu : c.val = u then iterM hL H 0 eSLast
  else if hc1 : c.val < 2 * u + 1 then iterM hL H 1 (eS ⟨c.val - (u + 1), by omega⟩)
  else if hc1L : c.val = 2 * u + 1 then iterM hL H 1 eSLast
  else if hc2 : c.val < 3 * u + 2 then iterM hL H 2 (eS ⟨c.val - (2 * u + 2), by omega⟩)
  else if hc2L : c.val = 3 * u + 2 then iterM hL H 2 eSLast
  else if hc3U : c.val = 3 * u + 3 then iterM hL H 3 (eS ⟨u - 1, by omega⟩)
  else iterM hL H 3 eSLast

/-- The `(3u + 5) × (3u + 5)` selected Krylov minor matrix `D_u`. -/
def hankelMinorD {u : Nat} (hu : 2 ≤ u) : Mat (3 * u + 5) (3 * u + 5) R :=
  fun r c => stateToVec (hankelSelectedState (R := R) hu c) r

/-- Explicit universal integer inverse `D_u^{-1}` over ANY `CRing R`. -/
def hankelMinorDInv {u : Nat} (_hu : 2 ≤ u) : Mat (3 * u + 5) (3 * u + 5) R :=
  fun c r =>
    if c.val < u then
      if r.val = c.val then CRing.one
      else if r.val = 2 * u + 4 + c.val then CRing.neg CRing.one
      else if c.val = u - 2 ∧ r.val = 3 * u + 4 then CRing.one
      else CRing.zero
    else if c.val = u then
      if r.val = u then CRing.one
      else if r.val = 2 * u + 2 then CRing.neg CRing.one
      else CRing.zero
    else if c.val < 2 * u + 1 then
      if r.val = c.val then CRing.one
      else if c.val = 2 * u ∧ r.val = 3 * u + 4 then CRing.neg CRing.two
      else CRing.zero
    else if c.val = 2 * u + 1 then
      if r.val = 2 * u + 1 then CRing.one
      else if r.val = 2 * u + 3 then CRing.neg CRing.two
      else CRing.zero
    else if c.val < 3 * u + 2 then
      if r.val = c.val + 2 then CRing.one
      else if c.val = 3 * u ∧ r.val = 3 * u + 4 then CRing.neg CRing.one
      else CRing.zero
    else if c.val = 3 * u + 2 then
      if r.val = 2 * u + 2 then CRing.one else CRing.zero
    else if c.val = 3 * u + 3 then
      if r.val = 3 * u + 4 then CRing.one else CRing.zero
    else
      if r.val = 2 * u + 3 then CRing.one else CRing.zero

-- Clean stateToVec evaluation lemmas on basis states and operations
private theorem stateToVec_add {u : Nat} (a b : State u (u + 4) R) (r : Fin (3 * u + 5)) :
    stateToVec (State.add a b) r = CRing.add (stateToVec a r) (stateToVec b r) := by
  unfold stateToVec State.add
  by_cases h1 : r.val < u
  · simp [h1, vecAdd]
  · by_cases h2 : r.val = u
    · simp [h2]
    · by_cases h3 : r.val < 2 * u + 1
      · simp [h1, h2, h3, vecAdd]
      · simp [h1, h2, h3, vecAdd]

private theorem stateToVec_scale {u : Nat} (s : R) (a : State u (u + 4) R) (r : Fin (3 * u + 5)) :
    stateToVec (State.scale s a) r = CRing.mul s (stateToVec a r) := by
  unfold stateToVec State.scale
  by_cases h1 : r.val < u
  · simp [h1, vecScale]
  · by_cases h2 : r.val = u
    · simp [h2]
    · by_cases h3 : r.val < 2 * u + 1
      · simp [h1, h2, h3, vecScale]
      · simp [h1, h2, h3, vecScale]

private theorem stateToVec_eS {u : Nat} (i : Fin u) (r : Fin (3 * u + 5)) :
    stateToVec (eS (L := u + 4) (R := R) i) r = if r.val = i.val then CRing.one else CRing.zero := by
  unfold stateToVec eS stdBasis vecZero
  by_cases h1 : r.val < u
  · rw [dite_T h1]; dsimp only
    by_cases heq : r.val = i.val
    · rw [ite_T (Fin.ext heq), ite_T heq]
    · rw [ite_F (fun h => heq (congrArg Fin.val h)), ite_F heq]
  · rw [dite_F h1, ite_F (by have := i.isLt; omega)]
    by_cases h2 : r.val = u
    · rw [dite_T h2]
    · rw [dite_F h2]
      by_cases h3 : r.val < 2 * u + 1 <;> simp [h3]

private theorem stateToVec_eSLast {u : Nat} (r : Fin (3 * u + 5)) :
    stateToVec (eSLast (u := u) (L := u + 4) (R := R)) r = if r.val = u then CRing.one else CRing.zero := by
  unfold stateToVec eSLast vecZero
  by_cases h1 : r.val < u
  · rw [dite_T h1, ite_F (by omega)]
  · rw [dite_F h1]
    by_cases h2 : r.val = u
    · rw [dite_T h2, ite_T h2]
    · rw [dite_F h2, ite_F h2]
      by_cases h3 : r.val < 2 * u + 1 <;> simp [h3]

private theorem stateToVec_eU {u : Nat} (i : Fin u) (r : Fin (3 * u + 5)) :
    stateToVec (eU (L := u + 4) (R := R) i) r = if r.val = u + 1 + i.val then CRing.one else CRing.zero := by
  unfold stateToVec eU stdBasis vecZero
  by_cases h1 : r.val < u
  · rw [dite_T h1, ite_F (by omega)]
  · rw [dite_F h1]
    by_cases h2 : r.val = u
    · rw [dite_T h2, ite_F (by omega)]
    · rw [dite_F h2]
      by_cases h3 : r.val < 2 * u + 1
      · rw [dite_T h3]; dsimp only
        by_cases heq : r.val = u + 1 + i.val
        · rw [ite_T (Fin.ext (by dsimp only; omega)), ite_T heq]
        · rw [ite_F (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega), ite_F heq]
      · rw [dite_F h3, ite_F (by have := i.isLt; omega)]

private theorem stateToVec_eW {u : Nat} (j : Fin (u + 4)) (r : Fin (3 * u + 5)) :
    stateToVec (eW (u := u) (L := u + 4) (R := R) j) r = if r.val = 2 * u + 1 + j.val then CRing.one else CRing.zero := by
  unfold stateToVec eW stdBasis vecZero
  by_cases h1 : r.val < u
  · rw [dite_T h1, ite_F (by omega)]
  · rw [dite_F h1]
    by_cases h2 : r.val = u
    · rw [dite_T h2, ite_F (by omega)]
    · rw [dite_F h2]
      by_cases h3 : r.val < 2 * u + 1
      · rw [dite_T h3, ite_F (by omega)]
      · rw [dite_F h3]; dsimp only
        by_cases heq : r.val = 2 * u + 1 + j.val
        · rw [ite_T (Fin.ext (by dsimp only; omega)), ite_T heq]
        · rw [ite_F (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega), ite_F heq]

/-- Closed-form entry formula for `hankelMinorD u` derived directly from `hankel_witness_krylov_states`. -/
theorem hankelMinorD_entry {u : Nat} (hu : 2 ≤ u) (r c : Fin (3 * u + 5)) :
    hankelMinorD (R := R) hu r c =
      if c.val < 2 * u + 2 then
        if r.val = c.val then CRing.one else CRing.zero
      else if c.val < 3 * u + 2 then
        if r.val = c.val - (2 * u + 2) ∨ r.val = c.val + 2 then CRing.one else CRing.zero
      else if c.val = 3 * u + 2 then
        if r.val = u ∨ r.val = 2 * u + 2 then CRing.one else CRing.zero
      else if c.val = 3 * u + 3 then
        if r.val = 2 * u then CRing.two
        else if r.val = 3 * u + 2 ∨ r.val = 3 * u + 4 then CRing.one else CRing.zero
      else
        if r.val = 2 * u + 1 then CRing.two
        else if r.val = 2 * u + 3 then CRing.one else CRing.zero := by
  have ⟨hv1S, hv1L, hv2S, hv2L, hv3U, hv3L⟩ := hankel_witness_krylov_states (R := R) hu
  unfold hankelMinorD hankelSelectedState
  by_cases hc0 : c.val < u
  · rw [dite_T hc0, ite_T (by omega : c.val < 2 * u + 2)]
    exact stateToVec_eS ⟨c.val, hc0⟩ r
  · rw [dite_F hc0]
    by_cases hcu : c.val = u
    · rw [dite_T hcu, ite_T (by omega : c.val < 2 * u + 2)]
      change stateToVec (eSLast (u := u) (L := u + 4) (R := R)) r = _
      rw [stateToVec_eSLast, hcu]
    · rw [dite_F hcu]
      by_cases hc1 : c.val < 2 * u + 1
      · rw [dite_T hc1, ite_T (by omega : c.val < 2 * u + 2), hv1S, stateToVec_eU]
        have heq : u + 1 + (c.val - (u + 1)) = c.val := by omega
        rw [heq]
      · rw [dite_F hc1]
        by_cases hc1L : c.val = 2 * u + 1
        · rw [dite_T hc1L, ite_T (by omega : c.val < 2 * u + 2), hv1L, stateToVec_eW]
          have heq : 2 * u + 1 + 0 = c.val := by omega
          rw [heq]
        · rw [dite_F hc1L, ite_F (by omega : ¬ (c.val < 2 * u + 2))]
          by_cases hc2 : c.val < 3 * u + 2
          · rw [dite_T hc2, ite_T hc2, hv2S, stateToVec_add, stateToVec_eS, stateToVec_eW]
            dsimp only
            have hidx : 2 * u + 1 + (c.val - (2 * u + 2) + 3) = c.val + 2 := by omega
            rw [hidx]
            by_cases ha : r.val = c.val - (2 * u + 2)
            · rw [ite_T ha, ite_F (by omega), CRing.add_zero, ite_T (Or.inl ha)]
            · by_cases hb : r.val = c.val + 2
              · rw [ite_F ha, ite_T hb, CRing.zero_add, ite_T (Or.inr hb)]
              · rw [ite_F ha, ite_F hb, CRing.zero_add, ite_F (by rintro (h | h); exact ha h; exact hb h)]
          · rw [dite_F hc2, ite_F hc2]
            by_cases hc2L : c.val = 3 * u + 2
            · rw [dite_T hc2L, ite_T hc2L, hv2L, stateToVec_add, stateToVec_eSLast, stateToVec_eW]
              dsimp only
              have hidx : 2 * u + 1 + 1 = 2 * u + 2 := by omega
              rw [hidx]
              by_cases ha : r.val = u
              · rw [ite_T ha, ite_F (by omega), CRing.add_zero, ite_T (Or.inl ha)]
              · by_cases hb : r.val = 2 * u + 2
                · rw [ite_F ha, ite_T hb, CRing.zero_add, ite_T (Or.inr hb)]
                · rw [ite_F ha, ite_F hb, CRing.zero_add, ite_F (by rintro (h | h); exact ha h; exact hb h)]
            · rw [dite_F hc2L, ite_F hc2L]
              by_cases hc3U : c.val = 3 * u + 3
              · rw [dite_T hc3U, ite_T hc3U, hv3U, stateToVec_add, stateToVec_scale, stateToVec_add,
                    stateToVec_eU, stateToVec_eW, stateToVec_eW]
                dsimp only
                have h0 : u + 1 + (u - 1) = 2 * u := by omega
                have h1 : 2 * u + 1 + (u + 1) = 3 * u + 2 := by omega
                have h2 : 2 * u + 1 + (u + 3) = 3 * u + 4 := by omega
                rw [h0, h1, h2]
                by_cases ha : r.val = 2 * u
                · rw [ite_T ha, ite_T ha, ite_F (by omega), ite_F (by omega), CRing.mul_one, CRing.zero_add, CRing.add_zero]
                · rw [ite_F ha, ite_F ha, CRing.mul_zero, CRing.zero_add]
                  by_cases hb : r.val = 3 * u + 2
                  · rw [ite_T hb, ite_F (by omega), CRing.add_zero, ite_T (Or.inl hb)]
                  · by_cases hd : r.val = 3 * u + 4
                    · rw [ite_F hb, ite_T hd, CRing.zero_add, ite_T (Or.inr hd)]
                    · rw [ite_F hb, ite_F hd, CRing.zero_add, ite_F (by rintro (h | h); exact hb h; exact hd h)]
              · rw [dite_F hc3U, ite_F hc3U, hv3L, stateToVec_add, stateToVec_scale, stateToVec_eW, stateToVec_eW]
                dsimp only
                have h0 : 2 * u + 1 + 0 = 2 * u + 1 := by omega
                have h1 : 2 * u + 1 + 2 = 2 * u + 3 := by omega
                rw [h0, h1]
                by_cases ha : r.val = 2 * u + 1
                · rw [ite_T ha, ite_T ha, ite_F (by omega), CRing.mul_one, CRing.add_zero]
                · rw [ite_F ha, ite_F ha, CRing.mul_zero, CRing.zero_add]

private theorem sumFin_ite_one_or_two {n : Nat} (a b : Fin n) (hab : a ≠ b) (g : Fin n → R) :
    sumFin n (fun k => if k = a then g a else if k = b then g b else CRing.zero) =
    CRing.add (g a) (g b) := by
  have hsplit : ∀ k : Fin n,
      (if k = a then g a else if k = b then g b else CRing.zero) =
      CRing.add (if k = a then g a else CRing.zero) (if k = b then g b else CRing.zero) := by
    intro k
    by_cases hka : k = a
    · subst hka; simp [hab, CRing.add_zero]
    · by_cases hkb : k = b
      · subst hkb; simp [hka, CRing.zero_add]
      · simp [hka, hkb, CRing.zero_add]
  rw [sumFin_congr n hsplit, sumFin_add, sumFin_ite_eq', sumFin_ite_eq']

private theorem sumFin_ite_three {n : Nat} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : Fin n → R) :
    sumFin n (fun k => if k = a then g a else if k = b then g b else if k = c then g c else CRing.zero) =
    CRing.add (CRing.add (g a) (g b)) (g c) := by
  have hsplit : ∀ k : Fin n,
      (if k = a then g a else if k = b then g b else if k = c then g c else CRing.zero) =
      CRing.add (if k = a then g a else if k = b then g b else CRing.zero)
                (if k = c then g c else CRing.zero) := by
    intro k
    by_cases hka : k = a
    · subst hka; simp [hac, CRing.add_zero]
    · by_cases hkb : k = b
      · subst hkb; simp [hka, hbc, CRing.add_zero]
      · by_cases hkc : k = c
        · subst hkc; simp [hka, hkb, CRing.zero_add]
        · simp [hka, hkb, hkc, CRing.zero_add]
  rw [sumFin_congr n hsplit, sumFin_add, sumFin_ite_one_or_two a b hab g, sumFin_ite_eq']

-- Clean 8-block evaluation lemmas for `hankelMinorDInv` (eliminates repeated nested `if` branching!)
private theorem dInv_b0 {u : Nat} (hu : 2 ≤ u) {c r : Fin (3 * u + 5)} (h : c.val < u) :
    hankelMinorDInv (R := R) hu c r =
      if r.val = c.val then CRing.one
      else if r.val = 2 * u + 4 + c.val then CRing.neg CRing.one
      else if c.val = u - 2 ∧ r.val = 3 * u + 4 then CRing.one else CRing.zero := by
  unfold hankelMinorDInv; rw [ite_T h]

private theorem dInv_b1 {u : Nat} (hu : 2 ≤ u) {c r : Fin (3 * u + 5)} (h : c.val = u) :
    hankelMinorDInv (R := R) hu c r =
      if r.val = u then CRing.one else if r.val = 2 * u + 2 then CRing.neg CRing.one else CRing.zero := by
  unfold hankelMinorDInv; rw [ite_F (by omega), ite_T h]

private theorem dInv_b2 {u : Nat} (hu : 2 ≤ u) {c r : Fin (3 * u + 5)} (h1 : u < c.val) (h2 : c.val < 2 * u + 1) :
    hankelMinorDInv (R := R) hu c r =
      if r.val = c.val then CRing.one
      else if c.val = 2 * u ∧ r.val = 3 * u + 4 then CRing.neg CRing.two else CRing.zero := by
  unfold hankelMinorDInv; rw [ite_F (by omega), ite_F (by omega), ite_T h2]

private theorem dInv_b3 {u : Nat} (hu : 2 ≤ u) {c r : Fin (3 * u + 5)} (h : c.val = 2 * u + 1) :
    hankelMinorDInv (R := R) hu c r =
      if r.val = 2 * u + 1 then CRing.one else if r.val = 2 * u + 3 then CRing.neg CRing.two else CRing.zero := by
  unfold hankelMinorDInv; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_T h]

private theorem dInv_b4 {u : Nat} (hu : 2 ≤ u) {c r : Fin (3 * u + 5)} (h1 : 2 * u + 1 < c.val) (h2 : c.val < 3 * u + 2) :
    hankelMinorDInv (R := R) hu c r =
      if r.val = c.val + 2 then CRing.one
      else if c.val = 3 * u ∧ r.val = 3 * u + 4 then CRing.neg CRing.one else CRing.zero := by
  unfold hankelMinorDInv; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_T h2]

private theorem dInv_b5 {u : Nat} (hu : 2 ≤ u) {c r : Fin (3 * u + 5)} (h : c.val = 3 * u + 2) :
    hankelMinorDInv (R := R) hu c r = if r.val = 2 * u + 2 then CRing.one else CRing.zero := by
  unfold hankelMinorDInv; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_T h]

private theorem dInv_b6 {u : Nat} (hu : 2 ≤ u) {c r : Fin (3 * u + 5)} (h : c.val = 3 * u + 3) :
    hankelMinorDInv (R := R) hu c r = if r.val = 3 * u + 4 then CRing.one else CRing.zero := by
  unfold hankelMinorDInv; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_T h]

private theorem dInv_b7 {u : Nat} (hu : 2 ≤ u) {c r : Fin (3 * u + 5)} (h : c.val = 3 * u + 4) :
    hankelMinorDInv (R := R) hu c r = if r.val = 2 * u + 3 then CRing.one else CRing.zero := by
  unfold hankelMinorDInv; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega)]

/-- Principal Theorem 24 (v4.1.0, Remark 7.1): Explicit unimodular invertibility
    `D_u^{-1} D_u = I_{3u+5}` AND `D_u D_u^{-1} = I_{3u+5}` for ALL `u >= 2` over ANY `CRing R`. -/
theorem hankel_minor_left_right_inv {u : Nat} (hu : 2 ≤ u) :
    matMul (hankelMinorDInv (R := R) hu) (hankelMinorD hu) = matId (3 * u + 5) ∧
    matMul (hankelMinorD (R := R) hu) (hankelMinorDInv hu) = matId (3 * u + 5) := by
  have hleft : matMul (hankelMinorDInv (R := R) hu) (hankelMinorD hu) = matId (3 * u + 5) := by
    funext c j
    unfold matMul
    -- Reduce the sum over `r` according to the 5 column patterns of `D_u` (index `j`):
    by_cases hj0 : j.val < 2 * u + 2
    · have hc : ∀ r : Fin (3 * u + 5),
          CRing.mul (hankelMinorDInv (R := R) hu c r) (hankelMinorD hu r j) =
          if r = j then hankelMinorDInv hu c j else CRing.zero := by
        intro r; rw [hankelMinorD_entry hu r j, ite_T hj0]
        by_cases hrj : r = j
        · subst hrj; rw [ite_T rfl, ite_T rfl, CRing.mul_one]
        · rw [ite_F (fun h => hrj (Fin.ext h)), ite_F hrj, CRing.mul_zero]
      rw [sumFin_congr (3 * u + 5) hc, sumFin_ite_eq']
      unfold matId
      by_cases h1 : c.val < u
      · rw [dInv_b0 hu h1]
        by_cases hcj : c = j
        · subst hcj; rw [ite_T rfl, ite_T rfl]
        · rw [ite_F (fun h => hcj (Fin.ext h.symm)), ite_F (by omega), ite_F (by omega), ite_F hcj]
      · by_cases h2 : c.val = u
        · rw [dInv_b1 hu h2]
          by_cases hcj : c = j
          · subst hcj; rw [ite_T h2, ite_T rfl]
          · rw [ite_F (fun h => hcj (Fin.ext (by omega))), ite_F (by omega), ite_F hcj]
        · by_cases h3 : c.val < 2 * u + 1
          · rw [dInv_b2 hu (by omega) h3]
            by_cases hcj : c = j
            · subst hcj; rw [ite_T rfl, ite_T rfl]
            · rw [ite_F (fun h => hcj (Fin.ext h.symm)), ite_F (by omega), ite_F hcj]
          · by_cases h4 : c.val = 2 * u + 1
            · rw [dInv_b3 hu h4]
              by_cases hcj : c = j
              · subst hcj; rw [ite_T h4, ite_T rfl]
              · rw [ite_F (fun h => hcj (Fin.ext (by omega))), ite_F (by omega), ite_F hcj]
            · have hcj : c ≠ j := fun h => by have := congrArg Fin.val h; omega
              rw [ite_F hcj]
              by_cases h5 : c.val < 3 * u + 2
              · rw [dInv_b4 hu (by omega) h5, ite_F (by omega), ite_F (by omega)]
              · by_cases h6 : c.val = 3 * u + 2
                · rw [dInv_b5 hu h6, ite_F (by omega)]
                · by_cases h7 : c.val = 3 * u + 3
                  · rw [dInv_b6 hu h7, ite_F (by omega)]
                  · rw [dInv_b7 hu (by have := c.isLt; omega), ite_F (by omega)]
    · by_cases hj2 : j.val < 3 * u + 2
      · let r1 : Fin (3 * u + 5) := ⟨j.val - (2 * u + 2), by omega⟩
        let r2 : Fin (3 * u + 5) := ⟨j.val + 2, by omega⟩
        have hr12 : r1 ≠ r2 := fun h => by have hv := congrArg Fin.val h; dsimp only [r1, r2] at hv; omega
        have hc : ∀ r : Fin (3 * u + 5),
            CRing.mul (hankelMinorDInv (R := R) hu c r) (hankelMinorD hu r j) =
            if r = r1 then hankelMinorDInv hu c r1 else if r = r2 then hankelMinorDInv hu c r2 else CRing.zero := by
          intro r; rw [hankelMinorD_entry hu r j, ite_F hj0, ite_T hj2]
          by_cases h1 : r = r1
          · subst h1; rw [ite_T (Or.inl rfl), ite_T rfl, CRing.mul_one]
          · by_cases h2 : r = r2
            · subst h2; rw [ite_T (Or.inr rfl), ite_F h1, ite_T rfl, CRing.mul_one]
            · rw [ite_F (by rintro (ha | hb); exact h1 (Fin.ext ha); exact h2 (Fin.ext hb)), ite_F h1, ite_F h2, CRing.mul_zero]
        rw [sumFin_congr (3 * u + 5) hc, sumFin_ite_one_or_two r1 r2 hr12 (hankelMinorDInv hu c)]
        unfold matId; dsimp only [r1, r2]
        by_cases h1 : c.val < u
        · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b0 hu h1, dInv_b0 hu h1]
          dsimp only
          by_cases hcm : c.val = j.val - (2 * u + 2)
          · rw [ite_T hcm.symm, ite_F (by omega), ite_T (by omega), CRing.add_neg_cancel]
          · rw [ite_F (by omega), ite_F (by omega), ite_F (by omega),
                ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_add]
        · by_cases h2 : c.val = u
          · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b1 hu h2, dInv_b1 hu h2]
            dsimp only; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_add]
          · by_cases h3 : c.val < 2 * u + 1
            · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b2 hu (by omega) h3, dInv_b2 hu (by omega) h3]
              dsimp only; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_add]
            · by_cases h4 : c.val = 2 * u + 1
              · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b3 hu h4, dInv_b3 hu h4]
                dsimp only; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_add]
              · by_cases h5 : c.val < 3 * u + 2
                · rw [dInv_b4 hu (by omega) h5, dInv_b4 hu (by omega) h5]
                  dsimp only
                  by_cases hcj : c = j
                  · subst hcj; rw [ite_F (by omega), ite_F (by omega), ite_T rfl, CRing.zero_add, ite_T rfl]
                  · have hne : j.val + 2 ≠ c.val + 2 := fun h => hcj (Fin.ext (by omega))
                    rw [ite_F (by omega), ite_F (by omega), ite_F hne, ite_F (by omega), CRing.zero_add, ite_F hcj]
                · rw [ite_F (fun h => by have := congrArg Fin.val h; omega)]
                  by_cases h6 : c.val = 3 * u + 2
                  · rw [dInv_b5 hu h6, dInv_b5 hu h6]; dsimp only; rw [ite_F (by omega), ite_F (by omega), CRing.zero_add]
                  · by_cases h7 : c.val = 3 * u + 3
                    · rw [dInv_b6 hu h7, dInv_b6 hu h7]; dsimp only; rw [ite_F (by omega), ite_F (by omega), CRing.zero_add]
                    · rw [dInv_b7 hu (by have := c.isLt; omega), dInv_b7 hu (by have := c.isLt; omega)]
                      dsimp only; rw [ite_F (by omega), ite_F (by omega), CRing.zero_add]
      · by_cases hj2L : j.val = 3 * u + 2
        · let r1 : Fin (3 * u + 5) := ⟨u, by omega⟩
          let r2 : Fin (3 * u + 5) := ⟨2 * u + 2, by omega⟩
          have hr12 : r1 ≠ r2 := fun h => by have hv := congrArg Fin.val h; dsimp only [r1, r2] at hv; omega
          have hc : ∀ r : Fin (3 * u + 5),
              CRing.mul (hankelMinorDInv (R := R) hu c r) (hankelMinorD hu r j) =
              if r = r1 then hankelMinorDInv hu c r1 else if r = r2 then hankelMinorDInv hu c r2 else CRing.zero := by
            intro r; rw [hankelMinorD_entry hu r j, ite_F hj0, ite_F hj2, ite_T hj2L]
            by_cases h1 : r = r1
            · subst h1; rw [ite_T (Or.inl rfl), ite_T rfl, CRing.mul_one]
            · by_cases h2 : r = r2
              · subst h2; rw [ite_T (Or.inr rfl), ite_F h1, ite_T rfl, CRing.mul_one]
              · rw [ite_F (by rintro (ha | hb); exact h1 (Fin.ext ha); exact h2 (Fin.ext hb)), ite_F h1, ite_F h2, CRing.mul_zero]
          rw [sumFin_congr (3 * u + 5) hc, sumFin_ite_one_or_two r1 r2 hr12 (hankelMinorDInv hu c)]
          unfold matId; dsimp only [r1, r2]
          by_cases h1 : c.val < u
          · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b0 hu h1, dInv_b0 hu h1]
            dsimp only; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega),
                            ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_add]
          · by_cases h2 : c.val = u
            · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b1 hu h2, dInv_b1 hu h2]
              dsimp only; rw [ite_T rfl, ite_F (by omega), ite_T rfl, CRing.add_neg_cancel]
            · by_cases h3 : c.val < 2 * u + 1
              · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b2 hu (by omega) h3, dInv_b2 hu (by omega) h3]
                dsimp only; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_add]
              · by_cases h4 : c.val = 2 * u + 1
                · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b3 hu h4, dInv_b3 hu h4]
                  dsimp only; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_add]
                · by_cases h5 : c.val < 3 * u + 2
                  · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b4 hu (by omega) h5, dInv_b4 hu (by omega) h5]
                    dsimp only; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_add]
                  · by_cases h6 : c.val = 3 * u + 2
                    · rw [ite_T (Fin.ext (by omega : c.val = j.val)), dInv_b5 hu h6, dInv_b5 hu h6]
                      dsimp only; rw [ite_F (by omega), ite_T rfl, CRing.zero_add]
                    · rw [ite_F (fun h => h6 (by subst h; exact hj2L))]
                      by_cases h7 : c.val = 3 * u + 3
                      · rw [dInv_b6 hu h7, dInv_b6 hu h7]; dsimp only; rw [ite_F (by omega), ite_F (by omega), CRing.zero_add]
                      · rw [dInv_b7 hu (by have := c.isLt; omega), dInv_b7 hu (by have := c.isLt; omega)]
                        dsimp only; rw [ite_F (by omega), ite_F (by omega), CRing.zero_add]
        · by_cases hj3U : j.val = 3 * u + 3
          · let r1 : Fin (3 * u + 5) := ⟨2 * u, by omega⟩
            let r2 : Fin (3 * u + 5) := ⟨3 * u + 2, by omega⟩
            let r3 : Fin (3 * u + 5) := ⟨3 * u + 4, by omega⟩
            have h12 : r1 ≠ r2 := fun h => by have hv := congrArg Fin.val h; dsimp only [r1, r2] at hv; omega
            have h13 : r1 ≠ r3 := fun h => by have hv := congrArg Fin.val h; dsimp only [r1, r3] at hv; omega
            have h23 : r2 ≠ r3 := fun h => by have hv := congrArg Fin.val h; dsimp only [r2, r3] at hv; omega
            let g : Fin (3 * u + 5) → R := fun r =>
              if r = r1 then CRing.mul (hankelMinorDInv hu c r1) CRing.two else hankelMinorDInv hu c r
            have hc : ∀ r : Fin (3 * u + 5),
                CRing.mul (hankelMinorDInv (R := R) hu c r) (hankelMinorD hu r j) =
                if r = r1 then g r1 else if r = r2 then g r2 else if r = r3 then g r3 else CRing.zero := by
              intro r; rw [hankelMinorD_entry hu r j, ite_F hj0, ite_F hj2, ite_F hj2L, ite_T hj3U]
              by_cases h1 : r = r1
              · subst h1; dsimp only [g]; rw [ite_T rfl, ite_T rfl, ite_T rfl]
              · by_cases h2 : r = r2
                · subst h2; dsimp only [g, r2]; rw [ite_F (by omega), ite_T (Or.inl rfl), ite_F h1, ite_T rfl, ite_F h12.symm, CRing.mul_one]
                · by_cases h3 : r = r3
                  · subst h3; dsimp only [g, r3]; rw [ite_F (by omega), ite_T (Or.inr rfl), ite_F h1, ite_F h2, ite_T rfl, ite_F h13.symm, CRing.mul_one]
                  · rw [ite_F (fun h => h1 (Fin.ext h)), ite_F (by rintro (ha | hb); exact h2 (Fin.ext ha); exact h3 (Fin.ext hb)),
                        ite_F h1, ite_F h2, ite_F h3, CRing.mul_zero]
            rw [sumFin_congr (3 * u + 5) hc, sumFin_ite_three r1 r2 r3 h12 h13 h23 g]
            dsimp only [g]; rw [ite_T rfl, ite_F h12.symm, ite_F h13.symm]
            unfold matId; dsimp only [r1, r2, r3]
            by_cases h1 : c.val < u
            · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b0 hu h1, dInv_b0 hu h1, dInv_b0 hu h1]
              dsimp only
              by_cases hcm : c.val = u - 2
              · rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_mul,
                    ite_F (by omega), ite_T (by omega), CRing.zero_add,
                    ite_F (by omega), ite_F (by omega), ite_T ⟨hcm, rfl⟩, CRing.neg_add_cancel]
              · rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_mul,
                    ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_add,
                    ite_F (by omega), ite_F (by omega), ite_F (fun hx => hcm hx.1), CRing.zero_add]
            · by_cases h2 : c.val = u
              · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b1 hu h2, dInv_b1 hu h2, dInv_b1 hu h2]
                dsimp only; rw [ite_F (by omega), ite_F (by omega), CRing.zero_mul,
                                ite_F (by omega), ite_F (by omega), CRing.zero_add,
                                ite_F (by omega), ite_F (by omega), CRing.zero_add]
              · by_cases h3 : c.val < 2 * u + 1
                · rw [ite_F (fun h => by have := congrArg Fin.val h; omega),
                      dInv_b2 hu (by omega) h3, dInv_b2 hu (by omega) h3, dInv_b2 hu (by omega) h3]
                  dsimp only
                  by_cases hcu2 : c.val = 2 * u
                  · rw [ite_T hcu2.symm, CRing.one_mul, ite_F (by omega), ite_F (by omega), CRing.add_zero,
                        ite_F (by omega), ite_T ⟨hcu2, rfl⟩, CRing.add_neg_cancel]
                  · rw [ite_F (by omega), ite_F (fun hx => hcu2 hx.1), CRing.zero_mul,
                        ite_F (by omega), ite_F (fun hx => hcu2 hx.1), CRing.zero_add,
                        ite_F (by omega), ite_F (fun hx => hcu2 hx.1), CRing.zero_add]
                · by_cases h4 : c.val = 2 * u + 1
                  · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b3 hu h4, dInv_b3 hu h4, dInv_b3 hu h4]
                    dsimp only; rw [ite_F (by omega), ite_F (by omega), CRing.zero_mul,
                                    ite_F (by omega), ite_F (by omega), CRing.zero_add,
                                    ite_F (by omega), ite_F (by omega), CRing.zero_add]
                  · by_cases h5 : c.val < 3 * u + 2
                    · rw [ite_F (fun h => by have := congrArg Fin.val h; omega),
                          dInv_b4 hu (by omega) h5, dInv_b4 hu (by omega) h5, dInv_b4 hu (by omega) h5]
                      dsimp only
                      by_cases hcu3 : c.val = 3 * u
                      · rw [ite_F (by omega), ite_F (by omega), CRing.zero_mul,
                            ite_T (by omega), CRing.zero_add,
                            ite_F (by omega), ite_T ⟨hcu3, rfl⟩, CRing.add_neg_cancel]
                      · rw [ite_F (by omega), ite_F (by omega), CRing.zero_mul,
                            ite_F (by omega), ite_F (by omega), CRing.zero_add,
                            ite_F (by omega), ite_F (fun hx => hcu3 hx.1), CRing.zero_add]
                    · by_cases h6 : c.val = 3 * u + 2
                      · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b5 hu h6, dInv_b5 hu h6, dInv_b5 hu h6]
                        dsimp only; rw [ite_F (by omega), CRing.zero_mul, ite_F (by omega), CRing.zero_add,
                                        ite_F (by omega), CRing.zero_add]
                      · by_cases h7 : c.val = 3 * u + 3
                        · rw [ite_T (Fin.ext (by omega : c.val = j.val)), dInv_b6 hu h7, dInv_b6 hu h7, dInv_b6 hu h7]
                          dsimp only; rw [ite_F (by omega), CRing.zero_mul, ite_F (by omega), CRing.zero_add,
                                          ite_T rfl, CRing.zero_add]
                        · rw [ite_F (fun h => h7 (by subst h; exact hj3U)),
                              dInv_b7 hu (by have := c.isLt; omega), dInv_b7 hu (by have := c.isLt; omega),
                              dInv_b7 hu (by have := c.isLt; omega)]
                          dsimp only; rw [ite_F (by omega), CRing.zero_mul, ite_F (by omega), CRing.zero_add,
                                          ite_F (by omega), CRing.zero_add]
          · let r1 : Fin (3 * u + 5) := ⟨2 * u + 1, by omega⟩
            let r2 : Fin (3 * u + 5) := ⟨2 * u + 3, by omega⟩
            have h12 : r1 ≠ r2 := fun h => by have hv := congrArg Fin.val h; dsimp only [r1, r2] at hv; omega
            let g : Fin (3 * u + 5) → R := fun r =>
              if r = r1 then CRing.mul (hankelMinorDInv hu c r1) CRing.two else hankelMinorDInv hu c r
            have hc : ∀ r : Fin (3 * u + 5),
                CRing.mul (hankelMinorDInv (R := R) hu c r) (hankelMinorD hu r j) =
                if r = r1 then g r1 else if r = r2 then g r2 else CRing.zero := by
              intro r; rw [hankelMinorD_entry hu r j, ite_F hj0, ite_F hj2, ite_F hj2L, ite_F hj3U]
              by_cases h1 : r = r1
              · subst h1; dsimp only [g]; rw [ite_T rfl, ite_T rfl, ite_T rfl]
              · by_cases h2 : r = r2
                · subst h2; dsimp only [g, r2]; rw [ite_F (by omega), ite_T rfl, ite_F h1, ite_T rfl, ite_F h12.symm, CRing.mul_one]
                · rw [ite_F (fun h => h1 (Fin.ext h)), ite_F (fun h => h2 (Fin.ext h)), ite_F h1, ite_F h2, CRing.mul_zero]
            rw [sumFin_congr (3 * u + 5) hc, sumFin_ite_one_or_two r1 r2 h12 g]
            dsimp only [g]; rw [ite_T rfl, ite_F h12.symm]
            have hjL : j.val = 3 * u + 4 := by have := j.isLt; omega
            unfold matId; dsimp only [r1, r2]
            by_cases h1 : c.val < u
            · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b0 hu h1, dInv_b0 hu h1]
              dsimp only; rw [ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_mul,
                              ite_F (by omega), ite_F (by omega), ite_F (by omega), CRing.zero_add]
            · by_cases h2 : c.val = u
              · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b1 hu h2, dInv_b1 hu h2]
                dsimp only; rw [ite_F (by omega), ite_F (by omega), CRing.zero_mul,
                                ite_F (by omega), ite_F (by omega), CRing.zero_add]
              · by_cases h3 : c.val < 2 * u + 1
                · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b2 hu (by omega) h3, dInv_b2 hu (by omega) h3]
                  dsimp only; rw [ite_F (by omega), ite_F (by omega), CRing.zero_mul,
                                  ite_F (by omega), ite_F (by omega), CRing.zero_add]
                · by_cases h4 : c.val = 2 * u + 1
                  · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b3 hu h4, dInv_b3 hu h4]
                    dsimp only; rw [ite_T rfl, CRing.one_mul, ite_F (by omega), ite_T rfl, CRing.add_neg_cancel]
                  · by_cases h5 : c.val < 3 * u + 2
                    · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b4 hu (by omega) h5, dInv_b4 hu (by omega) h5]
                      dsimp only; rw [ite_F (by omega), ite_F (by omega), CRing.zero_mul,
                                      ite_F (by omega), ite_F (by omega), CRing.zero_add]
                    · by_cases h6 : c.val = 3 * u + 2
                      · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b5 hu h6, dInv_b5 hu h6]
                        dsimp only; rw [ite_F (by omega), CRing.zero_mul, ite_F (by omega), CRing.zero_add]
                      · by_cases h7 : c.val = 3 * u + 3
                        · rw [ite_F (fun h => by have := congrArg Fin.val h; omega), dInv_b6 hu h7, dInv_b6 hu h7]
                          dsimp only; rw [ite_F (by omega), CRing.zero_mul, ite_F (by omega), CRing.zero_add]
                        · have h8 : c.val = 3 * u + 4 := by have := c.isLt; omega
                          rw [ite_T (Fin.ext (by omega : c.val = j.val)), dInv_b7 hu h8, dInv_b7 hu h8]
                          dsimp only; rw [ite_F (by omega), CRing.zero_mul, ite_T rfl, CRing.zero_add]
  -- Right inverse `D_u D_u^{-1} = I_{3u+5}` follows cleanly using the same 8 block lemmas!
  have hright : matMul (hankelMinorD (R := R) hu) (hankelMinorDInv hu) = matId (3 * u + 5) := by
    funext i r
    unfold matMul
    by_cases hr0 : r.val < 2 * u + 2
    · have hc : ∀ c : Fin (3 * u + 5),
          CRing.mul (hankelMinorD (R := R) hu i c) (hankelMinorDInv hu c r) =
          if c = r then hankelMinorD hu i r else CRing.zero := by
        intro c
        by_cases hcr : c = r
        · subst hcr
          have h1 : hankelMinorDInv (R := R) hu c c = CRing.one := by
            by_cases a1 : c.val < u
            · rw [dInv_b0 hu a1, ite_T rfl]
            · by_cases a2 : c.val = u
              · rw [dInv_b1 hu a2, ite_T a2]
              · by_cases a3 : c.val < 2 * u + 1
                · rw [dInv_b2 hu (by omega) a3, ite_T rfl]
                · rw [dInv_b3 hu (by omega : c.val = 2 * u + 1), ite_T (by omega : c.val = 2 * u + 1)]
          rw [h1, CRing.mul_one, ite_T rfl]
        · have h0 : hankelMinorDInv (R := R) hu c r = CRing.zero := by
            have hne : r.val ≠ c.val := fun h => hcr (Fin.ext h.symm)
            by_cases a1 : c.val < u
            · rw [dInv_b0 hu a1, ite_F hne, ite_F (by omega), ite_F (by omega)]
            · by_cases a2 : c.val = u
              · rw [dInv_b1 hu a2, ite_F (by omega), ite_F (by omega)]
              · by_cases a3 : c.val < 2 * u + 1
                · rw [dInv_b2 hu (by omega) a3, ite_F hne, ite_F (by omega)]
                · by_cases a4 : c.val = 2 * u + 1
                  · rw [dInv_b3 hu a4, ite_F (by omega), ite_F (by omega)]
                  · by_cases a5 : c.val < 3 * u + 2
                    · rw [dInv_b4 hu (by omega) a5, ite_F (by omega), ite_F (by omega)]
                    · by_cases a6 : c.val = 3 * u + 2
                      · rw [dInv_b5 hu a6, ite_F (by omega)]
                      · by_cases a7 : c.val = 3 * u + 3
                        · rw [dInv_b6 hu a7, ite_F (by omega)]
                        · rw [dInv_b7 hu (by have := c.isLt; omega), ite_F (by omega)]
          rw [h0, CRing.mul_zero, ite_F hcr]
      rw [sumFin_congr (3 * u + 5) hc, sumFin_ite_eq', hankelMinorD_entry hu i r, ite_T hr0]
      unfold matId
      by_cases hir : i = r
      · subst hir; rw [ite_T rfl, ite_T rfl]
      · rw [ite_F (fun h => hir (Fin.ext h)), ite_F hir]
    · by_cases hr2 : r.val = 2 * u + 2
      · let c1 : Fin (3 * u + 5) := ⟨u, by omega⟩
        let c2 : Fin (3 * u + 5) := ⟨3 * u + 2, by omega⟩
        have h12 : c1 ≠ c2 := fun h => by have hv := congrArg Fin.val h; dsimp only [c1, c2] at hv; omega
        let g : Fin (3 * u + 5) → R := fun c =>
          if c = c1 then CRing.neg (hankelMinorD hu i c1) else hankelMinorD hu i c
        have hc : ∀ c : Fin (3 * u + 5),
            CRing.mul (hankelMinorD (R := R) hu i c) (hankelMinorDInv hu c r) =
            if c = c1 then g c1 else if c = c2 then g c2 else CRing.zero := by
          intro c
          by_cases h1 : c = c1
          · subst h1; dsimp only [g]; rw [ite_T rfl, ite_T rfl, dInv_b1 hu rfl, ite_F (by omega), ite_T hr2, CRing.mul_neg, CRing.mul_one]
          · by_cases h2 : c = c2
            · subst h2; dsimp only [g]; rw [ite_F h1, ite_T rfl, ite_F h12.symm, dInv_b5 hu rfl, ite_T hr2, CRing.mul_one]
            · have h0 : hankelMinorDInv (R := R) hu c r = CRing.zero := by
                by_cases a1 : c.val < u
                · rw [dInv_b0 hu a1, ite_F (by omega), ite_F (by omega), ite_F (by omega)]
                · have ha2 : c.val ≠ u := fun h => h1 (Fin.ext h)
                  by_cases a3 : c.val < 2 * u + 1
                  · rw [dInv_b2 hu (by omega) a3, ite_F (by omega), ite_F (by omega)]
                  · by_cases a4 : c.val = 2 * u + 1
                    · rw [dInv_b3 hu a4, ite_F (by omega), ite_F (by omega)]
                    · by_cases a5 : c.val < 3 * u + 2
                      · rw [dInv_b4 hu (by omega) a5, ite_F (by omega), ite_F (by omega)]
                      · have ha6 : c.val ≠ 3 * u + 2 := fun h => h2 (Fin.ext h)
                        by_cases a7 : c.val = 3 * u + 3
                        · rw [dInv_b6 hu a7, ite_F (by omega)]
                        · rw [dInv_b7 hu (by have := c.isLt; omega), ite_F (by omega)]
              rw [h0, CRing.mul_zero, ite_F h1, ite_F h2]
        rw [sumFin_congr (3 * u + 5) hc, sumFin_ite_one_or_two c1 c2 h12 g]
        dsimp only [g]; rw [ite_T rfl, ite_F h12.symm, hankelMinorD_entry hu i c1, hankelMinorD_entry hu i c2]
        dsimp only [c1, c2]
        rw [ite_T (by omega : u < 2 * u + 2), ite_F (by omega : ¬ (3 * u + 2 < 2 * u + 2)),
            ite_F (by omega : ¬ (3 * u + 2 < 3 * u + 2)), ite_T rfl]
        unfold matId
        by_cases hiu : i.val = u
        · rw [ite_T hiu, ite_T (Or.inl hiu), CRing.neg_add_cancel, ite_F (fun h => by have := congrArg Fin.val h; omega)]
        · rw [ite_F hiu, CRing.neg_zero, CRing.zero_add]
          by_cases hir : i = r
          · subst hir; rw [ite_T (Or.inr hr2), ite_T rfl]
          · rw [ite_F (by rintro (ha | hb); exact hiu ha; exact hir (Fin.ext (by omega))), ite_F hir]
      · by_cases hr3 : r.val = 2 * u + 3
        · let c1 : Fin (3 * u + 5) := ⟨2 * u + 1, by omega⟩
          let c2 : Fin (3 * u + 5) := ⟨3 * u + 4, by omega⟩
          have h12 : c1 ≠ c2 := fun h => by have hv := congrArg Fin.val h; dsimp only [c1, c2] at hv; omega
          let g : Fin (3 * u + 5) → R := fun c =>
            if c = c1 then CRing.mul (hankelMinorD hu i c1) (CRing.neg CRing.two) else hankelMinorD hu i c
          have hc : ∀ c : Fin (3 * u + 5),
              CRing.mul (hankelMinorD (R := R) hu i c) (hankelMinorDInv hu c r) =
              if c = c1 then g c1 else if c = c2 then g c2 else CRing.zero := by
            intro c
            by_cases h1 : c = c1
            · subst h1; dsimp only [g]; rw [ite_T rfl, ite_T rfl, dInv_b3 hu rfl, ite_F (by omega), ite_T hr3]
            · by_cases h2 : c = c2
              · subst h2; dsimp only [g]; rw [ite_F h1, ite_T rfl, ite_F h12.symm, dInv_b7 hu rfl, ite_T hr3, CRing.mul_one]
              · have h0 : hankelMinorDInv (R := R) hu c r = CRing.zero := by
                  by_cases a1 : c.val < u
                  · rw [dInv_b0 hu a1, ite_F (by omega), ite_F (by omega), ite_F (by omega)]
                  · by_cases a2 : c.val = u
                    · rw [dInv_b1 hu a2, ite_F (by omega), ite_F (by omega)]
                    · by_cases a3 : c.val < 2 * u + 1
                      · rw [dInv_b2 hu (by omega) a3, ite_F (by omega), ite_F (by omega)]
                      · have ha4 : c.val ≠ 2 * u + 1 := fun h => h1 (Fin.ext h)
                        by_cases a5 : c.val < 3 * u + 2
                        · rw [dInv_b4 hu (by omega) a5, ite_F (by omega), ite_F (by omega)]
                        · by_cases a6 : c.val = 3 * u + 2
                          · rw [dInv_b5 hu a6, ite_F (by omega)]
                          · have ha7 : c.val = 3 * u + 3 := by
                              have hne : c.val ≠ 3 * u + 4 := fun h => h2 (Fin.ext h)
                              have := c.isLt; omega
                            rw [dInv_b6 hu ha7, ite_F (by omega)]
                rw [h0, CRing.mul_zero, ite_F h1, ite_F h2]
          rw [sumFin_congr (3 * u + 5) hc, sumFin_ite_one_or_two c1 c2 h12 g]
          dsimp only [g]; rw [ite_T rfl, ite_F h12.symm, hankelMinorD_entry hu i c1, hankelMinorD_entry hu i c2]
          dsimp only [c1, c2]
          rw [ite_T (by omega : 2 * u + 1 < 2 * u + 2), ite_F (by omega : ¬ (3 * u + 4 < 2 * u + 2)),
              ite_F (by omega : ¬ (3 * u + 4 < 3 * u + 2)), ite_F (by omega : 3 * u + 4 ≠ 3 * u + 2),
              ite_F (by omega : 3 * u + 4 ≠ 3 * u + 3)]
          unfold matId
          by_cases hi1 : i.val = 2 * u + 1
          · rw [ite_T hi1, ite_T hi1, CRing.one_mul, CRing.neg_add_cancel,
                ite_F (fun h => by have := congrArg Fin.val h; omega)]
          · rw [ite_F hi1, ite_F hi1, CRing.zero_mul, CRing.zero_add]
            by_cases hir : i = r
            · subst hir; rw [ite_T hr3, ite_T rfl]
            · rw [ite_F (fun h => hir (Fin.ext (by omega))), ite_F hir]
        · by_cases hr4 : r.val < 3 * u + 4
          · let c1 : Fin (3 * u + 5) := ⟨r.val - (2 * u + 4), by omega⟩
            let c2 : Fin (3 * u + 5) := ⟨r.val - 2, by omega⟩
            have h12 : c1 ≠ c2 := fun h => by have hv := congrArg Fin.val h; dsimp only [c1, c2] at hv; omega
            let g : Fin (3 * u + 5) → R := fun c =>
              if c = c1 then CRing.neg (hankelMinorD hu i c1) else hankelMinorD hu i c
            have hc : ∀ c : Fin (3 * u + 5),
                CRing.mul (hankelMinorD (R := R) hu i c) (hankelMinorDInv hu c r) =
                if c = c1 then g c1 else if c = c2 then g c2 else CRing.zero := by
              intro c
              by_cases h1 : c = c1
              · subst h1; dsimp only [g]; rw [ite_T rfl, ite_T rfl, dInv_b0 hu (by dsimp only [c1]; omega)]
                dsimp only [c1]; rw [ite_F (by omega), ite_T (by omega), CRing.mul_neg, CRing.mul_one]
              · by_cases h2 : c = c2
                · subst h2; dsimp only [g]; rw [ite_F h1, ite_T rfl, ite_F h12.symm,
                      dInv_b4 hu (by dsimp only [c2]; omega) (by dsimp only [c2]; omega)]
                  dsimp only [c2]; rw [ite_T (by omega), CRing.mul_one]
                · have h0 : hankelMinorDInv (R := R) hu c r = CRing.zero := by
                    by_cases a1 : c.val < u
                    · have hne : r.val ≠ 2 * u + 4 + c.val := fun h => h1 (Fin.ext (by dsimp only [c1]; omega))
                      rw [dInv_b0 hu a1, ite_F (by omega), ite_F hne, ite_F (by omega)]
                    · by_cases a2 : c.val = u
                      · rw [dInv_b1 hu a2, ite_F (by omega), ite_F (by omega)]
                      · by_cases a3 : c.val < 2 * u + 1
                        · rw [dInv_b2 hu (by omega) a3, ite_F (by omega), ite_F (by omega)]
                        · by_cases a4 : c.val = 2 * u + 1
                          · rw [dInv_b3 hu a4, ite_F (by omega), ite_F (by omega)]
                          · by_cases a5 : c.val < 3 * u + 2
                            · have hne : r.val ≠ c.val + 2 := fun h => h2 (Fin.ext (by dsimp only [c2]; omega))
                              rw [dInv_b4 hu (by omega) a5, ite_F hne, ite_F (by omega)]
                            · by_cases a6 : c.val = 3 * u + 2
                              · rw [dInv_b5 hu a6, ite_F (by omega)]
                              · by_cases a7 : c.val = 3 * u + 3
                                · rw [dInv_b6 hu a7, ite_F (by omega)]
                                · rw [dInv_b7 hu (by have := c.isLt; omega), ite_F (by omega)]
                  rw [h0, CRing.mul_zero, ite_F h1, ite_F h2]
            rw [sumFin_congr (3 * u + 5) hc, sumFin_ite_one_or_two c1 c2 h12 g]
            dsimp only [g]; rw [ite_T rfl, ite_F h12.symm, hankelMinorD_entry hu i c1, hankelMinorD_entry hu i c2]
            dsimp only [c1, c2]
            rw [ite_T (by omega : r.val - (2 * u + 4) < 2 * u + 2),
                ite_F (by omega : ¬ (r.val - 2 < 2 * u + 2)),
                ite_T (by omega : r.val - 2 < 3 * u + 2)]
            unfold matId
            by_cases hi1 : i.val = r.val - (2 * u + 4)
            · rw [ite_T hi1, ite_T (Or.inl (by omega)), CRing.neg_add_cancel,
                  ite_F (fun h => by have := congrArg Fin.val h; omega)]
            · rw [ite_F hi1, CRing.neg_zero, CRing.zero_add]
              by_cases hir : i = r
              · subst hir; rw [ite_T (Or.inr (by omega)), ite_T rfl]
              · rw [ite_F (by rintro (ha | hb); exact hi1 (by omega); exact hir (Fin.ext (by omega))), ite_F hir]
          · have hrL : r.val = 3 * u + 4 := by have := r.isLt; omega
            let c1 : Fin (3 * u + 5) := ⟨u - 2, by omega⟩
            let c2 : Fin (3 * u + 5) := ⟨2 * u, by omega⟩
            let c3 : Fin (3 * u + 5) := ⟨3 * u, by omega⟩
            let c4 : Fin (3 * u + 5) := ⟨3 * u + 3, by omega⟩
            have h12 : c1 ≠ c2 := fun h => by have hv := congrArg Fin.val h; dsimp only [c1, c2] at hv; omega
            have h13 : c1 ≠ c3 := fun h => by have hv := congrArg Fin.val h; dsimp only [c1, c3] at hv; omega
            have h14 : c1 ≠ c4 := fun h => by have hv := congrArg Fin.val h; dsimp only [c1, c4] at hv; omega
            have h23 : c2 ≠ c3 := fun h => by have hv := congrArg Fin.val h; dsimp only [c2, c3] at hv; omega
            have h24 : c2 ≠ c4 := fun h => by have hv := congrArg Fin.val h; dsimp only [c2, c4] at hv; omega
            have h34 : c3 ≠ c4 := fun h => by have hv := congrArg Fin.val h; dsimp only [c3, c4] at hv; omega
            let g3 : Fin (3 * u + 5) → R := fun c =>
              if c = c1 then hankelMinorD hu i c1
              else if c = c2 then CRing.mul (hankelMinorD hu i c2) (CRing.neg CRing.two)
              else CRing.neg (hankelMinorD hu i c3)
            have hsplit4 : ∀ c : Fin (3 * u + 5),
                CRing.mul (hankelMinorD (R := R) hu i c) (hankelMinorDInv hu c r) =
                CRing.add (if c = c1 then g3 c1 else if c = c2 then g3 c2 else if c = c3 then g3 c3 else CRing.zero)
                          (if c = c4 then hankelMinorD hu i c4 else CRing.zero) := by
              intro c
              by_cases h1 : c = c1
              · subst h1; dsimp only [g3]; rw [ite_T rfl, ite_T rfl, ite_F h14, CRing.add_zero,
                    dInv_b0 hu (by dsimp only [c1]; omega)]
                dsimp only [c1]; rw [ite_F (by omega), ite_F (by omega), ite_T ⟨rfl, hrL⟩, CRing.mul_one]
              · by_cases h2 : c = c2
                · subst h2; dsimp only [g3]; rw [ite_F h1, ite_T rfl, ite_F h12.symm, ite_T rfl, ite_F h24, CRing.add_zero,
                      dInv_b2 hu (by dsimp only [c2]; omega) (by dsimp only [c2]; omega)]
                  dsimp only [c2]; rw [ite_F (by omega), ite_T ⟨rfl, hrL⟩]
                · by_cases h3 : c = c3
                  · subst h3; dsimp only [g3]; rw [ite_F h1, ite_F h2, ite_T rfl, ite_F h13.symm, ite_F h23.symm, ite_F h34, CRing.add_zero,
                        dInv_b4 hu (by dsimp only [c3]; omega) (by dsimp only [c3]; omega)]
                    dsimp only [c3]; rw [ite_F (by omega), ite_T ⟨rfl, hrL⟩, CRing.mul_neg, CRing.mul_one]
                  · by_cases h4 : c = c4
                    · subst h4; rw [ite_F h1, ite_F h2, ite_F h3, ite_T rfl, CRing.zero_add,
                          dInv_b6 hu rfl, ite_T hrL, CRing.mul_one]
                    · have h0 : hankelMinorDInv (R := R) hu c r = CRing.zero := by
                        by_cases a1 : c.val < u
                        · have hne : c.val ≠ u - 2 := fun h => h1 (Fin.ext h)
                          rw [dInv_b0 hu a1, ite_F (by omega), ite_F (by omega), ite_F (fun hx => hne hx.1)]
                        · by_cases a2 : c.val = u
                          · rw [dInv_b1 hu a2, ite_F (by omega), ite_F (by omega)]
                          · by_cases a3 : c.val < 2 * u + 1
                            · have hne : c.val ≠ 2 * u := fun h => h2 (Fin.ext h)
                              rw [dInv_b2 hu (by omega) a3, ite_F (by omega), ite_F (fun hx => hne hx.1)]
                            · by_cases a4 : c.val = 2 * u + 1
                              · rw [dInv_b3 hu a4, ite_F (by omega), ite_F (by omega)]
                              · by_cases a5 : c.val < 3 * u + 2
                                · have hne : c.val ≠ 3 * u := fun h => h3 (Fin.ext h)
                                  rw [dInv_b4 hu (by omega) a5, ite_F (by omega), ite_F (fun hx => hne hx.1)]
                                · by_cases a6 : c.val = 3 * u + 2
                                  · rw [dInv_b5 hu a6, ite_F (by omega)]
                                  · have ha7 : c.val ≠ 3 * u + 3 := fun h => h4 (Fin.ext h)
                                    rw [dInv_b7 hu (by have := c.isLt; omega), ite_F (by omega)]
                      rw [h0, CRing.mul_zero, ite_F h1, ite_F h2, ite_F h3, ite_F h4, CRing.zero_add]
            rw [sumFin_congr (3 * u + 5) hsplit4, sumFin_add,
                sumFin_ite_three c1 c2 c3 h12 h13 h23 g3, sumFin_ite_eq']
            dsimp only [g3]
            rw [ite_T rfl, ite_F h12.symm, ite_T rfl, ite_F h13.symm, ite_F h23.symm,
                hankelMinorD_entry hu i c1, hankelMinorD_entry hu i c2,
                hankelMinorD_entry hu i c3, hankelMinorD_entry hu i c4]
            dsimp only [c1, c2, c3, c4]
            rw [ite_T (by omega : u - 2 < 2 * u + 2), ite_T (by omega : 2 * u < 2 * u + 2),
                ite_F (by omega : ¬ (3 * u < 2 * u + 2)), ite_T (by omega : 3 * u < 3 * u + 2),
                ite_F (by omega : ¬ (3 * u + 3 < 2 * u + 2)), ite_F (by omega : ¬ (3 * u + 3 < 3 * u + 2)),
                ite_F (by omega : 3 * u + 3 ≠ 3 * u + 2), ite_T rfl]
            unfold matId
            by_cases hi1 : i.val = u - 2
            · rw [ite_T hi1, ite_F (by omega), ite_T (Or.inl (by omega)), ite_F (by omega), ite_F (by omega),
                  CRing.zero_mul, CRing.add_zero, CRing.add_zero, CRing.add_neg_cancel,
                  ite_F (fun h => by have := congrArg Fin.val h; omega)]
            · by_cases hi2 : i.val = 2 * u
              · rw [ite_F hi1, ite_T hi2, ite_F (by omega), ite_T hi2,
                    CRing.one_mul, CRing.zero_add, CRing.neg_zero, CRing.add_zero, CRing.neg_add_cancel,
                    ite_F (fun h => by have := congrArg Fin.val h; omega)]
              · by_cases hi3 : i.val = 3 * u + 2
                · rw [ite_F hi1, ite_F hi2, ite_T (Or.inr (by omega)), ite_F hi2, ite_T (Or.inl hi3),
                      CRing.zero_mul, CRing.zero_add, CRing.zero_add, CRing.neg_add_cancel,
                      ite_F (fun h => by have := congrArg Fin.val h; omega)]
                · by_cases hir : i = r
                  · subst hir
                    rw [ite_F hi1, ite_F hi2, ite_F (by omega), ite_F hi2, ite_T (Or.inr hrL),
                        CRing.zero_mul, CRing.zero_add, CRing.neg_zero, CRing.zero_add, CRing.zero_add, ite_T rfl]
                  · rw [ite_F hi1, ite_F hi2,
                        ite_F (by rintro (ha | hb); exact hi1 (by omega); exact hi3 (by omega)),
                        ite_F hi2,
                        ite_F (by rintro (ha | hb); exact hi3 ha; exact hir (Fin.ext (by omega))),
                        CRing.zero_mul, CRing.zero_add, CRing.neg_zero, CRing.zero_add, CRing.zero_add, ite_F hir]
  exact ⟨hleft, hright⟩

/-- Principal Theorem 25 (v4.1.0, Remark 7.1): The `(3u+5) × (3u+5)` principal submatrix
    `(H_0)_{J_u, J_u} = D_u^T D_u` of the boundary block-Hankel matrix `H_0 = [R_{i+j}]_{0<=i,j<=3}`
    is explicitly invertible over EVERY commutative ring `CRing R` (hence every field of every
    characteristic, including `char = 2`), proving generic full McMillan rank `d = 3u + 5` for ALL `u >= 2`. -/
theorem hankel_principal_minor_invertible {u : Nat} (hu : 2 ≤ u) :
    let H0sub := matMul (matTrans (hankelMinorD (R := R) hu)) (hankelMinorD hu)
    let H0subInv := matMul (hankelMinorDInv (R := R) hu) (matTrans (hankelMinorDInv hu))
    matMul H0sub H0subInv = matId (3 * u + 5) ∧
    matMul H0subInv H0sub = matId (3 * u + 5) := by
  intro H0sub H0subInv
  have ⟨hL, hR⟩ := hankel_minor_left_right_inv (R := R) hu
  have hLt : matMul (matTrans (hankelMinorD (R := R) hu)) (matTrans (hankelMinorDInv hu)) = matId (3 * u + 5) := by
    rw [← matTrans_mul, hL, matTrans_id]
  have hRt : matMul (matTrans (hankelMinorDInv (R := R) hu)) (matTrans (hankelMinorD hu)) = matId (3 * u + 5) := by
    rw [← matTrans_mul, hR, matTrans_id]
  constructor
  · calc matMul (matMul (matTrans (hankelMinorD hu)) (hankelMinorD hu))
                (matMul (hankelMinorDInv hu) (matTrans (hankelMinorDInv hu)))
        = matMul (matTrans (hankelMinorD hu))
                 (matMul (matMul (hankelMinorD hu) (hankelMinorDInv hu)) (matTrans (hankelMinorDInv hu))) := by
            rw [matMul_assoc, ← matMul_assoc (hankelMinorD hu)]
      _ = matMul (matTrans (hankelMinorD hu)) (matTrans (hankelMinorDInv hu)) := by
            rw [hR, matMul_id_left]
      _ = matId (3 * u + 5) := hLt
  · calc matMul (matMul (hankelMinorDInv hu) (matTrans (hankelMinorDInv hu)))
                (matMul (matTrans (hankelMinorD hu)) (hankelMinorD hu))
        = matMul (hankelMinorDInv hu)
                 (matMul (matMul (matTrans (hankelMinorDInv hu)) (matTrans (hankelMinorD hu))) (hankelMinorD hu)) := by
            rw [matMul_assoc, ← matMul_assoc (matTrans (hankelMinorDInv hu))]
      _ = matMul (hankelMinorDInv hu) (hankelMinorD hu) := by
            rw [hRt, matMul_id_left]
      _ = matId (3 * u + 5) := hL

end AllUHankelRank

-- Axiom cleanliness audit on ALL 30 principal v4.1.0 theorems in SharedAxisDepthFive
#print axioms alpha6_eq_depth5
#print axioms alpha6_determined_by_R0_to_R5
#print axioms quadD_sym
#print axioms quadE_sym
#print axioms quadric_isotropy_D_iff
#print axioms quadric_isotropy_E_iff
#print axioms pencil_at_witness_block_diag
#print axioms matP_mul_matPInv
#print axioms claimC_block_conjugation
#print axioms claimC_W_conjugation
#print axioms claimC_krylov_intertwining
#print axioms claimC_krylov_recovery
#print axioms claimC_unit_witness_upper_tri
#print axioms reduced_depth5_GL_equivariant
#print axioms claimE_all_entries_pos
#print axioms claimE_distinct
#print axioms claimE_X_explicit_inv
#print axioms claimE_Xprime_explicit_inv
#print axioms claimE_preserves_R0_to_R5_m6_alpha6
#print axioms claimE_L6_gap_exact
#print axioms claimE_beta_cleared_exact
#print axioms claimE_S_eigenvector_v0_ne_zero
#print axioms claimE_normal_eigenvector_identity
#print axioms rank1_A5_eq_scalar_outer
#print axioms rank1_B5_eq_scalar_outer
#print axioms rank1_ambient_R0_to_R5_eq
#print axioms rank1_all_u_positive_int_pair
#print axioms hankel_witness_krylov_states
#print axioms hankel_minor_left_right_inv
#print axioms hankel_principal_minor_invertible

end SharedAxisDepthFive
