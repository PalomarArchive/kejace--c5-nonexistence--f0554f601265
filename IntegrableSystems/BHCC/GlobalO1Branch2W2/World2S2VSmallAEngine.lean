module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VCorners
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# World II, S2, case (T): `|supp(a)| ≤ 1` polynomial-decoupling & Cramer `t = 0` engine

Provides the two pure-kernel engines that close `|supp(a)| ≤ 1` in `World2S2VPoleLineClose.lean`:

1. **`wronskian2 Q = 0` → `ζ`-independent `c` & polynomial decoupling** (`beta_div_alpha_const_of_wronskian2`,
   `clearLag4`, `clearLag4_g_eq_zero_or_s_eq_zero`):
   - From `wronskian2 Q = 0` over `[CharZero K]`, `-allDegBeta(x₂, x₃, ζ) / allDegAlpha(x₂, x₃, ζ)`
     is independent of `ζ`, so `topAt c Q` holds for ONE fixed `c : K`.
   - Clearing the four `poleN` denominators in `MvPolynomial (Vertex 5) K` via iterated multiaffine
     lifting `clearLag4` yields `(∏ m, poleNPoly m) * G_num * S_num = 0` whenever `col(S₀) = 0`,
     hence `G_num = 0 ∨ S_num = 0` in the integral domain `MvPolynomial (Vertex 5) K`.
   - Extraction of `eval ![x₁, x₂, x₃, ζ] (pG2Poly Q v₂) = 0` from `G_num = 0` via EITHER
     `ex4(j, ζ)` OR a 1-parameter `η₀ + M • η₁` limit (`eval_pG2Poly_eq_zero_of_clearLag4_eq_zero_of_limit`).
   - Unconditional `S_num l₁ ≠ 0 ∨ S_num l₂ ≠ 0` for the four-term rank-3 family `f8` via the
     `T^{4 - k_min}` leading-term theorem (`clearLag4_top_ne_zero_or_of_f8`), with ZERO dependence
     on `(D₂, δ, D₁, a)`.

2. **Unified `t = 0` Cramer `ex4` existence engine** (`exists_sq_submatrix_det_ne_zero_of_injective`,
   `ex4_cofinite_of_aug_inj`, `ex4_of_indep4_MG`, `ex4_of_rank3_zeroSumKer`):
   - Any finite matrix `M : Matrix ι (Fin n) K` with injective `mulVec` admits an `n × n`
     submatrix with `det ≠ 0` (Schur complement + `Matrix.det_mul`).
   - Consequently, if at `t = 0` a `Polynomial K`-matrix `M(T)` annihilating any `poleNLin m₀ ∈ span`
     relation has injective `mulVec`, then `ex4(j, ζ)` holds for co-finitely many `ζ`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. `wronskian2 Q = 0` → `ζ`-independent `c` -/

private theorem eval_aeval_3_sa (F : MvPolynomial (Fin 3) K) (x₂ x₃ z : K) :
    (aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] F).eval z = eval ![x₂, x₃, z] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]
    fin_cases i <;> simp

private theorem derivative_aeval_3_sa (F : MvPolynomial (Fin 3) K) (x₂ x₃ : K) :
    (aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] F).derivative =
      aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X] (pderiv 2 F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, ih, Derivation.leibniz,
      pderiv_X, smul_eq_mul, map_add]
    fin_cases i
    · simp [Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp [Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp [Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- **Constant `β/α` from `wronskian2 Q = 0` over `[CharZero K]`:** if `allDegAlpha(x₂, x₃, ζ₀) ≠ 0`,
then `c := -allDegBeta(x₂, x₃, ζ₀) / allDegAlpha(x₂, x₃, ζ₀)` satisfies
`allDegBeta(x₂, x₃, ζ) + c * allDegAlpha(x₂, x₃, ζ) = 0` for EVERY `ζ : K`. -/
theorem beta_div_alpha_const_of_wronskian2 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hW2 : wronskian2 Q = 0) (x₂ x₃ ζ₀ : K)
    (hα₀ : eval ![x₂, x₃, ζ₀] (allDegAlpha Q) ≠ 0) :
    ∀ ζ : K, eval ![x₂, x₃, ζ] (allDegBeta Q) +
      (-eval ![x₂, x₃, ζ₀] (allDegBeta Q) / eval ![x₂, x₃, ζ₀] (allDegAlpha Q)) *
        eval ![x₂, x₃, ζ] (allDegAlpha Q) = 0 := by
  set φ : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
    aeval ![Polynomial.C x₂, Polynomial.C x₃, Polynomial.X]
  set qα : Polynomial K := φ (allDegAlpha Q)
  set qβ : Polynomial K := φ (allDegBeta Q)
  set c : K := -eval ![x₂, x₃, ζ₀] (allDegBeta Q) / eval ![x₂, x₃, ζ₀] (allDegAlpha Q)
  have hqα_ev : ∀ z : K, qα.eval z = eval ![x₂, x₃, z] (allDegAlpha Q) :=
    eval_aeval_3_sa (allDegAlpha Q) x₂ x₃
  have hqβ_ev : ∀ z : K, qβ.eval z = eval ![x₂, x₃, z] (allDegBeta Q) :=
    eval_aeval_3_sa (allDegBeta Q) x₂ x₃
  have hwr : qα * qβ.derivative - qβ * qα.derivative = 0 := by
    have h0 := congrArg φ hW2
    unfold wronskian2 at h0
    simp only [map_sub, map_mul, map_zero] at h0
    rw [← derivative_aeval_3_sa (allDegBeta Q) x₂ x₃,
      ← derivative_aeval_3_sa (allDegAlpha Q) x₂ x₃] at h0
    exact h0
  set r : Polynomial K := qβ + Polynomial.C c * qα
  have hr_wr : qα * r.derivative = r * qα.derivative := by
    have hdr : r.derivative = qβ.derivative + Polynomial.C c * qα.derivative := by
      simp [r]
    rw [hdr]
    dsimp only [r]
    linear_combination hwr
  have hr0 : r.eval ζ₀ = 0 := by
    simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hqα_ev, hqβ_ev, c]
    field_simp [hα₀]; ring
  have hr_zero : r = 0 := by
    by_contra hne
    obtain ⟨s, hrs, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hne ζ₀
    set m : ℕ := r.rootMultiplicity ζ₀
    have hm_pos : 0 < m := (Polynomial.rootMultiplicity_pos hne).mpr hr0
    have hs_ne : s.eval ζ₀ ≠ 0 := fun hs0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr hs0)
    have hfac : qα * ((Polynomial.C (m : K) * s) + (Polynomial.X - Polynomial.C ζ₀) * s.derivative) =
        (Polynomial.X - Polynomial.C ζ₀) * s * qα.derivative := by
      have h1 := hr_wr
      have hpow : (Polynomial.X - Polynomial.C ζ₀) ^ m =
          (Polynomial.X - Polynomial.C ζ₀) ^ (m - 1) * (Polynomial.X - Polynomial.C ζ₀) := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      have hdr : r.derivative =
          (Polynomial.X - Polynomial.C ζ₀) ^ (m - 1) *
            (Polynomial.C (m : K) * s + (Polynomial.X - Polynomial.C ζ₀) * s.derivative) := by
        rw [hrs, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          mul_one]
        rw [hpow]; ring
      rw [hdr, hrs, hpow] at h1
      have hpow_ne : (Polynomial.X - Polynomial.C ζ₀) ^ (m - 1) ≠ 0 :=
        pow_ne_zero _ (Polynomial.X_sub_C_ne_zero ζ₀)
      apply mul_left_cancel₀ hpow_ne
      linear_combination h1
    have hev := congrArg (Polynomial.eval ζ₀) hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero, hqα_ev] at hev
    have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm_pos)
    exact mul_ne_zero (mul_ne_zero hα₀ hm_ne) hs_ne (by linear_combination hev)
  intro ζ
  have hev := congrArg (Polynomial.eval ζ) hr_zero
  simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
    hqα_ev, hqβ_ev] at hev
  exact hev

/-! ### 2. Polynomial denominator-clearing `clearLag4` & integral-domain decoupling -/

/-- Linear polynomial in `MvPolynomial (Vertex 5) K` representing `poleN Q x η m`. -/
def poleNPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5) :
    MvPolynomial (Vertex 5) K :=
  ∑ S : Vertex 5,
    MvPolynomial.C (if S m = false ∧ Cube.weight S < 4 then
      eval (poleZ x) (pderiv (Fin.removeNth m S) (pderiv top4V Q)) else 0) * X S

/-- Linear polynomial in `MvPolynomial (Vertex 5) K` representing `poleM Q x η m`. -/
def poleMPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5) :
    MvPolynomial (Vertex 5) K :=
  ∑ S : Vertex 5,
    MvPolynomial.C (if S m = false ∧ Cube.weight S < 4 then
      eval (poleZ x) (pderiv (Fin.removeNth m S) (killVarBT top4V Q)) else 0) * X S

theorem poleN_single_sa (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5)
    (S : Vertex 5) :
    poleN Q x (Pi.single S (1 : K)) m =
      if S m = false ∧ Cube.weight S < 4 then
        eval (poleZ x) (pderiv (Fin.removeNth m S) (pderiv top4V Q)) else 0 := by
  have h0 := poleCons_single Q x 0 m S
  have h1 := poleCons_single Q x 1 m S
  have hN : poleN Q x (Pi.single S (1 : K)) m = poleCoefV5 Q x 1 m S - poleCoefV5 Q x 0 m S := by
    linear_combination h1 - h0
  rw [hN]; unfold poleCoefV5
  split_ifs with h
  · unfold poleCoef; ring
  · ring

private theorem poleM_single_sa (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5)
    (S : Vertex 5) :
    poleM Q x (Pi.single S (1 : K)) m =
      if S m = false ∧ Cube.weight S < 4 then
        eval (poleZ x) (pderiv (Fin.removeNth m S) (killVarBT top4V Q)) else 0 := by
  have h0 := poleCons_single Q x 0 m S
  have hM : poleM Q x (Pi.single S (1 : K)) m = poleCoefV5 Q x 0 m S := by linear_combination h0
  rw [hM]; unfold poleCoefV5
  split_ifs with h
  · unfold poleCoef; ring
  · rfl

private theorem fun_eq_sum_single_sa (η : Vertex 5 → K) :
    η = ∑ S : Vertex 5, η S • (Pi.single S (1 : K) : Vertex 5 → K) := by
  funext T
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single T]
  · simp
  · intro S _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem eval_poleNPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5)
    (η : Vertex 5 → K) :
    eval η (poleNPoly Q x m) = poleN Q x η m := by
  have hlin : poleN Q x η m = ∑ S : Vertex 5, η S * poleN Q x (Pi.single S (1 : K)) m := by
    change poleNLin Q x m η = _
    conv_lhs => rw [fun_eq_sum_single_sa η]
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by rw [map_smul, smul_eq_mul]; rfl
  rw [hlin]; unfold poleNPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, eval_C, eval_X, poleN_single_sa]; ring

theorem eval_poleMPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5)
    (η : Vertex 5 → K) :
    eval η (poleMPoly Q x m) = poleM Q x η m := by
  have hlin : poleM Q x η m = ∑ S : Vertex 5, η S * poleM Q x (Pi.single S (1 : K)) m := by
    change poleMLin Q x m η = _
    conv_lhs => rw [fun_eq_sum_single_sa η]
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by rw [map_smul, smul_eq_mul]; rfl
  rw [hlin]; unfold poleMPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, eval_C, eval_X, poleM_single_sa]; ring

private theorem v5Of_nil_false_sa : ∀ m : Fin 5, (v5Of [] : Vertex 5) m = false := by decide
private theorem wt_v5Of_nil_sa : Cube.weight (v5Of [] : Vertex 5) < 4 := by decide
private theorem rem_v5Of_nil_sa : ∀ m : Fin 5, Fin.removeNth m (v5Of [] : Vertex 5) = bot4V := by
  decide

theorem poleNPoly_ne_zero {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0) (m : Fin 5) :
    poleNPoly Q x m ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (Pi.single (v5Of []) (1 : K))) h0
  rw [eval_poleNPoly, map_zero, poleN_single_sa,
    if_pos ⟨v5Of_nil_false_sa m, wt_v5Of_nil_sa⟩, rem_v5Of_nil_sa m] at hev
  exact halp hev

/-- One-variable multiaffine denominator-clearing lift. -/
def clear1 {σ : Type*} (v : Vertex 4) (p q : MvPolynomial σ K)
    (f : (Vertex 4 → K) → MvPolynomial σ K) (P : Vertex 4 → K) : MvPolynomial σ K :=
  q * f (Function.update P v 0) + p * (f (Function.update P v 1) - f (Function.update P v 0))

private theorem eval_clear1 {σ : Type*} (v : Vertex 4) (p q : MvPolynomial σ K)
    (f : (Vertex 4 → K) → MvPolynomial σ K) (g : (Vertex 4 → K) → K)
    (η : σ → K) (hq : eval η q ≠ 0)
    (hf : ∀ P : Vertex 4 → K, eval η (f P) = g P)
    (haff : ∀ (P : Vertex 4 → K) (t : K),
      g (Function.update P v t) = (1 - t) * g (Function.update P v 0) + t * g (Function.update P v 1))
    (P : Vertex 4 → K) :
    eval η (clear1 v p q f P) = eval η q * g (Function.update P v (eval η p / eval η q)) := by
  unfold clear1
  simp only [map_add, map_mul, map_sub, hf]
  rw [haff P (eval η p / eval η q)]
  field_simp [hq]; ring

/-- Base evaluation of `F` at `poleZ ![x 1, x 2, x 3, 0]` cleared over the 4 weight-3 variables
`lagW3 0, lagW3 1, lagW3 2, lagW3 3` with numerators `p r = -poleMPoly Q x (k.succAbove r)` and
denominators `q r = poleNPoly Q x (k.succAbove r)`. -/
def clearLag4 (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (k : Fin 5)
    (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 5) K :=
  let p : Fin 4 → MvPolynomial (Vertex 5) K := fun r ↦ -poleMPoly Q x (k.succAbove r)
  let q : Fin 4 → MvPolynomial (Vertex 5) K := fun r ↦ poleNPoly Q x (k.succAbove r)
  let f0 : (Vertex 4 → K) → MvPolynomial (Vertex 5) K := fun P ↦ MvPolynomial.C (eval P F)
  let f1 := clear1 (lagW3 0) (p 0) (q 0) f0
  let f2 := clear1 (lagW3 1) (p 1) (q 1) f1
  let f3 := clear1 (lagW3 2) (p 2) (q 2) f2
  let f4 := clear1 (lagW3 3) (p 3) (q 3) f3
  f4 (poleZ ![x 1, x 2, x 3, 0])

private theorem eval_update_aff_sa {F : MvPolynomial (Vertex 4) K} {v : Vertex 4}
    (hdeg : F.degreeOf v ≤ 1) (P : Vertex 4 → K) (t : K) :
    eval (Function.update P v t) F =
      (1 - t) * eval (Function.update P v 0) F + t * eval (Function.update P v 1) F := by
  have ht := eval_update_of_degreeOf_le_one hdeg P t
  have h1 := eval_update_of_degreeOf_le_one hdeg P 1
  rw [one_mul] at h1
  linear_combination ht - t * h1

private theorem v4_lagW3_cases_sa (v : Vertex 4) :
    v = lagW3 0 ∨ v = lagW3 1 ∨ v = lagW3 2 ∨ v = lagW3 3 ∨
      (Cube.weight v ≠ 3 ∧ v ≠ lagW3 0 ∧ v ≠ lagW3 1 ∧ v ≠ lagW3 2 ∧ v ≠ lagW3 3) := by
  revert v; decide

private theorem v4_lagW3_cases4_sa (v : Vertex 4) :
    v = lagW3 0 ∨ v = lagW3 1 ∨ v = lagW3 2 ∨ v = lagW3 3 ∨
      (v ≠ lagW3 0 ∧ v ≠ lagW3 1 ∧ v ≠ lagW3 2 ∧ v ≠ lagW3 3) := by
  revert v; decide

private theorem wt_ins_true_sa :
    ∀ (k : Fin 5) (v : Vertex 4), Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
  decide

private theorem wt_ins_lagW3_sa :
    ∀ (k : Fin 5) (r : Fin 4), Cube.weight (Fin.insertNth k true (lagW3 r) : Vertex 5) = 4 := by
  decide

private theorem upLim_eq_updates_sa (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (y : Fin 5 → K) (k : Fin 5) :
    upLim Q x y k =
      Function.update
        (Function.update
          (Function.update
            (Function.update (poleZ ![x 1, x 2, x 3, 0]) (lagW3 3) (y (k.succAbove 3)))
            (lagW3 2) (y (k.succAbove 2)))
          (lagW3 1) (y (k.succAbove 1)))
        (lagW3 0) (y (k.succAbove 0)) := by
  funext v
  have hcases := v4_lagW3_cases_sa v
  rcases hcases with rfl | rfl | rfl | rfl | ⟨hw3, h0, h1, h2, h3⟩
  · rw [Function.update_self]; unfold upLim
    have h4 := wt_ins_lagW3_sa k 0
    rw [dif_neg (by omega), if_pos h4, missCoord_insertNth_lagW3]
  · rw [Function.update_of_ne (show lagW3 1 ≠ lagW3 0 by decide), Function.update_self]; unfold upLim
    have h4 := wt_ins_lagW3_sa k 1
    rw [dif_neg (by omega), if_pos h4, missCoord_insertNth_lagW3]
  · rw [Function.update_of_ne (show lagW3 2 ≠ lagW3 0 by decide),
      Function.update_of_ne (show lagW3 2 ≠ lagW3 1 by decide), Function.update_self]; unfold upLim
    have h4 := wt_ins_lagW3_sa k 2
    rw [dif_neg (by omega), if_pos h4, missCoord_insertNth_lagW3]
  · rw [Function.update_of_ne (show lagW3 3 ≠ lagW3 0 by decide),
      Function.update_of_ne (show lagW3 3 ≠ lagW3 1 by decide),
      Function.update_of_ne (show lagW3 3 ≠ lagW3 2 by decide), Function.update_self]; unfold upLim
    have h4 := wt_ins_lagW3_sa k 3
    rw [dif_neg (by omega), if_pos h4, missCoord_insertNth_lagW3]
  · rw [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3, ← upLim_const Q x 0 k]
    unfold upLim
    have hne4 : Cube.weight (Fin.insertNth k true v : Vertex 5) ≠ 4 := by
      have := wt_ins_true_sa k v; omega
    by_cases hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4
    · rw [dif_pos hlt, dif_pos hlt]
    · rw [dif_neg hlt, dif_neg hlt, if_neg hne4, if_neg hne4]

theorem eval_clearLag4 {Q : MvPolynomial (Vertex 4) K} (x : Fin 4 → K) (k : Fin 5)
    {F : MvPolynomial (Vertex 4) K} (hF : ∀ r : Fin 4, F.degreeOf (lagW3 r) ≤ 1)
    (η : Vertex 5 → K) (hN : ∀ r : Fin 4, poleN Q x η (k.succAbove r) ≠ 0) :
    eval η (clearLag4 Q x k F) =
      (∏ r : Fin 4, poleN Q x η (k.succAbove r)) * eval (upLim Q x (poleLim Q x η) k) F := by
  let p : Fin 4 → MvPolynomial (Vertex 5) K := fun r ↦ -poleMPoly Q x (k.succAbove r)
  let q : Fin 4 → MvPolynomial (Vertex 5) K := fun r ↦ poleNPoly Q x (k.succAbove r)
  have hq_ev : ∀ r : Fin 4, eval η (q r) = poleN Q x η (k.succAbove r) := fun r ↦ eval_poleNPoly Q x _ η
  have hp_ev : ∀ r : Fin 4, eval η (p r) / eval η (q r) = poleLim Q x η (k.succAbove r) := fun r ↦ by
    simp only [p, q, map_neg, eval_poleMPoly, eval_poleNPoly, poleLim_eq]
  have hq_ne : ∀ r : Fin 4, eval η (q r) ≠ 0 := fun r ↦ by rw [hq_ev]; exact hN r
  let f0 : (Vertex 4 → K) → MvPolynomial (Vertex 5) K := fun P ↦ MvPolynomial.C (eval P F)
  let f1 := clear1 (lagW3 0) (p 0) (q 0) f0
  let f2 := clear1 (lagW3 1) (p 1) (q 1) f1
  let f3 := clear1 (lagW3 2) (p 2) (q 2) f2
  let f4 := clear1 (lagW3 3) (p 3) (q 3) f3
  have hf1 : ∀ P, eval η (f1 P) = eval η (q 0) *
      eval (Function.update P (lagW3 0) (poleLim Q x η (k.succAbove 0))) F := fun P ↦ by
    rw [← hp_ev 0]
    exact eval_clear1 (lagW3 0) (p 0) (q 0) f0 (fun P ↦ eval P F) η (hq_ne 0)
      (fun P ↦ by simp [f0]) (eval_update_aff_sa (hF 0)) P
  have hf2 : ∀ P, eval η (f2 P) = eval η (q 1) * (eval η (q 0) *
      eval (Function.update (Function.update P (lagW3 1) (poleLim Q x η (k.succAbove 1)))
        (lagW3 0) (poleLim Q x η (k.succAbove 0))) F) := fun P ↦ by
    rw [← hp_ev 1]
    exact eval_clear1 (lagW3 1) (p 1) (q 1) f1 _ η (hq_ne 1) hf1 (fun P t ↦ by
      have hcomm : ∀ s : K,
          Function.update (Function.update P (lagW3 1) s) (lagW3 0) (poleLim Q x η (k.succAbove 0)) =
            Function.update (Function.update P (lagW3 0) (poleLim Q x η (k.succAbove 0))) (lagW3 1) s :=
        fun s ↦ Function.update_comm (by decide) _ _ P
      rw [hcomm t, hcomm 0, hcomm 1, eval_update_aff_sa (hF 1)]; ring) P
  have hf3 : ∀ P, eval η (f3 P) = eval η (q 2) * (eval η (q 1) * (eval η (q 0) *
      eval (Function.update (Function.update (Function.update P (lagW3 2) (poleLim Q x η (k.succAbove 2)))
        (lagW3 1) (poleLim Q x η (k.succAbove 1))) (lagW3 0) (poleLim Q x η (k.succAbove 0))) F)) :=
    fun P ↦ by
      rw [← hp_ev 2]
      exact eval_clear1 (lagW3 2) (p 2) (q 2) f2 _ η (hq_ne 2) hf2 (fun P t ↦ by
        have hcomm : ∀ s : K,
            Function.update (Function.update (Function.update P (lagW3 2) s)
              (lagW3 1) (poleLim Q x η (k.succAbove 1))) (lagW3 0) (poleLim Q x η (k.succAbove 0)) =
            Function.update (Function.update (Function.update P (lagW3 1) (poleLim Q x η (k.succAbove 1)))
              (lagW3 0) (poleLim Q x η (k.succAbove 0))) (lagW3 2) s := fun s ↦ by
          rw [Function.update_comm (show lagW3 2 ≠ lagW3 1 by decide),
            Function.update_comm (show lagW3 2 ≠ lagW3 0 by decide)]
        rw [hcomm t, hcomm 0, hcomm 1, eval_update_aff_sa (hF 2)]; ring) P
  have hf4 : eval η (f4 (poleZ ![x 1, x 2, x 3, 0])) =
      eval η (q 3) * (eval η (q 2) * (eval η (q 1) * (eval η (q 0) *
        eval (Function.update (Function.update (Function.update (Function.update
          (poleZ ![x 1, x 2, x 3, 0]) (lagW3 3) (poleLim Q x η (k.succAbove 3)))
          (lagW3 2) (poleLim Q x η (k.succAbove 2)))
          (lagW3 1) (poleLim Q x η (k.succAbove 1)))
          (lagW3 0) (poleLim Q x η (k.succAbove 0))) F))) := by
    rw [← hp_ev 3]
    exact eval_clear1 (lagW3 3) (p 3) (q 3) f3 _ η (hq_ne 3) hf3 (fun P t ↦ by
      have hcomm : ∀ s : K,
          Function.update (Function.update (Function.update (Function.update P (lagW3 3) s)
            (lagW3 2) (poleLim Q x η (k.succAbove 2)))
            (lagW3 1) (poleLim Q x η (k.succAbove 1)))
            (lagW3 0) (poleLim Q x η (k.succAbove 0)) =
          Function.update (Function.update (Function.update (Function.update P
            (lagW3 2) (poleLim Q x η (k.succAbove 2)))
            (lagW3 1) (poleLim Q x η (k.succAbove 1)))
            (lagW3 0) (poleLim Q x η (k.succAbove 0))) (lagW3 3) s := fun s ↦ by
        rw [Function.update_comm (show lagW3 3 ≠ lagW3 2 by decide),
          Function.update_comm (show lagW3 3 ≠ lagW3 1 by decide),
          Function.update_comm (show lagW3 3 ≠ lagW3 0 by decide)]
      rw [hcomm t, hcomm 0, hcomm 1, eval_update_aff_sa (hF 3)]; ring) (poleZ ![x 1, x 2, x 3, 0])
  change eval η (f4 (poleZ ![x 1, x 2, x 3, 0])) = _
  rw [hf4, ← upLim_eq_updates_sa Q x (poleLim Q x η) k, Fin.prod_univ_four,
    hq_ev 0, hq_ev 1, hq_ev 2, hq_ev 3]
  ring

private theorem degreeOf_pderiv_topAt_le_sa {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (c : K) (v₂ : Vertex 4) (r : Fin 4) :
    (pderiv v₂ (topAt c Q)).degreeOf (lagW3 r) ≤ 1 :=
  (degreeOf_pderiv_le' v₂ (lagW3 r) (topAt c Q)).trans (degreeOf_topAt_le hMA c (lagW3 r))

private theorem degreeOf_pderiv_top_le_sa {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (r : Fin 4) :
    (pderiv top4V Q).degreeOf (lagW3 r) ≤ 1 :=
  (degreeOf_pderiv_le' top4V (lagW3 r) Q).trans (hMA (lagW3 r))

/-- **Decoupled integral-domain vanishing lemma:** whenever `col(Fin.insertNth j true v₂) = 0`,
`l ∉ Fin.insertNth j true v₂`, and `topAt c Q` vanishes on the `(x 2, x 3)` profile for ONE
`ζ`-independent constant `c`, EITHER `clearLag4 Q x j (pderiv v₂ (topAt c Q)) = 0` OR
`clearLag4 Q x l (pderiv top4V Q) = 0` in `MvPolynomial (Vertex 5) K`! -/
theorem clearLag4_g_eq_zero_or_s_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (x : Fin 4 → K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0)
    (c : K)
    (hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0)
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2)
    (j l : Fin 5) (hlS : (Fin.insertNth j true v₂ : Vertex 5) l = false)
    (hcol0 : ∀ (m : Fin 5) (z : K), poleCoefV5 Q x z m (Fin.insertNth j true v₂) = 0) :
    clearLag4 Q x j (pderiv v₂ (topAt c Q)) = 0 ∨
      clearLag4 Q x l (pderiv top4V Q) = 0 := by
  set P_N : MvPolynomial (Vertex 5) K := ∏ m : Fin 5, poleNPoly Q x m
  set P_G : MvPolynomial (Vertex 5) K := clearLag4 Q x j (pderiv v₂ (topAt c Q))
  set P_S : MvPolynomial (Vertex 5) K := clearLag4 Q x l (pderiv top4V Q)
  have hprod0 : P_N * (P_G * P_S) = 0 := by
    apply MvPolynomial.funext
    intro η
    rw [map_zero, map_mul, map_mul]
    by_cases hN : ∀ m : Fin 5, poleN Q x η m ≠ 0
    · have hG := eval_clearLag4 x j (degreeOf_pderiv_topAt_le_sa hMA c v₂) η (fun r ↦ hN _)
      have hS := eval_clearLag4 x l (degreeOf_pderiv_top_le_sa hMA) η (fun r ↦ hN _)
      have hGS0 : tGrad Q x η c j v₂ * tSlope Q x η l = 0 := by
        by_cases hAl : tSlope Q x η l = 0
        · rw [hAl, mul_zero]
        · have h0 := tGrad_eq_zero_of_col_zero hMA hcross x hA0 hB0 η hN c hprof v₂ hv₂ j l hlS
            hAl (fun m ↦ hcol0 m (poleLim Q x η m))
          rw [h0, zero_mul]
      dsimp only [P_G, P_S]
      rw [hG, hS]
      have hmul : ((∏ r : Fin 4, poleN Q x η (j.succAbove r)) *
          eval (upLim Q x (poleLim Q x η) j) (pderiv v₂ (topAt c Q))) *
          ((∏ r : Fin 4, poleN Q x η (l.succAbove r)) *
          eval (upLim Q x (poleLim Q x η) l) (pderiv top4V Q)) = 0 := by
        unfold tGrad tSlope at hGS0
        linear_combination (∏ r : Fin 4, poleN Q x η (j.succAbove r)) *
          (∏ r : Fin 4, poleN Q x η (l.succAbove r)) * hGS0
      rw [hmul, mul_zero]
    · push Not at hN
      obtain ⟨m₀, hm₀⟩ := hN
      have hPN0 : eval η P_N = 0 := by
        dsimp only [P_N]
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by rw [eval_poleNPoly, hm₀])
      rw [hPN0, zero_mul]
  have hPN_ne : P_N ≠ 0 := by
    dsimp only [P_N]
    exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ poleNPoly_ne_zero halp m
  exact mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hPN_ne)

/-- From `clearLag4 Q x j (pderiv v₂ (topAt c Q)) = 0` and `ex4(j, ζ)`, deduce
`eval ![x 1, x 2, x 3, ζ] (pG2Poly Q v₂) = 0`. -/
theorem eval_pG2Poly_eq_zero_of_clearLag4_of_ex4 {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (c ζ : K)
    (hαζ : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0)
    (hc_eq : eval ![x 2, x 3, ζ] (allDegBeta Q) + c * eval ![x 2, x 3, ζ] (allDegAlpha Q) = 0)
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2) (j : Fin 5)
    (hG0 : clearLag4 Q x j (pderiv v₂ (topAt c Q)) = 0)
    (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, m ≠ j → poleN Q x η m ≠ 0)
    (hlim : ∀ m : Fin 5, m ≠ j → poleLim Q x η m = ζ) :
    eval ![x 1, x 2, x 3, ζ] (pG2Poly Q v₂) = 0 := by
  have hev := congrArg (MvPolynomial.eval η) hG0
  rw [map_zero, eval_clearLag4 x j (degreeOf_pderiv_topAt_le_sa hMA c v₂) η
    (fun r ↦ hN _ (Fin.succAbove_ne j r))] at hev
  have hprod_ne : (∏ r : Fin 4, poleN Q x η (j.succAbove r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ hN _ (Fin.succAbove_ne j r)
  have hpd0 : eval (upLim Q x (poleLim Q x η) j) (pderiv v₂ (topAt c Q)) = 0 :=
    (mul_eq_zero.mp hev).resolve_left hprod_ne
  have hU : upLim Q x (poleLim Q x η) j = poleZ ![x 1, x 2, x 3, ζ] := by
    rw [upLim_eq_updates_sa]
    funext v
    have hcases := v4_lagW3_cases_sa v
    rcases hcases with rfl | rfl | rfl | rfl | ⟨hw3, h0, h1, h2, h3⟩
    · simp [hlim _ (Fin.succAbove_ne j 0), poleZ, show weightFin5 (lagW3 0) = 3 by decide]
    · simp [Function.update_of_ne (show lagW3 1 ≠ lagW3 0 by decide),
        hlim _ (Fin.succAbove_ne j 1), poleZ, show weightFin5 (lagW3 1) = 3 by decide]
    · simp [Function.update_of_ne (show lagW3 2 ≠ lagW3 0 by decide),
        Function.update_of_ne (show lagW3 2 ≠ lagW3 1 by decide),
        hlim _ (Fin.succAbove_ne j 2), poleZ, show weightFin5 (lagW3 2) = 3 by decide]
    · simp [Function.update_of_ne (show lagW3 3 ≠ lagW3 0 by decide),
        Function.update_of_ne (show lagW3 3 ≠ lagW3 1 by decide),
        Function.update_of_ne (show lagW3 3 ≠ lagW3 2 by decide),
        hlim _ (Fin.succAbove_ne j 3), poleZ, show weightFin5 (lagW3 3) = 3 by decide]
    · simp only [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3]
      unfold poleZ
      have hw : weightFin5 v = 0 ∨ weightFin5 v = 1 ∨ weightFin5 v = 2 ∨ weightFin5 v = 4 := by
        have : ∀ w : Vertex 4, Cube.weight w ≠ 3 →
            weightFin5 w = 0 ∨ weightFin5 w = 1 ∨ weightFin5 w = 2 ∨ weightFin5 w = 4 := by decide
        exact this v hw3
      rcases hw with h | h | h | h <;> simp [h]
  rw [hU] at hpd0
  have hc_val : c = -eval ![x 2, x 3, ζ] (allDegBeta Q) / eval ![x 2, x 3, ζ] (allDegAlpha Q) := by
    field_simp [hαζ]; linear_combination hc_eq
  rw [hc_val] at hpd0
  have hvt : v₂ ≠ top4V := fun h ↦ by rw [h] at hv₂; exact absurd hv₂ (by decide)
  exact eval_pG2Poly_eq_zero_of_pderiv_topAt hMA (x 1) (x 2) (x 3) ζ hαζ v₂ hvt hpd0

/-- From `ex4(l, ζ)` and `allDegA(x 1, x 2, x 3, ζ) ≠ 0`, deduce `clearLag4 Q x l (pderiv top4V Q) ≠ 0`. -/
theorem clearLag4_top_ne_zero_of_ex4 {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (ζ : K)
    (hAζ : eval ![x 1, x 2, x 3, ζ] (allDegA Q) ≠ 0) (l : Fin 5)
    (η : Vertex 5 → K)
    (hN : ∀ m : Fin 5, m ≠ l → poleN Q x η m ≠ 0)
    (hlim : ∀ m : Fin 5, m ≠ l → poleLim Q x η m = ζ) :
    clearLag4 Q x l (pderiv top4V Q) ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval η) h0
  rw [map_zero, eval_clearLag4 x l (degreeOf_pderiv_top_le_sa hMA) η
    (fun r ↦ hN _ (Fin.succAbove_ne l r))] at hev
  have hprod_ne : (∏ r : Fin 4, poleN Q x η (l.succAbove r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ hN _ (Fin.succAbove_ne l r)
  have hpd0 : eval (upLim Q x (poleLim Q x η) l) (pderiv top4V Q) = 0 :=
    (mul_eq_zero.mp hev).resolve_left hprod_ne
  have hU : upLim Q x (poleLim Q x η) l = poleZ ![x 1, x 2, x 3, ζ] := by
    rw [upLim_eq_updates_sa]
    funext v
    have hcases := v4_lagW3_cases_sa v
    rcases hcases with rfl | rfl | rfl | rfl | ⟨hw3, h0, h1, h2, h3⟩
    · simp [hlim _ (Fin.succAbove_ne l 0), poleZ, show weightFin5 (lagW3 0) = 3 by decide]
    · simp [Function.update_of_ne (show lagW3 1 ≠ lagW3 0 by decide),
        hlim _ (Fin.succAbove_ne l 1), poleZ, show weightFin5 (lagW3 1) = 3 by decide]
    · simp [Function.update_of_ne (show lagW3 2 ≠ lagW3 0 by decide),
        Function.update_of_ne (show lagW3 2 ≠ lagW3 1 by decide),
        hlim _ (Fin.succAbove_ne l 2), poleZ, show weightFin5 (lagW3 2) = 3 by decide]
    · simp [Function.update_of_ne (show lagW3 3 ≠ lagW3 0 by decide),
        Function.update_of_ne (show lagW3 3 ≠ lagW3 1 by decide),
        Function.update_of_ne (show lagW3 3 ≠ lagW3 2 by decide),
        hlim _ (Fin.succAbove_ne l 3), poleZ, show weightFin5 (lagW3 3) = 3 by decide]
    · simp only [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3]
      unfold poleZ
      have hw : weightFin5 v = 0 ∨ weightFin5 v = 1 ∨ weightFin5 v = 2 ∨ weightFin5 v = 4 := by
        have : ∀ w : Vertex 4, Cube.weight w ≠ 3 →
            weightFin5 w = 0 ∨ weightFin5 w = 1 ∨ weightFin5 w = 2 ∨ weightFin5 w = 4 := by decide
        exact this v hw3
      rcases hw with h | h | h | h <;> simp [h]
  rw [hU, eval_poleZ_pderiv_top hMA] at hpd0
  exact hAζ hpd0

/-! ### 3. 1-parameter `η₀ + M • η₁` limit extraction from `clearLag4 = 0` -/

private theorem coeff_mul_top_of_natDegree_le {p q : Polynomial K} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · intro x hx hne
    have hsum : x.1 + x.2 = m + n := Finset.mem_antidiagonal.mp hx
    by_cases h1 : m < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : n < x.2 := by
        by_contra hle; apply hne; ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : m + n = m + n)) h

private theorem poly_deg_le_and_coeff_clear1 {v : Vertex 4} {ζ : K}
    {p q : Polynomial K} {d_step : ℕ} {a : K}
    (hp_deg : p.natDegree ≤ d_step) (hq_deg : q.natDegree ≤ d_step)
    (hq_coeff : q.coeff d_step = a) (hp_coeff : p.coeff d_step = ζ * a)
    {f : (Vertex 4 → K) → Polynomial K} {g : (Vertex 4 → K) → K} {d_prev : ℕ}
    (hf_deg : ∀ P, (f P).natDegree ≤ d_prev)
    (hf_coeff : ∀ P, (f P).coeff d_prev = g P)
    (haff : ∀ (P : Vertex 4 → K) (t : K),
      g (Function.update P v t) = (1 - t) * g (Function.update P v 0) + t * g (Function.update P v 1))
    (P : Vertex 4 → K) :
    (q * f (Function.update P v 0) + p * (f (Function.update P v 1) - f (Function.update P v 0))).natDegree ≤
      d_step + d_prev ∧
    (q * f (Function.update P v 0) + p * (f (Function.update P v 1) - f (Function.update P v 0))).coeff
      (d_step + d_prev) = a * g (Function.update P v ζ) := by
  set u0 := f (Function.update P v 0)
  set u1 := f (Function.update P v 1)
  have hsub_deg : (u1 - u0).natDegree ≤ d_prev :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hf_deg _) (hf_deg _))
  have h1_deg : (q * u0).natDegree ≤ d_step + d_prev :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hq_deg (hf_deg _))
  have h2_deg : (p * (u1 - u0)).natDegree ≤ d_step + d_prev :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hp_deg hsub_deg)
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le h1_deg h2_deg), ?_⟩
  rw [Polynomial.coeff_add,
    coeff_mul_top_of_natDegree_le hq_deg (hf_deg _),
    coeff_mul_top_of_natDegree_le hp_deg hsub_deg,
    Polynomial.coeff_sub, hq_coeff, hp_coeff, hf_coeff, hf_coeff, haff P ζ]
  ring

private theorem poleN_eq_sum_v5_sa (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (η : Vertex 5 → K) (m : Fin 5) :
    poleN Q x η m = ∑ S : Vertex 5,
      if S m = false ∧ Cube.weight S < 4 then
        η S * eval (poleZ x) (pderiv (Fin.removeNth m S) (pderiv top4V Q))
      else 0 := by
  change poleNLin Q x m η = _
  conv_lhs => rw [fun_eq_sum_single_sa η]
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  change η S * poleN Q x (Pi.single S (1 : K)) m = _
  rw [poleN_single_sa]
  split_ifs <;> ring

private theorem poleM_eq_sum_v5_sa (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (η : Vertex 5 → K) (m : Fin 5) :
    poleM Q x η m = ∑ S : Vertex 5,
      if S m = false ∧ Cube.weight S < 4 then
        η S * eval (poleZ x) (pderiv (Fin.removeNth m S) (killVarBT top4V Q))
      else 0 := by
  have hlin : ∀ (s : Finset (Vertex 5)),
      poleM Q x (∑ S ∈ s, η S • Pi.single S (1 : K)) m =
        ∑ S ∈ s, η S * poleM Q x (Pi.single S (1 : K)) m := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp [poleM, lowEta]
    | @insert S s hS ih =>
      rw [Finset.sum_insert hS, Finset.sum_insert hS]
      have hfun : (η S • Pi.single S (1 : K) + ∑ T ∈ s, η T • Pi.single T (1 : K)) =
          fun v ↦ (∑ T ∈ s, η T • Pi.single T (1 : K)) v + η S * (Pi.single S (1 : K) : Vertex 5 → K) v := by
        funext v; simp [add_comm]
      rw [hfun, poleM_lin, ih, add_comm]
  conv_lhs => rw [fun_eq_sum_single_sa η]
  rw [hlin Finset.univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [poleM_single_sa]
  split_ifs <;> ring

private theorem aeval_line_poleNPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5)
    (η₀ η₁ : Vertex 5 → K) :
    aeval (fun S ↦ Polynomial.C (η₀ S) + Polynomial.C (η₁ S) * Polynomial.X) (poleNPoly Q x m) =
      Polynomial.C (poleN Q x η₀ m) + Polynomial.C (poleN Q x η₁ m) * Polynomial.X := by
  rw [poleN_eq_sum_v5_sa Q x η₀ m, poleN_eq_sum_v5_sa Q x η₁ m]
  unfold poleNPoly
  rw [map_sum, map_sum Polynomial.C, map_sum Polynomial.C, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs
  · simp only [map_mul, aeval_X, aeval_C, Polynomial.algebraMap_eq, Polynomial.C_mul]; ring
  · simp

private theorem aeval_line_poleMPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5)
    (η₀ η₁ : Vertex 5 → K) :
    aeval (fun S ↦ Polynomial.C (η₀ S) + Polynomial.C (η₁ S) * Polynomial.X) (poleMPoly Q x m) =
      Polynomial.C (poleM Q x η₀ m) + Polynomial.C (poleM Q x η₁ m) * Polynomial.X := by
  rw [poleM_eq_sum_v5_sa Q x η₀ m, poleM_eq_sum_v5_sa Q x η₁ m]
  unfold poleMPoly
  rw [map_sum, map_sum Polynomial.C, map_sum Polynomial.C, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs
  · simp only [map_mul, aeval_X, aeval_C, Polynomial.algebraMap_eq, Polynomial.C_mul]; ring
  · simp

/-- **1-parameter `η₀ + M • η₁` limit extraction:** if `clearLag4 Q x j (pderiv v₂ (topAt c Q)) = 0`
and `η₀, η₁` realize `poleLim → ζ` at every `m ≠ j` via either degree-1 (`poleN η₁ m ≠ 0 ∧ poleCons ζ η₁ m = 0`)
or degree-0 (`poleN η₁ m = 0 ∧ poleM η₁ m = 0 ∧ poleN η₀ m ≠ 0 ∧ poleCons ζ η₀ m = 0`), then
`eval ![x 1, x 2, x 3, ζ] (pG2Poly Q v₂) = 0`! -/
theorem eval_pG2Poly_eq_zero_of_clearLag4_of_limit {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (c ζ : K)
    (hαζ : eval ![x 2, x 3, ζ] (allDegAlpha Q) ≠ 0)
    (hc_eq : eval ![x 2, x 3, ζ] (allDegBeta Q) + c * eval ![x 2, x 3, ζ] (allDegAlpha Q) = 0)
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2) (j : Fin 5)
    (hG0 : clearLag4 Q x j (pderiv v₂ (topAt c Q)) = 0)
    (η₀ η₁ : Vertex 5 → K)
    (hslots : ∀ r : Fin 4,
      (poleN Q x η₁ (j.succAbove r) ≠ 0 ∧
        poleM Q x η₁ (j.succAbove r) + ζ * poleN Q x η₁ (j.succAbove r) = 0) ∨
      (poleN Q x η₁ (j.succAbove r) = 0 ∧ poleM Q x η₁ (j.succAbove r) = 0 ∧
        poleN Q x η₀ (j.succAbove r) ≠ 0 ∧
        poleM Q x η₀ (j.succAbove r) + ζ * poleN Q x η₀ (j.succAbove r) = 0)) :
    eval ![x 1, x 2, x 3, ζ] (pG2Poly Q v₂) = 0 := by
  classical
  set F := pderiv v₂ (topAt c Q)
  set φ : MvPolynomial (Vertex 5) K →ₐ[K] Polynomial K :=
    aeval (fun S : Vertex 5 ↦ Polynomial.C (η₀ S) + Polynomial.C (η₁ S) * Polynomial.X)
  set d : Fin 4 → ℕ := fun r ↦ if poleN Q x η₁ (j.succAbove r) ≠ 0 then 1 else 0
  set a : Fin 4 → K := fun r ↦
    if poleN Q x η₁ (j.succAbove r) ≠ 0 then poleN Q x η₁ (j.succAbove r) else poleN Q x η₀ (j.succAbove r)
  have ha_ne : ∀ r : Fin 4, a r ≠ 0 := fun r ↦ by
    rcases hslots r with ⟨h1, _⟩ | ⟨h1, _, h0, _⟩
    · simp [a, h1]
    · simp [a, h1, h0]
  set pP : Fin 4 → Polynomial K := fun r ↦ φ (-poleMPoly Q x (j.succAbove r))
  set qP : Fin 4 → Polynomial K := fun r ↦ φ (poleNPoly Q x (j.succAbove r))
  have hslot_poly : ∀ r : Fin 4,
      (pP r).natDegree ≤ d r ∧ (qP r).natDegree ≤ d r ∧
      (qP r).coeff (d r) = a r ∧ (pP r).coeff (d r) = ζ * a r := by
    intro r
    have hqeq : qP r = Polynomial.C (poleN Q x η₀ (j.succAbove r)) +
        Polynomial.C (poleN Q x η₁ (j.succAbove r)) * Polynomial.X :=
      aeval_line_poleNPoly Q x (j.succAbove r) η₀ η₁
    have hpeq : pP r = Polynomial.C (-poleM Q x η₀ (j.succAbove r)) +
        Polynomial.C (-poleM Q x η₁ (j.succAbove r)) * Polynomial.X := by
      dsimp only [pP]; rw [map_neg, aeval_line_poleMPoly]; simp [Polynomial.C_neg]; ring
    rcases hslots r with ⟨h1, hc1⟩ | ⟨h1, hm1, h0, hc0⟩
    · have hd1 : d r = 1 := by simp [d, h1]
      have ha1 : a r = poleN Q x η₁ (j.succAbove r) := by simp [a, h1]
      rw [hd1, ha1, hqeq, hpeq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_mul_le).trans (by simp)))
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_mul_le).trans (by simp)))
      · simp
      · simp; linear_combination -hc1
    · have hd0 : d r = 0 := by simp [d, h1]
      have ha0 : a r = poleN Q x η₀ (j.succAbove r) := by simp [a, h1]
      rw [hd0, ha0, hqeq, hpeq, h1, hm1]
      simp only [neg_zero, Polynomial.C_0, zero_mul, add_zero, Polynomial.natDegree_C, le_refl,
        Polynomial.coeff_C_zero, true_and]
      linear_combination -hc0
  have hF := degreeOf_pderiv_topAt_le_sa hMA c v₂
  let f0 : (Vertex 4 → K) → Polynomial K := fun P ↦ Polynomial.C (eval P F)
  let f1 : (Vertex 4 → K) → Polynomial K := fun P ↦
    qP 0 * f0 (Function.update P (lagW3 0) 0) + pP 0 * (f0 (Function.update P (lagW3 0) 1) - f0 (Function.update P (lagW3 0) 0))
  let f2 : (Vertex 4 → K) → Polynomial K := fun P ↦
    qP 1 * f1 (Function.update P (lagW3 1) 0) + pP 1 * (f1 (Function.update P (lagW3 1) 1) - f1 (Function.update P (lagW3 1) 0))
  let f3 : (Vertex 4 → K) → Polynomial K := fun P ↦
    qP 2 * f2 (Function.update P (lagW3 2) 0) + pP 2 * (f2 (Function.update P (lagW3 2) 1) - f2 (Function.update P (lagW3 2) 0))
  let f4 : (Vertex 4 → K) → Polynomial K := fun P ↦
    qP 3 * f3 (Function.update P (lagW3 3) 0) + pP 3 * (f3 (Function.update P (lagW3 3) 1) - f3 (Function.update P (lagW3 3) 0))
  have hφ_eq : φ (clearLag4 Q x j F) = f4 (poleZ ![x 1, x 2, x 3, 0]) := by
    simp only [clearLag4, clear1, f4, f3, f2, f1, f0, pP, qP, φ, map_add, map_mul, map_sub, map_neg,
      aeval_C, Polynomial.algebraMap_eq]
  have h1 := fun P ↦ poly_deg_le_and_coeff_clear1 (v := lagW3 0) (ζ := ζ)
    (hslot_poly 0).1 (hslot_poly 0).2.1 (hslot_poly 0).2.2.1 (hslot_poly 0).2.2.2
    (f := f0) (g := fun P ↦ eval P F) (d_prev := 0)
    (fun P ↦ by simp [f0]) (fun P ↦ by simp [f0]) (eval_update_aff_sa (hF 0)) P
  have h2 := fun P ↦ poly_deg_le_and_coeff_clear1 (v := lagW3 1) (ζ := ζ)
    (hslot_poly 1).1 (hslot_poly 1).2.1 (hslot_poly 1).2.2.1 (hslot_poly 1).2.2.2
    (f := f1) (g := fun P ↦ a 0 * eval (Function.update P (lagW3 0) ζ) F) (d_prev := d 0 + 0)
    (fun P ↦ (h1 P).1) (fun P ↦ (h1 P).2) (fun P t ↦ by
      have hcomm : ∀ s : K, Function.update (Function.update P (lagW3 1) s) (lagW3 0) ζ =
          Function.update (Function.update P (lagW3 0) ζ) (lagW3 1) s :=
        fun s ↦ Function.update_comm (by decide) _ _ P
      rw [hcomm t, hcomm 0, hcomm 1, eval_update_aff_sa (hF 1)]; ring) P
  have h3 := fun P ↦ poly_deg_le_and_coeff_clear1 (v := lagW3 2) (ζ := ζ)
    (hslot_poly 2).1 (hslot_poly 2).2.1 (hslot_poly 2).2.2.1 (hslot_poly 2).2.2.2
    (f := f2) (g := fun P ↦ a 1 * (a 0 * eval (Function.update (Function.update P (lagW3 1) ζ) (lagW3 0) ζ) F))
    (d_prev := d 1 + (d 0 + 0))
    (fun P ↦ (h2 P).1) (fun P ↦ (h2 P).2) (fun P t ↦ by
      have hcomm : ∀ s : K, Function.update (Function.update (Function.update P (lagW3 2) s)
          (lagW3 1) ζ) (lagW3 0) ζ =
          Function.update (Function.update (Function.update P (lagW3 1) ζ) (lagW3 0) ζ) (lagW3 2) s :=
        fun s ↦ by
          rw [Function.update_comm (show lagW3 2 ≠ lagW3 1 by decide),
            Function.update_comm (show lagW3 2 ≠ lagW3 0 by decide)]
      rw [hcomm t, hcomm 0, hcomm 1, eval_update_aff_sa (hF 2)]; ring) P
  have h4 := poly_deg_le_and_coeff_clear1 (v := lagW3 3) (ζ := ζ)
    (hslot_poly 3).1 (hslot_poly 3).2.1 (hslot_poly 3).2.2.1 (hslot_poly 3).2.2.2
    (f := f3)
    (g := fun P ↦ a 2 * (a 1 * (a 0 * eval (Function.update (Function.update (Function.update P (lagW3 2) ζ)
      (lagW3 1) ζ) (lagW3 0) ζ) F)))
    (d_prev := d 2 + (d 1 + (d 0 + 0)))
    (fun P ↦ (h3 P).1) (fun P ↦ (h3 P).2) (fun P t ↦ by
      have hcomm : ∀ s : K, Function.update (Function.update (Function.update (Function.update P (lagW3 3) s)
          (lagW3 2) ζ) (lagW3 1) ζ) (lagW3 0) ζ =
          Function.update (Function.update (Function.update (Function.update P (lagW3 2) ζ)
          (lagW3 1) ζ) (lagW3 0) ζ) (lagW3 3) s :=
        fun s ↦ by
          rw [Function.update_comm (show lagW3 3 ≠ lagW3 2 by decide),
            Function.update_comm (show lagW3 3 ≠ lagW3 1 by decide),
            Function.update_comm (show lagW3 3 ≠ lagW3 0 by decide)]
      rw [hcomm t, hcomm 0, hcomm 1, eval_update_aff_sa (hF 3)]; ring) (poleZ ![x 1, x 2, x 3, 0])
  have hzero : f4 (poleZ ![x 1, x 2, x 3, 0]) = 0 := by rw [← hφ_eq, hG0, map_zero]
  have hc0 : (f4 (poleZ ![x 1, x 2, x 3, 0])).coeff (d 3 + (d 2 + (d 1 + (d 0 + 0)))) = 0 := by
    rw [hzero, Polynomial.coeff_zero]
  rw [h4.2] at hc0
  have hpt : Function.update (Function.update (Function.update (Function.update
      (poleZ ![x 1, x 2, x 3, 0]) (lagW3 3) ζ) (lagW3 2) ζ) (lagW3 1) ζ) (lagW3 0) ζ =
      poleZ ![x 1, x 2, x 3, ζ] := by
    rw [← upLim_eq_updates_sa Q x (fun _ ↦ ζ) j, upLim_const]
  rw [hpt] at hc0
  have hpd0 : eval (poleZ ![x 1, x 2, x 3, ζ]) F = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_left (ha_ne 3))).resolve_left
      (ha_ne 2))).resolve_left (ha_ne 1))).resolve_left (ha_ne 0)
  have hc_val : c = -eval ![x 2, x 3, ζ] (allDegBeta Q) / eval ![x 2, x 3, ζ] (allDegAlpha Q) := by
    field_simp [hαζ]; linear_combination hc_eq
  dsimp only [F] at hpd0
  rw [hc_val] at hpd0
  have hvt : v₂ ≠ top4V := fun h ↦ by rw [h] at hv₂; exact absurd hv₂ (by decide)
  exact eval_pG2Poly_eq_zero_of_pderiv_topAt hMA (x 1) (x 2) (x 3) ζ hαζ v₂ hvt hpd0

/-! ### 4. The `T^{4 - k_min}` leading-term theorem for `f8` (`clearLag4_top_ne_zero_or_of_f8`) -/

/-- Taylor expansion of a multiaffine function `g : (Fin 4 → K) → K` at `(f, f, f, f)`. -/
private def taylorCoeff4 (g : (Fin 4 → K) → K) (f : K) (I : Finset (Fin 4)) : K :=
  ∑ J ∈ I.powerset, (-1 : K) ^ (I.card - J.card) * g (fun r ↦ if r ∈ J then f + 1 else f)

private theorem multiaff_taylor_expand (g : (Fin 4 → K) → K) (f : K)
    (haff : ∀ (r : Fin 4) (y : Fin 4 → K) (t : K),
      g (Function.update y r (f + t)) =
        (1 - t) * g (Function.update y r f) + t * g (Function.update y r (f + 1)))
    (u : Fin 4 → K) :
    g (fun r ↦ f + u r) = ∑ I : Finset (Fin 4), taylorCoeff4 g f I * ∏ r ∈ I, u r := by
  -- Prove directly by binary expansion in u 0, u 1, u 2, u 3
  have hbin : ∀ (y : Fin 4 → K),
      g (fun r ↦ f + u r) =
        ∑ J : Finset (Fin 4),
          (∏ r ∈ J, u r) * (∏ r ∈ Finset.univ \ J, (1 - u r)) *
            g (fun r ↦ if r ∈ J then f + 1 else f) := by
    intro _
    -- Induct on stepping from `f + u r` to `{f, f + 1}` for r = 0, 1, 2, 3
    have step : ∀ (r : Fin 4) (y : Fin 4 → K),
        g (Function.update y r (f + u r)) =
          (1 - u r) * g (Function.update y r f) + u r * g (Function.update y r (f + 1)) :=
      fun r y ↦ haff r y (u r)
    -- Expand all 16 subsets explicitly via Finset.univ of Fin 4
    have h0 := step 0 (fun r ↦ f + u r)
    have heq0 : Function.update (fun r : Fin 4 ↦ f + u r) 0 (f + u 0) = fun r ↦ f + u r := by
      funext r; by_cases h : r = 0 <;> simp [h]
    rw [heq0] at h0
    -- Write out all 4 coordinates cleanly
    have expand4 : ∀ (F0 : (Fin 4 → K) → K),
        (∀ (r : Fin 4) (y : Fin 4 → K) (t : K),
          F0 (Function.update y r (f + t)) =
            (1 - t) * F0 (Function.update y r f) + t * F0 (Function.update y r (f + 1))) →
        F0 (fun r ↦ f + u r) =
          ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
            (if b0 then u 0 else 1 - u 0) * (if b1 then u 1 else 1 - u 1) *
            (if b2 then u 2 else 1 - u 2) * (if b3 then u 3 else 1 - u 3) *
            F0 ![if b0 then f + 1 else f, if b1 then f + 1 else f,
                if b2 then f + 1 else f, if b3 then f + 1 else f] := by
      intro F0 hF0
      have s0 : F0 ![f + u 0, f + u 1, f + u 2, f + u 3] =
          (1 - u 0) * F0 ![f, f + u 1, f + u 2, f + u 3] +
          u 0 * F0 ![f + 1, f + u 1, f + u 2, f + u 3] := by
        have h := hF0 0 ![f + u 0, f + u 1, f + u 2, f + u 3] (u 0)
        have hA : Function.update ![f + u 0, f + u 1, f + u 2, f + u 3] 0 (f + u 0) =
            ![f + u 0, f + u 1, f + u 2, f + u 3] := by funext i; fin_cases i <;> rfl
        have hB : Function.update ![f + u 0, f + u 1, f + u 2, f + u 3] 0 f =
            ![f, f + u 1, f + u 2, f + u 3] := by funext i; fin_cases i <;> rfl
        have hC : Function.update ![f + u 0, f + u 1, f + u 2, f + u 3] 0 (f + 1) =
            ![f + 1, f + u 1, f + u 2, f + u 3] := by funext i; fin_cases i <;> rfl
        rw [hA, hB, hC] at h; exact h
      have s1 : ∀ x0, F0 ![x0, f + u 1, f + u 2, f + u 3] =
          (1 - u 1) * F0 ![x0, f, f + u 2, f + u 3] +
          u 1 * F0 ![x0, f + 1, f + u 2, f + u 3] := fun x0 ↦ by
        have h := hF0 1 ![x0, f + u 1, f + u 2, f + u 3] (u 1)
        have hA : Function.update ![x0, f + u 1, f + u 2, f + u 3] 1 (f + u 1) =
            ![x0, f + u 1, f + u 2, f + u 3] := by funext i; fin_cases i <;> rfl
        have hB : Function.update ![x0, f + u 1, f + u 2, f + u 3] 1 f =
            ![x0, f, f + u 2, f + u 3] := by funext i; fin_cases i <;> rfl
        have hC : Function.update ![x0, f + u 1, f + u 2, f + u 3] 1 (f + 1) =
            ![x0, f + 1, f + u 2, f + u 3] := by funext i; fin_cases i <;> rfl
        rw [hA, hB, hC] at h; exact h
      have s2 : ∀ x0 x1, F0 ![x0, x1, f + u 2, f + u 3] =
          (1 - u 2) * F0 ![x0, x1, f, f + u 3] +
          u 2 * F0 ![x0, x1, f + 1, f + u 3] := fun x0 x1 ↦ by
        have h := hF0 2 ![x0, x1, f + u 2, f + u 3] (u 2)
        have hA : Function.update ![x0, x1, f + u 2, f + u 3] 2 (f + u 2) =
            ![x0, x1, f + u 2, f + u 3] := by funext i; fin_cases i <;> rfl
        have hB : Function.update ![x0, x1, f + u 2, f + u 3] 2 f =
            ![x0, x1, f, f + u 3] := by funext i; fin_cases i <;> rfl
        have hC : Function.update ![x0, x1, f + u 2, f + u 3] 2 (f + 1) =
            ![x0, x1, f + 1, f + u 3] := by funext i; fin_cases i <;> rfl
        rw [hA, hB, hC] at h; exact h
      have s3 : ∀ x0 x1 x2, F0 ![x0, x1, x2, f + u 3] =
          (1 - u 3) * F0 ![x0, x1, x2, f] +
          u 3 * F0 ![x0, x1, x2, f + 1] := fun x0 x1 x2 ↦ by
        have h := hF0 3 ![x0, x1, x2, f + u 3] (u 3)
        have hA : Function.update ![x0, x1, x2, f + u 3] 3 (f + u 3) =
            ![x0, x1, x2, f + u 3] := by funext i; fin_cases i <;> rfl
        have hB : Function.update ![x0, x1, x2, f + u 3] 3 f =
            ![x0, x1, x2, f] := by funext i; fin_cases i <;> rfl
        have hC : Function.update ![x0, x1, x2, f + u 3] 3 (f + 1) =
            ![x0, x1, x2, f + 1] := by funext i; fin_cases i <;> rfl
        rw [hA, hB, hC] at h; exact h
      have hfun : (fun r : Fin 4 ↦ f + u r) = ![f + u 0, f + u 1, f + u 2, f + u 3] := by
        funext i; fin_cases i <;> rfl
      rw [hfun, s0]
      simp only [s1, s2, s3, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      ring
    rw [expand4 g haff]
    -- Match the 16 Bool quadruples with `J : Finset (Fin 4)` via equivalence
    let e : (Bool × Bool × Bool × Bool) ≃ Finset (Fin 4) :=
      { toFun := fun ⟨b0, b1, b2, b3⟩ ↦ Finset.univ.filter fun r : Fin 4 ↦ ![b0, b1, b2, b3] r = true
        invFun := fun J ↦ (decide (0 ∈ J), decide (1 ∈ J), decide (2 ∈ J), decide (3 ∈ J))
        left_inv := fun ⟨b0, b1, b2, b3⟩ ↦ by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
        right_inv := fun J ↦ by
          ext r; fin_cases r <;> simp }
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b0 _ ↦ Finset.sum_congr rfl fun b1 _ ↦
      Finset.sum_congr rfl fun b2 _ ↦ Finset.sum_congr rfl fun b3 _ ↦ ?_
    have hpt : (fun r : Fin 4 ↦ if r ∈ e (b0, b1, b2, b3) then f + 1 else f) =
        ![if b0 then f + 1 else f, if b1 then f + 1 else f,
          if b2 then f + 1 else f, if b3 then f + 1 else f] := by
      funext r; fin_cases r <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [e]
    rw [hpt]
    congr 1
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [e, Fin.prod_univ_four, Finset.prod_filter, Finset.sdiff_eq_filter] <;> ring
  rw [hbin (fun _ ↦ 0)]
  -- Expand `∏_{r ∉ J} (1 - u r) = ∑_{S ⊆ univ \ J} (-1)^|S| ∏_{r ∈ S} u r` and collect by `I = J ∪ S`
  have h1m : ∀ J : Finset (Fin 4),
      (∏ r ∈ Finset.univ \ J, (1 - u r)) =
        ∑ S ∈ (Finset.univ \ J).powerset, (-1 : K) ^ S.card * ∏ r ∈ S, u r := fun J ↦ by
    have hswap : (∏ r ∈ Finset.univ \ J, (1 - u r)) = ∏ r ∈ Finset.univ \ J, (-u r + 1) :=
      Finset.prod_congr rfl fun r _ ↦ by ring
    rw [hswap, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp [Finset.prod_neg]
  simp_rw [h1m, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_sigma']
  have h2 : ∑ I : Finset (Fin 4), taylorCoeff4 g f I * ∏ r ∈ I, u r =
      ∑ p ∈ (Finset.univ : Finset (Finset (Fin 4))).sigma (fun I ↦ I.powerset),
        (-1 : K) ^ (p.1.card - p.2.card) * g (fun r ↦ if r ∈ p.2 then f + 1 else f) *
          ∏ r ∈ p.1, u r := by
    simp_rw [taylorCoeff4, Finset.sum_mul]
    rw [Finset.sum_sigma']
  rw [h2]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨J, S⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp ⊢
    exact Finset.subset_union_left
  · rintro ⟨J₁, S₁⟩ hp₁ ⟨J₂, S₂⟩ hp₂ hEq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
    obtain ⟨hU, rfl⟩ := hEq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, Finset.subset_sdiff,
      true_and] at hp₁ hp₂
    have hS : S₁ = S₂ := by
      ext r
      have h1 : r ∈ J₁ ∪ S₁ ↔ r ∈ J₁ ∪ S₂ := by rw [hU]
      by_cases hr : r ∈ J₁
      · exact ⟨fun hs ↦ absurd (Finset.disjoint_left.mp hp₁.2 hs) (not_not.mpr hr),
          fun hs ↦ absurd (Finset.disjoint_left.mp hp₂.2 hs) (not_not.mpr hr)⟩
      · simpa [Finset.mem_union, hr] using h1
    subst hS; rfl
  · rintro ⟨I, J⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp
    refine ⟨⟨J, I \ J⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and]
      intro r hr; simp only [Finset.mem_sdiff] at hr ⊢; exact ⟨Finset.mem_univ r, hr.2⟩
    · simp [Finset.union_sdiff_of_subset hp]
  · rintro ⟨J, S⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, Finset.subset_sdiff,
      true_and] at hp
    have hdisj : Disjoint J S := hp.2.symm
    rw [Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left,
      Finset.prod_union hdisj]
    ring

private theorem eval_aeval_poly_sa (f : Vertex 5 → Polynomial K) (T : K)
    (P : MvPolynomial (Vertex 5) K) :
    (aeval f P).eval T = MvPolynomial.eval (fun S ↦ (f S).eval T) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p S hp => simp [hp]

private theorem clearLag4_taylor_line [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (l : Fin 5) (η₀ : Vertex 5 → K) :
    let alp := eval (poleZ x) (pderiv bot4V (pderiv top4V Q))
    let g0 : (Fin 4 → K) → K := fun y ↦ eval
      (Function.update (Function.update (Function.update (Function.update
        (poleZ ![x 1, x 2, x 3, 0]) (lagW3 3) (y 3)) (lagW3 2) (y 2)) (lagW3 1) (y 1)) (lagW3 0) (y 0))
      (pderiv top4V Q)
    aeval (fun S : Vertex 5 ↦ Polynomial.C (η₀ S) +
        Polynomial.C ((Pi.single (v5Of []) (1 : K) : Vertex 5 → K) S) * Polynomial.X)
      (clearLag4 Q x l (pderiv top4V Q)) =
      ∑ I : Finset (Fin 4),
        Polynomial.C (taylorCoeff4 g0 f I *
          ∏ r ∈ I, (-(poleM Q x η₀ (l.succAbove r) + f * poleN Q x η₀ (l.succAbove r)))) *
        ∏ r ∈ Finset.univ \ I,
          (Polynomial.C (poleN Q x η₀ (l.succAbove r)) + Polynomial.C alp * Polynomial.X) := by
  classical
  intro alp g0
  set LHS : Polynomial K := aeval (fun S : Vertex 5 ↦ Polynomial.C (η₀ S) +
      Polynomial.C ((Pi.single (v5Of []) (1 : K) : Vertex 5 → K) S) * Polynomial.X)
    (clearLag4 Q x l (pderiv top4V Q))
  set RHS : Polynomial K := ∑ I : Finset (Fin 4),
    Polynomial.C (taylorCoeff4 g0 f I *
      ∏ r ∈ I, (-(poleM Q x η₀ (l.succAbove r) + f * poleN Q x η₀ (l.succAbove r)))) *
    ∏ r ∈ Finset.univ \ I,
      (Polynomial.C (poleN Q x η₀ (l.succAbove r)) + Polynomial.C alp * Polynomial.X)
  have hev_eq : ∀ T : K, (∀ r : Fin 4, poleN Q x η₀ (l.succAbove r) + alp * T ≠ 0) →
      LHS.eval T = RHS.eval T := by
    intro T hNT
    set ηT : Vertex 5 → K := fun S ↦ η₀ S + (Pi.single (v5Of []) (1 : K) : Vertex 5 → K) S * T
    have hLHS : LHS.eval T = eval ηT (clearLag4 Q x l (pderiv top4V Q)) := by
      dsimp only [LHS]
      rw [eval_aeval_poly_sa]
      exact congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun S ↦ by simp [ηT])
    have hN_bot : ∀ m : Fin 5, poleN Q x (Pi.single (v5Of []) (1 : K)) m = alp := fun m ↦ by
      rw [poleN_single_sa, if_pos ⟨v5Of_nil_false_sa m, wt_v5Of_nil_sa⟩, rem_v5Of_nil_sa m]
    have hM_bot : ∀ m : Fin 5, poleM Q x (Pi.single (v5Of []) (1 : K)) m = -f * alp := fun m ↦ by
      rw [poleM_single_sa, if_pos ⟨v5Of_nil_false_sa m, wt_v5Of_nil_sa⟩, rem_v5Of_nil_sa m, hEb]
    have hNT_eq : ∀ m : Fin 5, poleN Q x ηT m = poleN Q x η₀ m + alp * T := fun m ↦ by
      have hηT : ηT = fun S ↦ η₀ S + T * (Pi.single (v5Of []) (1 : K) : Vertex 5 → K) S := by
        funext S; simp [ηT, mul_comm]
      rw [hηT, poleN_lin, hN_bot m]; ring
    have hMT_eq : ∀ m : Fin 5, poleM Q x ηT m = poleM Q x η₀ m - f * alp * T := fun m ↦ by
      have hηT : ηT = fun S ↦ η₀ S + T * (Pi.single (v5Of []) (1 : K) : Vertex 5 → K) S := by
        funext S; simp [ηT, mul_comm]
      rw [hηT, poleM_lin, hM_bot m]; ring
    have hN_ne : ∀ r : Fin 4, poleN Q x ηT (l.succAbove r) ≠ 0 := fun r ↦ by
      rw [hNT_eq]; exact hNT r
    rw [hLHS, eval_clearLag4 x l (degreeOf_pderiv_top_le_sa hMA) ηT hN_ne]
    set u : Fin 4 → K := fun r ↦
      -(poleM Q x η₀ (l.succAbove r) + f * poleN Q x η₀ (l.succAbove r)) /
        (poleN Q x η₀ (l.succAbove r) + alp * T)
    have hlim_eq : ∀ r : Fin 4, poleLim Q x ηT (l.succAbove r) = f + u r := fun r ↦ by
      rw [poleLim_eq, hMT_eq, hNT_eq]
      have hnr := hNT r
      dsimp only [u]; field_simp [hnr]; ring
    have hU_eq : eval (upLim Q x (poleLim Q x ηT) l) (pderiv top4V Q) = g0 (fun r ↦ f + u r) := by
      rw [upLim_eq_updates_sa]
      dsimp only [g0]
      simp only [hlim_eq]
    rw [hU_eq]
    have haff_g0 : ∀ (r : Fin 4) (y : Fin 4 → K) (t : K),
        g0 (Function.update y r (f + t)) =
          (1 - t) * g0 (Function.update y r f) + t * g0 (Function.update y r (f + 1)) := by
      intro r y t
      have hdeg := degreeOf_pderiv_top_le_sa hMA r
      have h1 : ∀ s : K,
          Function.update (Function.update (Function.update (Function.update
            (poleZ ![x 1, x 2, x 3, 0]) (lagW3 3) (Function.update y r s 3))
            (lagW3 2) (Function.update y r s 2))
            (lagW3 1) (Function.update y r s 1))
            (lagW3 0) (Function.update y r s 0) =
          Function.update (Function.update (Function.update (Function.update (Function.update
            (poleZ ![x 1, x 2, x 3, 0]) (lagW3 3) (y 3)) (lagW3 2) (y 2)) (lagW3 1) (y 1)) (lagW3 0) (y 0))
            (lagW3 r) s := fun s ↦ by
        funext v
        have hcases := v4_lagW3_cases4_sa v
        rcases hcases with rfl | rfl | rfl | rfl | ⟨h0, h1', h2, h3⟩
        · fin_cases r <;> simp [Function.update, show lagW3 0 ≠ lagW3 1 by decide,
            show lagW3 0 ≠ lagW3 2 by decide, show lagW3 0 ≠ lagW3 3 by decide]
        · fin_cases r <;> simp [Function.update, show lagW3 1 ≠ lagW3 0 by decide,
            show lagW3 1 ≠ lagW3 2 by decide, show lagW3 1 ≠ lagW3 3 by decide]
        · fin_cases r <;> simp [Function.update, show lagW3 2 ≠ lagW3 0 by decide,
            show lagW3 2 ≠ lagW3 1 by decide, show lagW3 2 ≠ lagW3 3 by decide]
        · fin_cases r <;> simp [Function.update, show lagW3 3 ≠ lagW3 0 by decide,
            show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide]
        · fin_cases r <;> simp [Function.update_of_ne h0, Function.update_of_ne h1',
            Function.update_of_ne h2, Function.update_of_ne h3]
      dsimp only [g0]
      rw [h1 (f + t), h1 f, h1 (f + 1)]
      set P0 := Function.update (Function.update (Function.update (Function.update
        (poleZ ![x 1, x 2, x 3, 0]) (lagW3 3) (y 3)) (lagW3 2) (y 2)) (lagW3 1) (y 1)) (lagW3 0) (y 0)
      have ha := eval_update_aff_sa hdeg P0 (f + t)
      have hb := eval_update_aff_sa hdeg P0 f
      have hc := eval_update_aff_sa hdeg P0 (f + 1)
      linear_combination ha - (1 - t) * hb - t * hc
    rw [multiaff_taylor_expand g0 f haff_g0 u, Finset.mul_sum]
    dsimp only [RHS]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X]
    have hsplit : (∏ r : Fin 4, poleN Q x ηT (l.succAbove r)) =
        (∏ r ∈ I, (poleN Q x η₀ (l.succAbove r) + alp * T)) *
        (∏ r ∈ Finset.univ \ I, (poleN Q x η₀ (l.succAbove r) + alp * T)) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ I)]
      exact Finset.prod_congr rfl fun r _ ↦ hNT_eq (l.succAbove r)
    rw [hsplit]
    have hcancel : (∏ r ∈ I, (poleN Q x η₀ (l.succAbove r) + alp * T)) * (∏ r ∈ I, u r) =
        ∏ r ∈ I, (-(poleM Q x η₀ (l.succAbove r) + f * poleN Q x η₀ (l.succAbove r))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      dsimp only [u]; exact mul_div_cancel₀ _ (hNT r)
    linear_combination (taylorCoeff4 g0 f I *
      ∏ r ∈ Finset.univ \ I, (poleN Q x η₀ (l.succAbove r) + alp * T)) * hcancel
  by_contra hne
  have hsub : LHS - RHS ≠ 0 := sub_ne_zero.mpr hne
  set badT : Finset K := (LHS - RHS).roots.toFinset ∪
    Finset.univ.image (fun r : Fin 4 ↦ -poleN Q x η₀ (l.succAbove r) / alp)
  obtain ⟨T, hT⟩ := Infinite.exists_notMem_finset badT
  have hNT : ∀ r : Fin 4, poleN Q x η₀ (l.succAbove r) + alp * T ≠ 0 := by
    intro r h0
    apply hT; refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩)
    dsimp only [alp] at h0 ⊢; field_simp [halp]; linear_combination -h0
  have hroot : (LHS - RHS).IsRoot T := by
    change (LHS - RHS).eval T = 0
    rw [Polynomial.eval_sub, hev_eq T hNT, sub_self]
  exact hT (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub).mpr hroot)))

private theorem natDegree_prod_linear_le {ι : Type*} (s : Finset ι) (a b : ι → K) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have h1 : (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
    exact (Polynomial.natDegree_mul_le).trans (by omega)

private theorem coeff_prod_linear_top {ι : Type*} (s : Finset ι) (a : ι → K) (c : K) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C c * Polynomial.X)).coeff s.card = c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    have h1 : (Polynomial.C (a i) + Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
    have h2 : (∏ j ∈ s, (Polynomial.C (a j) + Polynomial.C c * Polynomial.X)).natDegree ≤ s.card :=
      natDegree_prod_linear_le s a (fun _ ↦ c)
    rw [show s.card + 1 = 1 + s.card by omega,
      coeff_mul_top_of_natDegree_le h1 h2, ih]
    simp

private theorem filt_card_0_fin4_sa :
    (Finset.univ : Finset (Finset (Fin 4))).filter (fun I ↦ I.card = 0) = {∅} := by decide
private theorem filt_card_1_fin4_sa :
    (Finset.univ : Finset (Finset (Fin 4))).filter (fun I ↦ I.card = 1) =
      {{0}, {1}, {2}, {3}} := by decide
private theorem filt_card_2_fin4_sa :
    (Finset.univ : Finset (Finset (Fin 4))).filter (fun I ↦ I.card = 2) =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
private theorem filt_card_3_fin4_sa :
    (Finset.univ : Finset (Finset (Fin 4))).filter (fun I ↦ I.card = 3) =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
private theorem filt_card_4_fin4_sa :
    (Finset.univ : Finset (Finset (Fin 4))).filter (fun I ↦ I.card = 4) =
      {Finset.univ} := by decide

set_option maxHeartbeats 600000 in
/-- **Unconditional `S_num l₁ ≠ 0 ∨ S_num l₂ ≠ 0` for the four-term rank-3 family `f8`**
(`G = c₀ * [0, 1, -1, -1, 1, 0]` with `c₀ ≠ 0`): for ANY `l₁ ∈ {0, 1}` and ANY `l₂ ∈ {3, 4}`,
at least one of `clearLag4 Q x l₁ (pderiv top4V Q)` and `clearLag4 Q x l₂ (pderiv top4V Q)` is
nonzero — with ZERO assumptions on `(D₂, δ, D₁, a)`. -/
theorem clearLag4_top_ne_zero_or_of_f8 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hA_ex : ∃ ζ₀ : K, eval ![x 1, x 2, x 3, ζ₀] (allDegA Q) ≠ 0)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (hf8 : poleCoef Q x f (pairV 0 1) = 0 ∧ poleCoef Q x f (pairV 0 2) = c₀ ∧
      poleCoef Q x f (pairV 0 3) = -c₀ ∧ poleCoef Q x f (pairV 1 2) = -c₀ ∧
      poleCoef Q x f (pairV 1 3) = c₀ ∧ poleCoef Q x f (pairV 2 3) = 0)
    {l₁ l₂ : Fin 5} (hl₁ : l₁ = 0 ∨ l₁ = 1) (hl₂ : l₂ = 3 ∨ l₂ = 4) :
    clearLag4 Q x l₁ (pderiv top4V Q) ≠ 0 ∨ clearLag4 Q x l₂ (pderiv top4V Q) ≠ 0 := by
  classical
  by_contra hboth; push Not at hboth
  obtain ⟨hS1, hS2⟩ := hboth
  set alp := eval (poleZ x) (pderiv bot4V (pderiv top4V Q))
  set g0 : (Fin 4 → K) → K := fun y ↦ eval
    (Function.update (Function.update (Function.update (Function.update
      (poleZ ![x 1, x 2, x 3, 0]) (lagW3 3) (y 3)) (lagW3 2) (y 2)) (lagW3 1) (y 1)) (lagW3 0) (y 0))
    (pderiv top4V Q)
  -- Non-vanishing of g0 (hence some taylorCoeff4 g0 f I ≠ 0)
  have hex_c : ∃ I : Finset (Fin 4), taylorCoeff4 g0 f I ≠ 0 := by
    obtain ⟨ζ₀, hζ₀⟩ := hA_ex
    by_contra hall; push Not at hall
    have haff_g0 : ∀ (r : Fin 4) (y : Fin 4 → K) (t : K),
        g0 (Function.update y r (f + t)) =
          (1 - t) * g0 (Function.update y r f) + t * g0 (Function.update y r (f + 1)) := by
      intro r y t
      have hdeg := degreeOf_pderiv_top_le_sa hMA r
      have h1 : ∀ s : K,
          Function.update (Function.update (Function.update (Function.update
            (poleZ ![x 1, x 2, x 3, 0]) (lagW3 3) (Function.update y r s 3))
            (lagW3 2) (Function.update y r s 2))
            (lagW3 1) (Function.update y r s 1))
            (lagW3 0) (Function.update y r s 0) =
          Function.update (Function.update (Function.update (Function.update (Function.update
            (poleZ ![x 1, x 2, x 3, 0]) (lagW3 3) (y 3)) (lagW3 2) (y 2)) (lagW3 1) (y 1)) (lagW3 0) (y 0))
            (lagW3 r) s := fun s ↦ by
        funext v
        have hcases := v4_lagW3_cases4_sa v
        rcases hcases with rfl | rfl | rfl | rfl | ⟨h0, h1', h2, h3⟩
        · fin_cases r <;> simp [Function.update, show lagW3 0 ≠ lagW3 1 by decide,
            show lagW3 0 ≠ lagW3 2 by decide, show lagW3 0 ≠ lagW3 3 by decide]
        · fin_cases r <;> simp [Function.update, show lagW3 1 ≠ lagW3 0 by decide,
            show lagW3 1 ≠ lagW3 2 by decide, show lagW3 1 ≠ lagW3 3 by decide]
        · fin_cases r <;> simp [Function.update, show lagW3 2 ≠ lagW3 0 by decide,
            show lagW3 2 ≠ lagW3 1 by decide, show lagW3 2 ≠ lagW3 3 by decide]
        · fin_cases r <;> simp [Function.update, show lagW3 3 ≠ lagW3 0 by decide,
            show lagW3 3 ≠ lagW3 1 by decide, show lagW3 3 ≠ lagW3 2 by decide]
        · fin_cases r <;> simp [Function.update_of_ne h0, Function.update_of_ne h1',
            Function.update_of_ne h2, Function.update_of_ne h3]
      dsimp only [g0]
      rw [h1 (f + t), h1 f, h1 (f + 1)]
      set P0 := Function.update (Function.update (Function.update (Function.update
        (poleZ ![x 1, x 2, x 3, 0]) (lagW3 3) (y 3)) (lagW3 2) (y 2)) (lagW3 1) (y 1)) (lagW3 0) (y 0)
      have ha := eval_update_aff_sa hdeg P0 (f + t)
      have hb := eval_update_aff_sa hdeg P0 f
      have hc := eval_update_aff_sa hdeg P0 (f + 1)
      linear_combination ha - (1 - t) * hb - t * hc
    have h0 := multiaff_taylor_expand g0 f haff_g0 (fun _ ↦ ζ₀ - f)
    simp only [hall, zero_mul, Finset.sum_const_zero, add_sub_cancel] at h0
    have hpt : g0 (fun _ ↦ ζ₀) = eval ![x 1, x 2, x 3, ζ₀] (allDegA Q) := by
      rw [← eval_poleZ_pderiv_top hMA]
      dsimp only [g0]
      exact congrArg (fun P ↦ MvPolynomial.eval P (pderiv top4V Q))
        (by rw [← upLim_eq_updates_sa Q x (fun _ ↦ ζ₀) 0, upLim_const])
    rw [hpt] at h0; exact hζ₀ h0
  -- Choose minimum cardinality `k` with `∃ I, I.card = k ∧ taylorCoeff4 g0 f I ≠ 0`
  have hex_nat : ∃ k : ℕ, ∃ I : Finset (Fin 4), I.card = k ∧ taylorCoeff4 g0 f I ≠ 0 := by
    obtain ⟨I, hI⟩ := hex_c; exact ⟨I.card, I, rfl, hI⟩
  set k : ℕ := Nat.find hex_nat with hk_def
  obtain ⟨I₀, hI₀_card, hI₀_ne⟩ := Nat.find_spec hex_nat
  rw [← hk_def] at hI₀_card
  have hk_min : ∀ I : Finset (Fin 4), I.card < k → taylorCoeff4 g0 f I = 0 := by
    intro I hlt
    by_contra hne
    exact Nat.find_min hex_nat hlt ⟨I, rfl, hne⟩
  have hk_le4 : k ≤ 4 := by
    rw [← hI₀_card]; exact (Finset.card_le_univ I₀).trans (by simp)
  -- For either `l = l₁` or `l = l₂`, extracting coeff `(4 - k)` gives homogeneous vanishing!
  have hhom : ∀ (l : Fin 5), clearLag4 Q x l (pderiv top4V Q) = 0 →
      ∀ η₀ : Vertex 5 → K,
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun I ↦ I.card = k),
          taylorCoeff4 g0 f I *
            ∏ r ∈ I, (-(poleM Q x η₀ (l.succAbove r) + f * poleN Q x η₀ (l.succAbove r))) = 0 := by
    intro l hSl η₀
    have hline := clearLag4_taylor_line hMA x f halp hEb l η₀
    rw [hSl, map_zero] at hline
    have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff (4 - k)) hline.symm
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
    have hterm : ∀ I : Finset (Fin 4),
        (Polynomial.C (taylorCoeff4 g0 f I *
          ∏ r ∈ I, (-(poleM Q x η₀ (l.succAbove r) + f * poleN Q x η₀ (l.succAbove r)))) *
          ∏ r ∈ Finset.univ \ I,
            (Polynomial.C (poleN Q x η₀ (l.succAbove r)) + Polynomial.C alp * Polynomial.X)).coeff (4 - k) =
        if I.card = k then
          alp ^ (4 - k) * (taylorCoeff4 g0 f I *
            ∏ r ∈ I, (-(poleM Q x η₀ (l.succAbove r) + f * poleN Q x η₀ (l.succAbove r))))
        else 0 := by
      intro I
      rw [Polynomial.coeff_C_mul]
      by_cases heq : I.card = k
      · rw [if_pos heq]
        have hcard : (Finset.univ \ I : Finset (Fin 4)).card = 4 - k := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, heq]
        rw [← hcard, coeff_prod_linear_top, hcard]; ring
      · rw [if_neg heq]
        by_cases hlt : I.card < k
        · rw [hk_min I hlt, zero_mul, zero_mul]
        · have hgt : k < I.card := by omega
          have hI_le : I.card ≤ 4 := (Finset.card_le_univ I).trans (by simp)
          have hcard : (Finset.univ \ I : Finset (Fin 4)).card < 4 - k := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]; omega
          have hdeg := natDegree_prod_linear_le (Finset.univ \ I)
            (fun r ↦ poleN Q x η₀ (l.succAbove r)) (fun _ ↦ alp)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hcard), mul_zero]
    have hcoeff' : ∑ I : Finset (Fin 4),
        (if I.card = k then
          alp ^ (4 - k) * (taylorCoeff4 g0 f I *
            ∏ r ∈ I, (-(poleM Q x η₀ (l.succAbove r) + f * poleN Q x η₀ (l.succAbove r))))
        else 0) = 0 :=
      (Finset.sum_congr rfl fun I _ ↦ (hterm I).symm).trans hcoeff
    rw [← Finset.sum_filter, ← Finset.mul_sum] at hcoeff'
    exact (mul_eq_zero.mp hcoeff').resolve_left (pow_ne_zero (4 - k) halp)
  -- Sparse 3-coordinate evaluation `η(a, b, d)` on `[v5Of [0,2], v5Of [0,3], v5Of [1,3]]`
  have hnegL_3 : ∀ (a b d : K),
      let η := linCombDir ![v5Of [0, 2], v5Of [0, 3], v5Of [1, 3]] ![a, b, d]
      (-(poleM Q x η 0 + f * poleN Q x η 0) = -c₀ * d) ∧
      (-(poleM Q x η 1 + f * poleN Q x η 1) = -c₀ * b) ∧
      (-(poleM Q x η 2 + f * poleN Q x η 2) = c₀ * (d - b)) ∧
      (-(poleM Q x η 3 + f * poleN Q x η 3) = -c₀ * a) ∧
      (-(poleM Q x η 4 + f * poleN Q x η 4) = c₀ * (-a + b - d)) := by
    intro a b d
    have hL : ∀ m : Fin 5, poleM Q x (linCombDir ![v5Of [0, 2], v5Of [0, 3], v5Of [1, 3]] ![a, b, d]) m +
        f * poleN Q x (linCombDir ![v5Of [0, 2], v5Of [0, 3], v5Of [1, 3]] ![a, b, d]) m =
        a * poleCoefV5 Q x f m (v5Of [0, 2]) + b * poleCoefV5 Q x f m (v5Of [0, 3]) +
          d * poleCoefV5 Q x f m (v5Of [1, 3]) := fun m ↦ by
      rw [poleCons_linCombDir, Fin.sum_univ_three]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hL 0, poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 0 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_of_false Q x f 0 (v5Of [1, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        hf8.2.1]; ring
    · rw [hL 1, poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 2]) (pairV 0 1) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 1 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 1 (v5Of [1, 3]) (by decide),
        hf8.1, hf8.2.1]; ring
    · rw [hL 2, poleCoefV5_eq_zero_of_true Q x f 2 (v5Of [0, 2]) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [0, 3]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 2 (v5Of [1, 3]) (pairV 1 2) (by decide) (by decide) (by decide),
        hf8.2.1, hf8.2.2.2.1]; ring
    · rw [hL 3, poleCoefV5_eq_of_false Q x f 3 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [0, 3]) (by decide),
        poleCoefV5_eq_zero_of_true Q x f 3 (v5Of [1, 3]) (by decide),
        hf8.2.1]; ring
    · rw [hL 4, poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 2]) (pairV 0 2) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [0, 3]) (pairV 0 3) (by decide) (by decide) (by decide),
        poleCoefV5_eq_of_false Q x f 4 (v5Of [1, 3]) (pairV 1 3) (by decide) (by decide) (by decide),
        hf8.2.1, hf8.2.2.1, hf8.2.2.2.2.1]; ring
  -- Deduce vanishing of `P_k` on BOTH `H₁ = {w₁ = w₂ - w₃}` and `H₂ = {w₂ = w₁ - w₀}`!
  have hH1 : ∀ w0 w2 w3 : K,
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun I ↦ I.card = k),
        taylorCoeff4 g0 f I * ∏ r ∈ I, (![w0, w2 - w3, w2, w3] r) = 0 := by
    intro w0 w2 w3
    rcases hl₁ with rfl | rfl
    · have h := hhom 0 hS1 (linCombDir ![v5Of [0, 2], v5Of [0, 3], v5Of [1, 3]]
        ![-w2 / c₀, -w0 / c₀, (-w0 + w2 - w3) / c₀])
      have hv := hnegL_3 (-w2 / c₀) (-w0 / c₀) ((-w0 + w2 - w3) / c₀)
      rw [← h]; refine Finset.sum_congr rfl fun I _ ↦ ?_; congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      fin_cases r
      · change w0 = -(poleM _ _ _ 1 + f * poleN _ _ _ 1); rw [hv.2.1]; field_simp [hc₀]
      · change w2 - w3 = -(poleM _ _ _ 2 + f * poleN _ _ _ 2); rw [hv.2.2.1]; field_simp [hc₀]; ring
      · change w2 = -(poleM _ _ _ 3 + f * poleN _ _ _ 3); rw [hv.2.2.2.1]; field_simp [hc₀]
      · change w3 = -(poleM _ _ _ 4 + f * poleN _ _ _ 4); rw [hv.2.2.2.2]; field_simp [hc₀]; ring
    · have h := hhom 1 hS1 (linCombDir ![v5Of [0, 2], v5Of [0, 3], v5Of [1, 3]]
        ![-w2 / c₀, (-w0 - w2 + w3) / c₀, -w0 / c₀])
      have hv := hnegL_3 (-w2 / c₀) ((-w0 - w2 + w3) / c₀) (-w0 / c₀)
      rw [← h]; refine Finset.sum_congr rfl fun I _ ↦ ?_; congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      fin_cases r
      · change w0 = -(poleM _ _ _ 0 + f * poleN _ _ _ 0); rw [hv.1]; field_simp [hc₀]
      · change w2 - w3 = -(poleM _ _ _ 2 + f * poleN _ _ _ 2); rw [hv.2.2.1]; field_simp [hc₀]; ring
      · change w2 = -(poleM _ _ _ 3 + f * poleN _ _ _ 3); rw [hv.2.2.2.1]; field_simp [hc₀]
      · change w3 = -(poleM _ _ _ 4 + f * poleN _ _ _ 4); rw [hv.2.2.2.2]; field_simp [hc₀]; ring
  have hH2 : ∀ w0 w1 w3 : K,
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun I ↦ I.card = k),
        taylorCoeff4 g0 f I * ∏ r ∈ I, (![w0, w1, w1 - w0, w3] r) = 0 := by
    intro w0 w1 w3
    rcases hl₂ with rfl | rfl
    · have h := hhom 3 hS2 (linCombDir ![v5Of [0, 2], v5Of [0, 3], v5Of [1, 3]]
        ![(w0 - w1 - w3) / c₀, -w1 / c₀, -w0 / c₀])
      have hv := hnegL_3 ((w0 - w1 - w3) / c₀) (-w1 / c₀) (-w0 / c₀)
      rw [← h]; refine Finset.sum_congr rfl fun I _ ↦ ?_; congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      fin_cases r
      · change w0 = -(poleM _ _ _ 0 + f * poleN _ _ _ 0); rw [hv.1]; field_simp [hc₀]
      · change w1 = -(poleM _ _ _ 1 + f * poleN _ _ _ 1); rw [hv.2.1]; field_simp [hc₀]
      · change w1 - w0 = -(poleM _ _ _ 2 + f * poleN _ _ _ 2); rw [hv.2.2.1]; field_simp [hc₀]; ring
      · change w3 = -(poleM _ _ _ 4 + f * poleN _ _ _ 4); rw [hv.2.2.2.2]; field_simp [hc₀]; ring
    · have h := hhom 4 hS2 (linCombDir ![v5Of [0, 2], v5Of [0, 3], v5Of [1, 3]]
        ![-w3 / c₀, -w1 / c₀, -w0 / c₀])
      have hv := hnegL_3 (-w3 / c₀) (-w1 / c₀) (-w0 / c₀)
      rw [← h]; refine Finset.sum_congr rfl fun I _ ↦ ?_; congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      fin_cases r
      · change w0 = -(poleM _ _ _ 0 + f * poleN _ _ _ 0); rw [hv.1]; field_simp [hc₀]
      · change w1 = -(poleM _ _ _ 1 + f * poleN _ _ _ 1); rw [hv.2.1]; field_simp [hc₀]
      · change w1 - w0 = -(poleM _ _ _ 2 + f * poleN _ _ _ 2); rw [hv.2.2.1]; field_simp [hc₀]; ring
      · change w3 = -(poleM _ _ _ 3 + f * poleN _ _ _ 3); rw [hv.2.2.2.1]; field_simp [hc₀]
  -- Kill all 5 cases `k = 0, 1, 2, 3, 4` by explicit 0/1/2 evaluations!
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with hk0 | hk1 | hk2 | hk3 | hk4
  · have hfilt := filt_card_0_fin4_sa
    have h0 := hH1 0 0 0; rw [hk0, hfilt] at h0; simp at h0
    have hI0 : I₀ = ∅ := Finset.card_eq_zero.mp (by rw [hI₀_card, hk0])
    exact hI₀_ne (by rw [hI0]; exact h0)
  · have hfilt := filt_card_1_fin4_sa
    have ev1 : ∀ w0 w2 w3 : K, taylorCoeff4 g0 f {0} * w0 + taylorCoeff4 g0 f {1} * (w2 - w3) +
        taylorCoeff4 g0 f {2} * w2 + taylorCoeff4 g0 f {3} * w3 = 0 := fun w0 w2 w3 ↦ by
      have h := hH1 w0 w2 w3; rw [hk1, hfilt] at h
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton] at h
      simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have ev2 : ∀ w0 w1 w3 : K, taylorCoeff4 g0 f {0} * w0 + taylorCoeff4 g0 f {1} * w1 +
        taylorCoeff4 g0 f {2} * (w1 - w0) + taylorCoeff4 g0 f {3} * w3 = 0 := fun w0 w1 w3 ↦ by
      have h := hH2 w0 w1 w3; rw [hk1, hfilt] at h
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_singleton] at h
      simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hc0' : taylorCoeff4 g0 f {0} = 0 := by linear_combination ev1 1 0 0
    have hc3' : taylorCoeff4 g0 f {3} = 0 := by linear_combination ev2 0 0 1
    have hc2' : taylorCoeff4 g0 f {2} = 0 := by linear_combination ev1 0 1 1 - hc3'
    have hc1' : taylorCoeff4 g0 f {1} = 0 := by linear_combination ev1 0 1 0 - hc2'
    have hmem : I₀ ∈ ({({0} : Finset (Fin 4)), {1}, {2}, {3}} : Finset (Finset (Fin 4))) := by
      rw [← hfilt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hI₀_card, hk1]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hI₀_ne hc0'
    · exact hI₀_ne hc1'
    · exact hI₀_ne hc2'
    · exact hI₀_ne hc3'
  · have hfilt := filt_card_2_fin4_sa
    have ev1 : ∀ w0 w2 w3 : K,
        taylorCoeff4 g0 f {0, 1} * (w0 * (w2 - w3)) + taylorCoeff4 g0 f {0, 2} * (w0 * w2) +
        taylorCoeff4 g0 f {0, 3} * (w0 * w3) + taylorCoeff4 g0 f {1, 2} * ((w2 - w3) * w2) +
        taylorCoeff4 g0 f {1, 3} * ((w2 - w3) * w3) + taylorCoeff4 g0 f {2, 3} * (w2 * w3) = 0 := by
      intro w0 w2 w3
      have h := hH1 w0 w2 w3; rw [hk2, hfilt] at h
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at h
      simp only [Finset.prod_pair (show (0 : Fin 4) ≠ 1 by decide),
        Finset.prod_pair (show (0 : Fin 4) ≠ 2 by decide),
        Finset.prod_pair (show (0 : Fin 4) ≠ 3 by decide),
        Finset.prod_pair (show (1 : Fin 4) ≠ 2 by decide),
        Finset.prod_pair (show (1 : Fin 4) ≠ 3 by decide),
        Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have ev2 : ∀ w0 w1 w3 : K,
        taylorCoeff4 g0 f {0, 1} * (w0 * w1) + taylorCoeff4 g0 f {0, 2} * (w0 * (w1 - w0)) +
        taylorCoeff4 g0 f {0, 3} * (w0 * w3) + taylorCoeff4 g0 f {1, 2} * (w1 * (w1 - w0)) +
        taylorCoeff4 g0 f {1, 3} * (w1 * w3) + taylorCoeff4 g0 f {2, 3} * ((w1 - w0) * w3) = 0 := by
      intro w0 w1 w3
      have h := hH2 w0 w1 w3; rw [hk2, hfilt] at h
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at h
      simp only [Finset.prod_pair (show (0 : Fin 4) ≠ 1 by decide),
        Finset.prod_pair (show (0 : Fin 4) ≠ 2 by decide),
        Finset.prod_pair (show (0 : Fin 4) ≠ 3 by decide),
        Finset.prod_pair (show (1 : Fin 4) ≠ 2 by decide),
        Finset.prod_pair (show (1 : Fin 4) ≠ 3 by decide),
        Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hc01 : taylorCoeff4 g0 f {0, 1} = 0 := by linear_combination ev2 1 1 0
    have hc23 : taylorCoeff4 g0 f {2, 3} = 0 := by linear_combination ev1 0 1 1
    have hc12 : taylorCoeff4 g0 f {1, 2} = 0 := by linear_combination ev1 0 1 0
    have hc02 : taylorCoeff4 g0 f {0, 2} = 0 := by linear_combination ev1 1 1 0 - hc01 - hc12
    have hc03 : taylorCoeff4 g0 f {0, 3} = 0 := by linear_combination ev1 1 1 1 - hc02 - hc23
    have hc13 : taylorCoeff4 g0 f {1, 3} = 0 := by linear_combination ev2 1 1 1 - hc01 - hc03
    have hmem : I₀ ∈ ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} :
        Finset (Finset (Fin 4))) := by
      rw [← hfilt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hI₀_card, hk2]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hI₀_ne hc01
    · exact hI₀_ne hc02
    · exact hI₀_ne hc03
    · exact hI₀_ne hc12
    · exact hI₀_ne hc13
    · exact hI₀_ne hc23
  · have hfilt := filt_card_3_fin4_sa
    have ev1 : ∀ w0 w2 w3 : K,
        taylorCoeff4 g0 f {0, 1, 2} * (w0 * (w2 - w3) * w2) +
        taylorCoeff4 g0 f {0, 1, 3} * (w0 * (w2 - w3) * w3) +
        taylorCoeff4 g0 f {0, 2, 3} * (w0 * w2 * w3) +
        taylorCoeff4 g0 f {1, 2, 3} * ((w2 - w3) * w2 * w3) = 0 := by
      intro w0 w2 w3
      have h := hH1 w0 w2 w3; rw [hk3, hfilt] at h
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at h
      simp only [Finset.prod_insert (by simp : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.prod_insert (by simp : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
        Finset.prod_insert (by simp : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_insert (by simp : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_pair (show (1 : Fin 4) ≠ 2 by decide),
        Finset.prod_pair (show (1 : Fin 4) ≠ 3 by decide),
        Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have ev2 : ∀ w0 w1 w3 : K,
        taylorCoeff4 g0 f {0, 1, 2} * (w0 * w1 * (w1 - w0)) +
        taylorCoeff4 g0 f {0, 1, 3} * (w0 * w1 * w3) +
        taylorCoeff4 g0 f {0, 2, 3} * (w0 * (w1 - w0) * w3) +
        taylorCoeff4 g0 f {1, 2, 3} * (w1 * (w1 - w0) * w3) = 0 := by
      intro w0 w1 w3
      have h := hH2 w0 w1 w3; rw [hk3, hfilt] at h
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at h
      simp only [Finset.prod_insert (by simp : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.prod_insert (by simp : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
        Finset.prod_insert (by simp : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_insert (by simp : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.prod_pair (show (1 : Fin 4) ≠ 2 by decide),
        Finset.prod_pair (show (1 : Fin 4) ≠ 3 by decide),
        Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hc012 : taylorCoeff4 g0 f {0, 1, 2} = 0 := by linear_combination ev1 1 1 0
    have hc013 : taylorCoeff4 g0 f {0, 1, 3} = 0 := by linear_combination ev2 1 1 1
    have hc023 : taylorCoeff4 g0 f {0, 2, 3} = 0 := by linear_combination ev1 1 1 1
    have hc123 : taylorCoeff4 g0 f {1, 2, 3} = 0 := by
      have h2 : (2 : K) * taylorCoeff4 g0 f {1, 2, 3} = 0 := by linear_combination ev1 0 2 1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hmem : I₀ ∈ ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} :
        Finset (Finset (Fin 4))) := by
      rw [← hfilt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hI₀_card, hk3]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hI₀_ne hc012
    · exact hI₀_ne hc013
    · exact hI₀_ne hc023
    · exact hI₀_ne hc123
  · have hfilt := filt_card_4_fin4_sa
    have h := hH1 1 2 1; rw [hk4, hfilt] at h
    rw [Finset.sum_singleton, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have h2 : (2 : K) * taylorCoeff4 g0 f Finset.univ = 0 := by linear_combination h
    have hc4 : taylorCoeff4 g0 f Finset.univ = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hI0 : I₀ = Finset.univ := Finset.eq_univ_of_card I₀ (by rw [hI₀_card, hk4]; rfl)
    exact hI₀_ne (by rw [hI0]; exact hc4)

/-! ### 5. Unified `t = 0` Cramer `ex4` existence engine -/

/-- Any finite-row `ι × Fin n` matrix over a field `K` whose `mulVec` is injective admits an
`n × n` square submatrix with nonzero determinant (proved by Schur complement induction). -/
theorem exists_sq_submatrix_det_ne_zero_of_injective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} (M : Matrix ι (Fin n) K),
      (∀ v : Fin n → K, M.mulVec v = 0 → v = 0) →
      ∃ rows : Fin n → ι, (M.submatrix rows id).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, by simp⟩
  | n + 1, M, hinj => by
    classical
    -- Step 1: some row `i₀` has `M i₀ 0 ≠ 0`
    have hex0 : ∃ i₀ : ι, M i₀ 0 ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 := hinj (Pi.single (0 : Fin (n + 1)) (1 : K)) (by
        ext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · rw [Pi.single_eq_same, hall i, mul_one]
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h)
      exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h0 (0 : Fin (n + 1)))
    obtain ⟨i₀, hi₀⟩ := hex0
    -- Step 2: Schur complement `M'` eliminating column 0 using row `i₀`
    let M' : Matrix ι (Fin n) K := fun i j ↦ M i j.succ - (M i 0 / M i₀ 0) * M i₀ j.succ
    have hinj' : ∀ w : Fin n → K, M'.mulVec w = 0 → w = 0 := by
      intro w hw
      let v : Fin (n + 1) → K :=
        Fin.cons (-(∑ j : Fin n, M i₀ j.succ * w j) / M i₀ 0) w
      have hv0 : M.mulVec v = 0 := by
        ext i
        have hwi := congrFun hw i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_succ, v, Fin.cons_zero,
          Fin.cons_succ] at hwi ⊢
        simp only [M', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hwi
        have hrel : M i 0 * (-(∑ j : Fin n, M i₀ j.succ * w j) / M i₀ 0) =
            -(M i 0 / M i₀ 0) * (∑ j : Fin n, M i₀ j.succ * w j) := by
          field_simp [hi₀]
        rw [hrel]; linear_combination hwi
      have hv := hinj v hv0
      funext j
      simpa [v] using congrFun hv j.succ
    obtain ⟨rows', hdet'⟩ := exists_sq_submatrix_det_ne_zero_of_injective M' hinj'
    let rows : Fin (n + 1) → ι := Fin.cons i₀ rows'
    -- Factor `M.submatrix rows id = L * B` where `L` is unit lower-triangular and `B` has col 0 = `(M i₀ 0, 0, ...)`
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      fun a b ↦
        if a = 0 then (if b = 0 then 1 else 0)
        else if b = 0 then M (rows a) 0 / M i₀ 0
        else if a = b then 1 else 0
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      fun a b ↦
        if a = 0 then M i₀ b
        else if hb : b = 0 then 0
        else M' (rows a) (b.pred hb)
    have hLB : L * B = M.submatrix rows id := by
      ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · simp only [L, B, ↓reduceIte, one_mul, Fin.succ_ne_zero, zero_mul, Finset.sum_const_zero,
          add_zero, Matrix.submatrix_apply, id_eq, rows, Fin.cons_zero]
      · simp only [L, B, Fin.succ_ne_zero, ↓reduceIte]
        have hsum : ∑ x : Fin n, (if a'.succ = x.succ then (1 : K) else 0) *
            (if hb : b = 0 then 0 else M' (rows x.succ) (b.pred hb)) =
            if hb : b = 0 then 0 else M' (rows a'.succ) (b.pred hb) := by
          rw [Finset.sum_eq_single a']
          · simp
          · intro x _ hx
            have hne : a'.succ ≠ x.succ := fun h ↦ hx (Fin.succ_injective _ h).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · simp only [↓reduceDIte, add_zero, Matrix.submatrix_apply, id_eq]
          field_simp [hi₀]
        · simp only [Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ, M', Matrix.submatrix_apply, id_eq]
          ring
    have hLdet : L.det = 1 := by
      have htri : L.transpose.BlockTriangular id := by
        intro r c hlt
        change L c r = 0
        have hne : c ≠ r := ne_of_lt hlt
        by_cases hc : c = 0
        · have hr : r ≠ 0 := by intro hr; rw [hc, hr] at hlt; exact lt_irrefl 0 hlt
          simp [L, hc, hr]
        · have hr : r ≠ 0 := by intro hr; rw [hr] at hlt; exact not_lt_zero' hlt
          simp [L, hc, hr, hne]
      rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular htri]
      refine Finset.prod_eq_one fun a _ ↦ ?_
      change L a a = 1
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · simp [L]
      · simp [L, Fin.succ_ne_zero]
    have hBdet : B.det = M i₀ 0 * (M'.submatrix rows' id).det := by
      rw [Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp only [Fin.val_zero, pow_zero, one_mul, B, ↓reduceIte, Fin.succAbove_zero]
        congr 2
      · intro a _ ha
        simp [B, ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨rows, ?_⟩
    rw [← hLB, Matrix.det_mul, hLdet, one_mul, hBdet]
    exact mul_ne_zero hi₀ hdet'

/-- **Unified `t = 0` Cramer `ex4(j, ζ)` existence theorem:**
Given `j : Fin 5`, if for every `m₀ ≠ j` there exists a finite-row `Polynomial K`-matrix `M(T)`
with `n` columns such that:
1. `(M.map (Polynomial.eval 0)).mulVec` is injective (zero `t = 0` kernel!), AND
2. whenever `t ≠ 0` and `poleNLin Q x m₀` lies in `span {poleConsLin Q x (f + t) m | m ≠ j}`,
   there exists a nonzero `v : Fin n → K` with `(M.map (Polynomial.eval t)).mulVec v = 0`,
THEN there exists `bad : Finset K` such that for EVERY `ζ ∉ bad`, there exists `η` with
`∀ m ≠ j, poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ`! -/
theorem ex4_cofinite_of_aug_inj [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K) (j : Fin 5)
    (haug : ∀ m₀ : Fin 5, m₀ ≠ j →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (n : ℕ)
        (M : Matrix ι (Fin n) (Polynomial K)),
        (∀ v : Fin n → K, (M.map (Polynomial.eval 0)).mulVec v = 0 → v = 0) ∧
        (∀ (t : K), t ≠ 0 →
          (∃ c : Fin 5 → K, c j = 0 ∧
            ∀ S : Vertex 5, poleNLin Q x m₀ (Pi.single S (1 : K)) =
              ∑ m ∈ Finset.univ.erase j, c m * poleConsLin Q x (f + t) m (Pi.single S (1 : K))) →
          ∃ v : Fin n → K, v ≠ 0 ∧ (M.map (Polynomial.eval t)).mulVec v = 0)) :
    ∃ bad : Finset K, ∀ ζ : K, ζ ∉ bad →
      ∃ η : Vertex 5 → K, ∀ m : Fin 5, m ≠ j →
        poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  classical
  have hbad_m0 : ∀ m₀ : Fin 5, m₀ ≠ j →
      ∃ badm : Finset K, ∀ ζ : K, ζ ∉ badm → ζ ≠ f →
        ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ Finset.univ.erase j → c m = 0) ∧
          ∀ v : Vertex 5 → K, poleNLin Q x m₀ v =
            ∑ m ∈ Finset.univ.erase j, c m * poleConsLin Q x ζ m v := by
    intro m₀ hm₀
    obtain ⟨ι, hfin, hdec, n, M, hinj0, hvan⟩ := haug m₀ hm₀
    obtain ⟨rows, hdet0⟩ := exists_sq_submatrix_det_ne_zero_of_injective (M.map (Polynomial.eval 0)) hinj0
    set P : Polynomial K := (M.submatrix rows id).det
    have hP_eval : ∀ t : K, P.eval t = ((M.map (Polynomial.eval t)).submatrix rows id).det := fun t ↦ by
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      rfl
    have hP_ne : P ≠ 0 := fun h0 ↦ hdet0 (by rw [← hP_eval 0, h0, Polynomial.eval_zero])
    refine ⟨P.roots.toFinset.image (fun t ↦ f + t), fun ζ hζ hζf hc ↦ ?_⟩
    obtain ⟨c, hc_out, hceq⟩ := hc
    set t : K := ζ - f
    have htne : t ≠ 0 := sub_ne_zero.mpr hζf
    have hcj : c j = 0 := hc_out j (Finset.notMem_erase j _)
    obtain ⟨v, hvne, hMv⟩ := hvan t htne ⟨c, hcj, fun S ↦ by
      have hft : f + t = ζ := by dsimp only [t]; ring
      rw [hft]; exact hceq (Pi.single S (1 : K))⟩
    have hsub_v : ((M.map (Polynomial.eval t)).submatrix rows id).mulVec v = 0 := by
      ext k; exact congrFun hMv (rows k)
    have hdet_t : ((M.map (Polynomial.eval t)).submatrix rows id).det = 0 := by
      by_contra hdn
      have hadj := Matrix.adjugate_mul ((M.map (Polynomial.eval t)).submatrix rows id)
      have h1 : (((M.map (Polynomial.eval t)).submatrix rows id).det • v) = 0 := by
        have := congrArg (fun A ↦ A.mulVec v) hadj
        rw [← Matrix.mulVec_mulVec, hsub_v, Matrix.mulVec_zero] at this
        have hsm : ((((M.map (Polynomial.eval t)).submatrix rows id).det • (1 : Matrix (Fin n) (Fin n) K)).mulVec v) =
            ((M.map (Polynomial.eval t)).submatrix rows id).det • v := by
          ext k; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
        rw [hsm] at this; exact this.symm
      exact hvne (by
        funext k
        have hk := congrFun h1 k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
        exact (mul_eq_zero.mp hk).resolve_left hdn)
    have hroot : P.IsRoot t := by change P.eval t = 0; rw [hP_eval t]; exact hdet_t
    apply hζ
    exact Finset.mem_image.mpr ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hroot),
      by dsimp only [t]; ring⟩
  have hbad' : ∀ m₀ : Fin 5, ∃ badm : Finset K,
      m₀ ≠ j → ∀ ζ : K, ζ ∉ badm → ζ ≠ f →
        ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ Finset.univ.erase j → c m = 0) ∧
          ∀ v : Vertex 5 → K, poleNLin Q x m₀ v =
            ∑ m ∈ Finset.univ.erase j, c m * poleConsLin Q x ζ m v := by
    intro m₀
    by_cases hm₀ : m₀ = j
    · exact ⟨∅, fun h ↦ absurd hm₀ h⟩
    · obtain ⟨badm, hbm⟩ := hbad_m0 m₀ hm₀
      exact ⟨badm, fun _ ↦ hbm⟩
  choose badm hbadm using hbad'
  refine ⟨insert f (Finset.univ.biUnion badm), fun ζ hζ ↦ ?_⟩
  have hζf : ζ ≠ f := fun h ↦ hζ (by rw [h]; exact Finset.mem_insert_self _ _)
  have hnot : ∀ m₀ ∈ Finset.univ.erase j,
      ¬ ∃ c : Fin 5 → K, (∀ m, m ∉ Finset.univ.erase j → c m = 0) ∧
        ∀ v : Vertex 5 → K, poleNLin Q x m₀ v =
          ∑ m ∈ Finset.univ.erase j, c m * poleConsLin Q x ζ m v := by
    intro m₀ hm₀
    have hne : m₀ ≠ j := (Finset.mem_erase.mp hm₀).1
    exact hbadm m₀ hne ζ (fun hmem ↦ hζ (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨m₀, Finset.mem_univ _, hmem⟩))) hζf
  obtain ⟨η, hηC, hηL⟩ := exists_ker_and_ne_zero (Finset.univ.erase j) (Finset.univ.erase j)
    (fun m ↦ poleConsLin Q x ζ m) (fun m ↦ poleNLin Q x m) hnot
  refine ⟨η, fun m hm ↦ ?_⟩
  have hmem : m ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩
  have hNm : poleN Q x η m ≠ 0 := hηL m hmem
  refine ⟨hNm, ?_⟩
  rw [poleLim_eq, div_eq_iff hNm]
  have hCm := hηC m hmem
  simp only [poleConsLin_apply] at hCm
  linear_combination -hCm

/-- Convenience helper: evaluate `poleNLin Q x m` and `poleConsLin Q x (f + t) m` on `Pi.single S 1`. -/
theorem poleNLin_single_eq (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5) (S : Vertex 5) :
    poleNLin Q x m (Pi.single S (1 : K)) =
      if S m = false ∧ Cube.weight S < 4 then
        eval (poleZ x) (pderiv (Fin.removeNth m S) (pderiv top4V Q))
      else 0 :=
  poleN_single_sa Q x m S

private theorem sum_univ_succAbove_eq_erase_sa (j : Fin 5) (g : Fin 5 → K) :
    ∑ r : Fin 4, g (j.succAbove r) = ∑ m ∈ Finset.univ.erase j, g m := by
  have h1 := Fin.sum_univ_succAbove g j
  have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ j)
  linear_combination h1.symm - h2

theorem poleConsLin_single_add (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f t : K)
    (m : Fin 5) (S : Vertex 5) :
    poleConsLin Q x (f + t) m (Pi.single S (1 : K)) =
      poleCoefV5 Q x f m S + t * poleNLin Q x m (Pi.single S (1 : K)) := by
  change poleM Q x (Pi.single S (1 : K)) m + (f + t) * poleN Q x (Pi.single S (1 : K)) m =
    poleCoefV5 Q x f m S + t * poleN Q x (Pi.single S (1 : K)) m
  have hf := poleCons_single Q x f m S
  linear_combination hf

/-- The `10 × 5` weight-2 matrix `MG(G)` acting on `Fin 5 → K`: row `S₂` (with `weight S₂ = 2`),
column `m` has entry `poleCoefV5 Q x f m S₂`. -/
def Indep4MG (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : K) (j : Fin 5) : Prop :=
  ∀ v : Fin 5 → K, v j = 0 →
    (∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * v m = 0) →
    v = 0

private theorem fin3_mk0_sa (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
private theorem fin3_mk1_sa (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
private theorem fin3_mk2_sa (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
private theorem fin4_mk0_sa (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
private theorem fin4_mk1_sa (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
private theorem fin4_mk2_sa (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
private theorem fin5_mk0_sa (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
private theorem fin5_mk1_sa (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
private theorem fin5_mk2_sa (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
private theorem nat_ne_43_sa : (4 : ℕ) ≠ 3 := by decide
private theorem nat_ne_32_sa : (3 : ℕ) ≠ 2 := by decide

/-- **Instant `ex4(j, ζ)` from `Indep4MG Q x f j`:** ZERO dependence on `(D₂, δ, D₁, a)`! -/
theorem ex4_of_indep4_MG [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (j : Fin 5) (hind : Indep4MG Q x f j) :
    ∃ bad : Finset K, ∀ ζ : K, ζ ∉ bad →
      ∃ η : Vertex 5 → K, ∀ m : Fin 5, m ≠ j →
        poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  classical
  refine ex4_cofinite_of_aug_inj x f j fun m₀ hm₀ ↦ ?_
  -- Rows: `Option Vertex 5` (`none` = bot row, `some S` = wt-2 row for `weight S = 2`, else 0)
  -- Columns: `Fin 5` (`0..3` = `j.succAbove r` for `w r = t * c (j.succAbove r)`, `4` = `-1` for RHS)
  let M : Matrix (Option (Vertex 5)) (Fin 5) (Polynomial K) := fun row col ↦
    match row with
    | none =>
      1
    | some S =>
      if Cube.weight S = 2 then
        if h : col.val < 4 then
          Polynomial.C (poleCoefV5 Q x f (j.succAbove ⟨col.val, h⟩) S) +
            Polynomial.C (poleNLin Q x (j.succAbove ⟨col.val, h⟩) (Pi.single S (1 : K))) * Polynomial.X
        else
          Polynomial.C (poleNLin Q x m₀ (Pi.single S (1 : K))) * Polynomial.X
      else 0
  refine ⟨Option (Vertex 5), inferInstance, inferInstance, 5, M, ?_, ?_⟩
  · -- Injectivity at `t = 0`:
    intro v hv
    let u : Fin 5 → K := fun m ↦ ∑ r : Fin 4, if j.succAbove r = m then v r.castSucc else 0
    have huj : u j = 0 := Finset.sum_eq_zero fun r _ ↦ if_neg (Fin.succAbove_ne j r)
    have hu_succ : ∀ r : Fin 4, u (j.succAbove r) = v r.castSucc := fun r ↦ by
      dsimp only [u]
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'; exact if_neg fun h ↦ hr' (Fin.succAbove_right_injective h)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hbot : (∑ r : Fin 4, v r.castSucc) + v 4 = 0 := by
      have h0 := congrFun hv none
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M,
        Polynomial.eval_one, one_mul] at h0
      rw [Fin.sum_univ_castSucc] at h0
      exact h0
    have hw2 : ∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * u m = 0 := by
      intro S₂ hS₂
      have h0 := congrFun hv (some S₂)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, hS₂, ↓reduceIte] at h0
      rw [Fin.sum_univ_castSucc] at h0
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_zero, add_zero, Fin.val_last, lt_irrefl, zero_mul] at h0
      have hsum_eq : ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * u m =
          ∑ r : Fin 4, poleCoefV5 Q x f (j.succAbove r) S₂ * v r.castSucc := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), huj, mul_zero, zero_add,
          ← sum_univ_succAbove_eq_erase_sa]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [hu_succ r]
      rw [hsum_eq]; exact h0
    have hu0 : u = 0 := hind u huj hw2
    have hv_lt4 : ∀ r : Fin 4, v r.castSucc = 0 := fun r ↦ by
      rw [← hu_succ r, hu0]; rfl
    have hv4 : v 4 = 0 := by
      simp only [hv_lt4, Finset.sum_const_zero, zero_add] at hbot; exact hbot
    funext k
    refine Fin.lastCases hv4 hv_lt4 k
  · -- Kernel vector at `t ≠ 0` when `poleNLin m₀ ∈ span`:
    rintro t ht ⟨c, hcj, hceq⟩
    let v : Fin 5 → K := fun k ↦ if h : k.val < 4 then t * c (j.succAbove ⟨k.val, h⟩) else -1
    refine ⟨v, fun hv0 ↦ by simpa [v] using congrFun hv0 4, ?_⟩
    ext row
    cases row with
    | none =>
      have hbot := hceq (v5Of [])
      have hN_bot : ∀ m : Fin 5, poleNLin Q x m (Pi.single (v5Of []) (1 : K)) =
          eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
        rw [poleNLin_single_eq, if_pos ⟨v5Of_nil_false_sa m, wt_v5Of_nil_sa⟩, rem_v5Of_nil_sa m]
      have hC_bot : ∀ m : Fin 5, poleConsLin Q x (f + t) m (Pi.single (v5Of []) (1 : K)) =
          t * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
        rw [poleConsLin_single_add, hN_bot m,
          poleCoefV5_eq_of_false Q x f m (v5Of []) bot4V (v5Of_nil_false_sa m) wt_v5Of_nil_sa (rem_v5Of_nil_sa m)]
        unfold poleCoef; rw [hEb]; ring
      rw [hN_bot m₀] at hbot
      simp_rw [hC_bot] at hbot
      have hsum_c : ∑ r : Fin 4, t * c (j.succAbove r) = 1 := by
        have h1 : (∑ m ∈ Finset.univ.erase j, t * c m) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
            1 * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
          rw [one_mul, Finset.sum_mul]; (conv_rhs => rw [hbot])
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        have h2 := mul_right_cancel₀ halp h1
        rw [← sum_univ_succAbove_eq_erase_sa] at h2
        exact h2
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M,
        Polynomial.eval_one, one_mul]
      rw [Fin.sum_univ_castSucc]
      simp only [v, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_irrefl]
      linear_combination hsum_c
    | some S =>
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M]
      by_cases hS : Cube.weight S = 2
      · simp only [hS, ↓reduceIte]
        have hEq := hceq S
        have hmul := congrArg (t * ·) hEq
        rw [Finset.mul_sum, ← sum_univ_succAbove_eq_erase_sa] at hmul
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Fin.val_last, lt_irrefl, v]
        have hterm : ∀ r : Fin 4,
            (poleCoefV5 Q x f (j.succAbove r) S +
              poleNLin Q x (j.succAbove r) (Pi.single S (1 : K)) * t) *
              (t * c (j.succAbove r)) =
            t * (c (j.succAbove r) * poleConsLin Q x (f + t) (j.succAbove r) (Pi.single S (1 : K))) := fun r ↦ by
          rw [poleConsLin_single_add]; ring
        simp_rw [hterm]
        rw [← hmul]; ring
      · simp [hS]

/-- Helper: `poleCoefV5 Q x f m S = 0` for all `weight S = 3` from `hE3`. -/
private theorem poleCoefV5_wt3_eq_zero {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {f : K}
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (m : Fin 5) (S : Vertex 5) (hS : Cube.weight S = 3) :
    poleCoefV5 Q x f m S = 0 := by
  unfold poleCoefV5
  split_ifs with h
  · have hw : Cube.weight (Fin.removeNth m S) = 3 := by
      have : ∀ (m : Fin 5) (S : Vertex 5), Cube.weight S = 3 → S m = false →
          Cube.weight (Fin.removeNth m S) = 3 := by decide
      exact this m S hS h.1
    have hlag : ∃ r : Fin 4, Fin.removeNth m S = lagW3 r := by
      have : ∀ v : Vertex 4, Cube.weight v = 3 → ∃ r : Fin 4, v = lagW3 r := by decide
      exact this _ hw
    obtain ⟨r, hr⟩ := hlag
    rw [hr]; unfold poleCoef; rw [hE3 r]; ring
  · rfl

/-- **Instant `ex4(j, ζ)` from `[MG ; Ma ; bot]` inconsistency at `t = 0`:**
handles all 6 special `(pair, r₀)` cases when `a r₀ ≠ 0` with ZERO dependence on `(D₂, δ, D₁)`! -/
theorem ex4_of_w3_inconsistent [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE3 : ∀ r : Fin 4, eval (poleZ x) (pderiv (lagW3 r) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (lagW3 r) (pderiv top4V Q)))
    (j : Fin 5)
    (hinc : ∀ m₀ : Fin 5, m₀ ≠ j → ∀ (w : Fin 5 → K) (s : K),
      w j = 0 →
      (∑ m : Fin 5, w m) + s = 0 →
      (∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * w m = 0) →
      (∀ S₃ : Vertex 5, Cube.weight S₃ = 3 →
        (∑ m : Fin 5, poleNLin Q x m (Pi.single S₃ (1 : K)) * w m) +
          poleNLin Q x m₀ (Pi.single S₃ (1 : K)) * s = 0) →
      w = 0 ∧ s = 0) :
    ∃ bad : Finset K, ∀ ζ : K, ζ ∉ bad →
      ∃ η : Vertex 5 → K, ∀ m : Fin 5, m ≠ j →
        poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  classical
  refine ex4_cofinite_of_aug_inj x f j fun m₀ hm₀ ↦ ?_
  let M : Matrix (Option (Vertex 5)) (Fin 5) (Polynomial K) := fun row col ↦
    match row with
    | none => 1
    | some S =>
      if Cube.weight S = 2 then
        if h : col.val < 4 then
          Polynomial.C (poleCoefV5 Q x f (j.succAbove ⟨col.val, h⟩) S) +
            Polynomial.C (poleNLin Q x (j.succAbove ⟨col.val, h⟩) (Pi.single S (1 : K))) * Polynomial.X
        else
          Polynomial.C (poleNLin Q x m₀ (Pi.single S (1 : K))) * Polynomial.X
      else if Cube.weight S = 3 then
        if h : col.val < 4 then
          Polynomial.C (poleNLin Q x (j.succAbove ⟨col.val, h⟩) (Pi.single S (1 : K)))
        else
          Polynomial.C (poleNLin Q x m₀ (Pi.single S (1 : K)))
      else 0
  refine ⟨Option (Vertex 5), inferInstance, inferInstance, 5, M, ?_, ?_⟩
  · intro v hv
    let u : Fin 5 → K := fun m ↦ ∑ r : Fin 4, if j.succAbove r = m then v r.castSucc else 0
    have huj : u j = 0 := Finset.sum_eq_zero fun r _ ↦ if_neg (Fin.succAbove_ne j r)
    have hu_succ : ∀ r : Fin 4, u (j.succAbove r) = v r.castSucc := fun r ↦ by
      dsimp only [u]
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'; exact if_neg fun h ↦ hr' (Fin.succAbove_right_injective h)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hbot : (∑ m : Fin 5, u m) + v 4 = 0 := by
      have h0 := congrFun hv none
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M,
        Polynomial.eval_one, one_mul] at h0
      rw [Fin.sum_univ_castSucc] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), huj, zero_add,
        ← sum_univ_succAbove_eq_erase_sa]
      simp_rw [hu_succ]; exact h0
    have hw2 : ∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * u m = 0 := by
      intro S₂ hS₂
      have h0 := congrFun hv (some S₂)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, hS₂, ↓reduceIte] at h0
      rw [Fin.sum_univ_castSucc] at h0
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_zero, add_zero, Fin.val_last, lt_irrefl, zero_mul] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), huj, mul_zero, zero_add,
        ← sum_univ_succAbove_eq_erase_sa]
      simp_rw [hu_succ]; exact h0
    have hw3 : ∀ S₃ : Vertex 5, Cube.weight S₃ = 3 →
        (∑ m : Fin 5, poleNLin Q x m (Pi.single S₃ (1 : K)) * u m) +
          poleNLin Q x m₀ (Pi.single S₃ (1 : K)) * v 4 = 0 := by
      intro S₃ hS₃
      have h0 := congrFun hv (some S₃)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, hS₃,
        nat_ne_32_sa, ↓reduceIte] at h0
      rw [Fin.sum_univ_castSucc] at h0
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Polynomial.eval_C, Fin.val_last, lt_irrefl] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), huj, mul_zero, zero_add,
        ← sum_univ_succAbove_eq_erase_sa]
      simp_rw [hu_succ]; exact h0
    obtain ⟨hu0, hv4⟩ := hinc m₀ hm₀ u (v 4) huj hbot hw2 hw3
    funext k
    refine Fin.lastCases hv4 (fun r ↦ by rw [← hu_succ r, hu0]; rfl) k
  · rintro t ht ⟨c, hcj, hceq⟩
    let v : Fin 5 → K := fun k ↦ if h : k.val < 4 then t * c (j.succAbove ⟨k.val, h⟩) else -1
    refine ⟨v, fun hv0 ↦ by simpa [v] using congrFun hv0 4, ?_⟩
    ext row
    cases row with
    | none =>
      have hbot := hceq (v5Of [])
      have hN_bot : ∀ m : Fin 5, poleNLin Q x m (Pi.single (v5Of []) (1 : K)) =
          eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
        rw [poleNLin_single_eq, if_pos ⟨v5Of_nil_false_sa m, wt_v5Of_nil_sa⟩, rem_v5Of_nil_sa m]
      have hC_bot : ∀ m : Fin 5, poleConsLin Q x (f + t) m (Pi.single (v5Of []) (1 : K)) =
          t * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
        rw [poleConsLin_single_add, hN_bot m,
          poleCoefV5_eq_of_false Q x f m (v5Of []) bot4V (v5Of_nil_false_sa m) wt_v5Of_nil_sa (rem_v5Of_nil_sa m)]
        unfold poleCoef; rw [hEb]; ring
      rw [hN_bot m₀] at hbot; simp_rw [hC_bot] at hbot
      have hsum_c : ∑ r : Fin 4, t * c (j.succAbove r) = 1 := by
        have h1 : (∑ m ∈ Finset.univ.erase j, t * c m) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
            1 * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
          rw [one_mul, Finset.sum_mul]; (conv_rhs => rw [hbot]); refine Finset.sum_congr rfl fun m _ ↦ by ring
        have h2 := mul_right_cancel₀ halp h1
        rw [← sum_univ_succAbove_eq_erase_sa] at h2; exact h2
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M,
        Polynomial.eval_one, one_mul]
      rw [Fin.sum_univ_castSucc]; simp only [v, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_irrefl]
      linear_combination hsum_c
    | some S =>
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M]
      by_cases hS2 : Cube.weight S = 2
      · simp only [hS2, ↓reduceIte]
        have hEq := hceq S
        have hmul := congrArg (t * ·) hEq
        rw [Finset.mul_sum, ← sum_univ_succAbove_eq_erase_sa] at hmul
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Fin.val_last, lt_irrefl, v]
        have hterm : ∀ r : Fin 4,
            (poleCoefV5 Q x f (j.succAbove r) S +
              poleNLin Q x (j.succAbove r) (Pi.single S (1 : K)) * t) *
              (t * c (j.succAbove r)) =
            t * (c (j.succAbove r) * poleConsLin Q x (f + t) (j.succAbove r) (Pi.single S (1 : K))) := fun r ↦ by
          rw [poleConsLin_single_add]; ring
        simp_rw [hterm]; rw [← hmul]; ring
      · by_cases hS3 : Cube.weight S = 3
        · simp only [hS3, nat_ne_32_sa, ↓reduceIte]
          have hEq := hceq S
          rw [← sum_univ_succAbove_eq_erase_sa] at hEq
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Polynomial.eval_C, Fin.val_last, lt_irrefl, v]
          have hterm : ∀ r : Fin 4,
              poleNLin Q x (j.succAbove r) (Pi.single S (1 : K)) * (t * c (j.succAbove r)) =
              c (j.succAbove r) * poleConsLin Q x (f + t) (j.succAbove r) (Pi.single S (1 : K)) := fun r ↦ by
            rw [poleConsLin_single_add, poleCoefV5_wt3_eq_zero hE3 _ S hS3, zero_add]; ring
          simp_rw [hterm]; rw [← hEq]; ring
        · simp only [hS2, hS3, ↓reduceIte, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero]

/-- **Rank-3 zero-sum kernel `ex4(j, ζ)` engine:**
Suppose `S₃ : Fin 3 → Fin 5` (`∀ a, S₃ a ≠ j`) spans the 3D column space of `MG|_{≠ j}`,
`m₄ ≠ j` is the 4th index (`∀ a, S₃ a ≠ m₄`), and `v_j : Fin 5 → K` satisfies:
- `v_j j = 0`, `v_j m₄ ≠ 0`, `∑ m, v_j m = 0`,
- `∀ S₂, wt S₂ = 2 → ∑ m, MG(S₂, m) * v_j m = 0`,
- `S₃` is linearly independent in `MG`, AND
- `M_N * v_j ∈ colSpan(M_f|_{S₃}) → M_N * v_j = 0`.
Then `ex4(j, ζ)` holds COFINITELY for EVERY `(D₂, δ, D₁, a)`! -/
theorem ex4_of_rank3_zeroSumKer [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (f : K)
    (halp : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (j m₄ : Fin 5) (hm₄j : m₄ ≠ j) (S₃ : Fin 3 → Fin 5)
    (hS₃_inj : Function.Injective S₃) (hS₃_nej : ∀ a : Fin 3, S₃ a ≠ j)
    (hS₃_nem₄ : ∀ a : Fin 3, S₃ a ≠ m₄)
    (v_j : Fin 5 → K) (hvj_j : v_j j = 0) (hvj_m₄ : v_j m₄ ≠ 0)
    (hvj_sum : ∑ m : Fin 5, v_j m = 0)
    (hvj_MG : ∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → ∑ m : Fin 5, poleCoefV5 Q x f m S₂ * v_j m = 0)
    (hS₃_ind : ∀ u : Fin 3 → K,
      (∀ S₂ : Vertex 5, Cube.weight S₂ = 2 → ∑ a : Fin 3, poleCoefV5 Q x f (S₃ a) S₂ * u a = 0) →
      u = 0)
    (hno2c : (∀ S : Vertex 5, ∑ m : Fin 5, poleCoefV5 Q x f m S * v_j m = 0) →
      ∀ u : Fin 3 → K,
        (∀ S : Vertex 5, ∑ m : Fin 5, poleNLin Q x m (Pi.single S (1 : K)) * v_j m =
          ∑ a : Fin 3, poleCoefV5 Q x f (S₃ a) S * u a) →
        ∀ S : Vertex 5, ∑ m : Fin 5, poleNLin Q x m (Pi.single S (1 : K)) * v_j m = 0) :
    ∃ bad : Finset K, ∀ ζ : K, ζ ∉ bad →
      ∃ η : Vertex 5 → K, ∀ m : Fin 5, m ≠ j →
        poleN Q x η m ≠ 0 ∧ poleLim Q x η m = ζ := by
  classical
  -- Every `m ≠ j` is either `m₄` or `S₃ a` for a unique `a : Fin 3`!
  have hcover : (Finset.univ.erase j) = insert m₄ (Finset.univ.image S₃) := by
    have hsub : insert m₄ (Finset.univ.image S₃) ⊆ Finset.univ.erase j := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases hm with rfl | ⟨a, rfl⟩
      · exact hm₄j
      · exact hS₃_nej a
    have hnotmem : m₄ ∉ Finset.univ.image S₃ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hS₃_nem₄
    have hcard : (insert m₄ (Finset.univ.image S₃)).card = (Finset.univ.erase j).card := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hS₃_inj,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm
  -- Helper: decompose any `c` (with `c j = 0`) as `c = α • v_j + c̃` with `c̃` supported on `S₃`!
  have hdecomp : ∀ c : Fin 5 → K, c j = 0 →
      ∃ (α : K) (ct : Fin 3 → K),
        (∀ m : Fin 5, c m = α * v_j m + ∑ a : Fin 3, if m = S₃ a then ct a else 0) ∧
        (∑ m ∈ Finset.univ.erase j, c m = ∑ a : Fin 3, ct a) ∧
        (∀ (g : Fin 5 → K),
          ∑ m ∈ Finset.univ.erase j, c m * g m =
            α * (∑ m : Fin 5, g m * v_j m) + ∑ a : Fin 3, ct a * g (S₃ a)) := by
    intro c hcj
    set α : K := c m₄ / v_j m₄
    set ct : Fin 3 → K := fun a ↦ c (S₃ a) - α * v_j (S₃ a)
    have hce : ∀ m : Fin 5, c m = α * v_j m + ∑ a : Fin 3, if m = S₃ a then ct a else 0 := by
      intro m
      by_cases hmj : m = j
      · subst hmj; rw [hcj, hvj_j, mul_zero, zero_add]
        exact (Finset.sum_eq_zero fun a _ ↦ if_neg (hS₃_nej a).symm).symm
      · have hmem : m ∈ insert m₄ (Finset.univ.image S₃) := by
          rw [← hcover]; exact Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ _⟩
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with rfl | ⟨a₀, rfl⟩
        · rw [Finset.sum_eq_zero fun a _ ↦ if_neg (hS₃_nem₄ a).symm, add_zero]
          dsimp only [α]; field_simp [hvj_m₄]
        · rw [Finset.sum_eq_single a₀]
          · simp only [↓reduceIte, ct]; ring
          · intro a _ ha; exact if_neg fun heq ↦ ha (hS₃_inj heq.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_g : ∀ g : Fin 5 → K,
        ∑ m ∈ Finset.univ.erase j, c m * g m =
          α * (∑ m : Fin 5, g m * v_j m) + ∑ a : Fin 3, ct a * g (S₃ a) := by
      intro g
      have h1 : ∑ m ∈ Finset.univ.erase j, c m * g m = ∑ m : Fin 5, c m * g m := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hcj, zero_mul, zero_add]
      rw [h1]
      simp_rw [hce, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single (S₃ a)]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨α, ct, hce, ?_, hsum_g⟩
    have h := hsum_g (fun _ ↦ 1)
    simp only [mul_one, one_mul, hvj_sum, mul_zero, zero_add] at h
    exact h
  -- Now split into our 3 exhaustive cases: (1) M_f * v_j ≠ 0, (2a) M_f * v_j = 0 ∧ M_N * v_j ≠ 0, (2b) both = 0!
  by_cases hMf : ∃ S₁ : Vertex 5, ∑ m : Fin 5, poleCoefV5 Q x f m S₁ * v_j m ≠ 0
  · -- Case 1: `M_f * v_j ≠ 0` → `n = 5` (`Fin 3` for `w̃ = t * ct`, col `3` for `β = t * α`, col `4` for `-1`)
    obtain ⟨S₁, hS₁⟩ := hMf
    refine ex4_cofinite_of_aug_inj x f j fun m₀ hm₀ ↦ ?_
    let M : Matrix (Option (Vertex 5)) (Fin 5) (Polynomial K) := fun row col ↦
      match row with
      | none =>
        if col.val < 3 then 1 else if col.val = 3 then 0 else 1
      | some S =>
        if h : col.val < 3 then
          Polynomial.C (poleCoefV5 Q x f (S₃ ⟨col.val, h⟩) S) +
            Polynomial.C (poleNLin Q x (S₃ ⟨col.val, h⟩) (Pi.single S (1 : K))) * Polynomial.X
        else if col.val = 3 then
          Polynomial.C (∑ m : Fin 5, poleCoefV5 Q x f m S * v_j m) +
            Polynomial.C (∑ m : Fin 5, poleNLin Q x m (Pi.single S (1 : K)) * v_j m) * Polynomial.X
        else
          Polynomial.C (poleNLin Q x m₀ (Pi.single S (1 : K))) * Polynomial.X
    refine ⟨Option (Vertex 5), inferInstance, inferInstance, 5, M, ?_, ?_⟩
    · intro v hv
      -- On wt-2 rows, col 3 vanishes at t=0 by `hvj_MG`! So `S₃` gives `v 0 = v 1 = v 2 = 0`!
      have hv012 : (fun a : Fin 3 ↦ v ⟨a.val, by omega⟩) = 0 := by
        refine hS₃_ind _ fun S₂ hS₂ ↦ ?_
        have h0 := congrFun hv (some S₂)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
          show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_sa, ↓reduceDIte, ↓reduceIte,
          fin3_mk0_sa, fin3_mk1_sa, fin3_mk2_sa, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero,
          hvj_MG S₂ hS₂, zero_mul] at h0
        rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin5_mk0_sa, fin5_mk1_sa, fin5_mk2_sa]
        have hmg := hvj_MG S₂ hS₂; rw [Fin.sum_univ_five] at hmg
        linear_combination h0 - v 3 * hmg
      have hv0 : v 0 = 0 := congrFun hv012 0
      have hv1 : v 1 = 0 := congrFun hv012 1
      have hv2 : v 2 = 0 := congrFun hv012 2
      have hv3 : v 3 = 0 := by
        have h0 := congrFun hv (some S₁)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
          show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_sa, ↓reduceDIte, ↓reduceIte,
          fin3_mk0_sa, fin3_mk1_sa, fin3_mk2_sa, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero,
          hv0, hv1, hv2, zero_mul] at h0
        have hS₁' := hS₁; rw [Fin.sum_univ_five] at hS₁'
        exact (mul_eq_zero.mp (by linear_combination h0)).resolve_left hS₁'
      have hv4 : v 4 = 0 := by
        have h0 := congrFun hv none
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
          show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_sa, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_zero,
          hv0, hv1, hv2, hv3, zero_mul, mul_zero, add_zero, zero_add, one_mul] at h0
        exact h0
      funext k; fin_cases k <;> assumption
    · rintro t ht ⟨c, hcj, hceq⟩
      obtain ⟨α, ct, _, hsum_ct, hsum_g⟩ := hdecomp c hcj
      let v : Fin 5 → K := ![t * ct 0, t * ct 1, t * ct 2, t * α, -1]
      refine ⟨v, fun hv0 ↦ by simpa [v] using congrFun hv0 4, ?_⟩
      ext row
      cases row with
      | none =>
        have hbot := hceq (v5Of [])
        have hN_bot : ∀ m : Fin 5, poleNLin Q x m (Pi.single (v5Of []) (1 : K)) =
            eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
          rw [poleNLin_single_eq, if_pos ⟨v5Of_nil_false_sa m, wt_v5Of_nil_sa⟩, rem_v5Of_nil_sa m]
        have hC_bot : ∀ m : Fin 5, poleConsLin Q x (f + t) m (Pi.single (v5Of []) (1 : K)) =
            t * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
          rw [poleConsLin_single_add, hN_bot m,
            poleCoefV5_eq_of_false Q x f m (v5Of []) bot4V (v5Of_nil_false_sa m) wt_v5Of_nil_sa (rem_v5Of_nil_sa m)]
          unfold poleCoef; rw [hEb]; ring
        rw [hN_bot m₀] at hbot; simp_rw [hC_bot] at hbot
        have hsum1 : t * ∑ a : Fin 3, ct a = 1 := by
          rw [← hsum_ct, Finset.mul_sum]
          have h1 : (∑ m ∈ Finset.univ.erase j, t * c m) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
              1 * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
            rw [one_mul, Finset.sum_mul]; (conv_rhs => rw [hbot]); refine Finset.sum_congr rfl fun m _ ↦ by ring
          exact mul_right_cancel₀ halp h1
        rw [Fin.sum_univ_three] at hsum1
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
          show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_sa, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_zero, v,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination hsum1
      | some S =>
        have hEq := hceq S
        rw [hsum_g (fun m ↦ poleConsLin Q x (f + t) m (Pi.single S (1 : K)))] at hEq
        have hmul := congrArg (t * ·) hEq
        simp_rw [poleConsLin_single_add] at hmul
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
          show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_sa, ↓reduceDIte, ↓reduceIte,
          fin3_mk0_sa, fin3_mk1_sa, fin3_mk2_sa, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, v,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [Fin.sum_univ_three] at hmul
        have hvj_split : ∑ m : Fin 5, (poleCoefV5 Q x f m S + t * poleNLin Q x m (Pi.single S (1 : K))) * v_j m =
            (∑ m : Fin 5, poleCoefV5 Q x f m S * v_j m) +
              t * (∑ m : Fin 5, poleNLin Q x m (Pi.single S (1 : K)) * v_j m) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hvj_split] at hmul
        simp only [Fin.sum_univ_five] at hmul
        linear_combination -hmul
  · push Not at hMf
    by_cases hMN : ∃ S₁ : Vertex 5, ∑ m : Fin 5, poleNLin Q x m (Pi.single S₁ (1 : K)) * v_j m ≠ 0
    · -- Case 2a: `M_f * v_j = 0` AND `M_N * v_j ≠ 0` (so by `hno2c`, `M_N * v_j ∉ colSpan(M_f|_{S₃})`!)
      obtain ⟨S₁, hS₁⟩ := hMN
      refine ex4_cofinite_of_aug_inj x f j fun m₀ hm₀ ↦ ?_
      let M : Matrix (Option (Vertex 5)) (Fin 5) (Polynomial K) := fun row col ↦
        match row with
        | none =>
          if col.val < 3 then 1 else if col.val = 3 then 0 else 1
        | some S =>
          if h : col.val < 3 then
            Polynomial.C (poleCoefV5 Q x f (S₃ ⟨col.val, h⟩) S) +
              Polynomial.C (poleNLin Q x (S₃ ⟨col.val, h⟩) (Pi.single S (1 : K))) * Polynomial.X
          else if col.val = 3 then
            Polynomial.C (∑ m : Fin 5, poleNLin Q x m (Pi.single S (1 : K)) * v_j m)
          else
            Polynomial.C (poleNLin Q x m₀ (Pi.single S (1 : K))) * Polynomial.X
      refine ⟨Option (Vertex 5), inferInstance, inferInstance, 5, M, ?_, ?_⟩
      · intro v hv
        have hv3 : v 3 = 0 := by
          by_contra h3ne
          let u : Fin 3 → K := fun a ↦ -(v ⟨a.val, by omega⟩) / v 3
          have hmem : ∀ S : Vertex 5, ∑ m : Fin 5, poleNLin Q x m (Pi.single S (1 : K)) * v_j m =
              ∑ a : Fin 3, poleCoefV5 Q x f (S₃ a) S * u a := fun S ↦ by
            have h0 := congrFun hv (some S)
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
              Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
              show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_sa, ↓reduceDIte, ↓reduceIte,
              fin3_mk0_sa, fin3_mk1_sa, fin3_mk2_sa, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, zero_mul] at h0
            rw [Fin.sum_univ_three, Fin.sum_univ_five]
            simp only [u, Fin.val_zero, Fin.val_one, Fin.val_two, fin5_mk0_sa, fin5_mk1_sa, fin5_mk2_sa]
            field_simp [h3ne]; linear_combination h0
          exact hS₁ (hno2c hMf u hmem S₁)
        have hv012 : (fun a : Fin 3 ↦ v ⟨a.val, by omega⟩) = 0 := by
          refine hS₃_ind _ fun S₂ hS₂ ↦ ?_
          have h0 := congrFun hv (some S₂)
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
            Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
            show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_sa, ↓reduceDIte, ↓reduceIte,
            fin3_mk0_sa, fin3_mk1_sa, fin3_mk2_sa, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero,
            hv3, zero_mul] at h0
          rw [Fin.sum_univ_three]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin5_mk0_sa, fin5_mk1_sa, fin5_mk2_sa]
          linear_combination h0
        have hv0 : v 0 = 0 := congrFun hv012 0
        have hv1 : v 1 = 0 := congrFun hv012 1
        have hv2 : v 2 = 0 := congrFun hv012 2
        have hv4 : v 4 = 0 := by
          have h0 := congrFun hv none
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
            Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
            show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_sa, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_zero,
            hv0, hv1, hv2, hv3, zero_mul, mul_zero, add_zero, zero_add, one_mul] at h0
          exact h0
        funext k; fin_cases k <;> assumption
      · rintro t ht ⟨c, hcj, hceq⟩
        obtain ⟨α, ct, _, hsum_ct, hsum_g⟩ := hdecomp c hcj
        let v : Fin 5 → K := ![t * ct 0, t * ct 1, t * ct 2, t ^ 2 * α, -1]
        refine ⟨v, fun hv0 ↦ by simpa [v] using congrFun hv0 4, ?_⟩
        ext row
        cases row with
        | none =>
          have hbot := hceq (v5Of [])
          have hN_bot : ∀ m : Fin 5, poleNLin Q x m (Pi.single (v5Of []) (1 : K)) =
              eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
            rw [poleNLin_single_eq, if_pos ⟨v5Of_nil_false_sa m, wt_v5Of_nil_sa⟩, rem_v5Of_nil_sa m]
          have hC_bot : ∀ m : Fin 5, poleConsLin Q x (f + t) m (Pi.single (v5Of []) (1 : K)) =
              t * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
            rw [poleConsLin_single_add, hN_bot m,
              poleCoefV5_eq_of_false Q x f m (v5Of []) bot4V (v5Of_nil_false_sa m) wt_v5Of_nil_sa (rem_v5Of_nil_sa m)]
            unfold poleCoef; rw [hEb]; ring
          rw [hN_bot m₀] at hbot; simp_rw [hC_bot] at hbot
          have hsum1 : t * ∑ a : Fin 3, ct a = 1 := by
            rw [← hsum_ct, Finset.mul_sum]
            have h1 : (∑ m ∈ Finset.univ.erase j, t * c m) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
                1 * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
              rw [one_mul, Finset.sum_mul]; (conv_rhs => rw [hbot]); refine Finset.sum_congr rfl fun m _ ↦ by ring
            exact mul_right_cancel₀ halp h1
          rw [Fin.sum_univ_three] at hsum1
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
            Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
            show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_sa, ↓reduceIte, Polynomial.eval_one, Polynomial.eval_zero, v,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination hsum1
        | some S =>
          have hEq := hceq S
          rw [hsum_g (fun m ↦ poleConsLin Q x (f + t) m (Pi.single S (1 : K)))] at hEq
          have hmul := congrArg (t * ·) hEq
          simp_rw [poleConsLin_single_add] at hmul
          have hvj_split : ∑ m : Fin 5, (poleCoefV5 Q x f m S + t * poleNLin Q x m (Pi.single S (1 : K))) * v_j m =
              t * (∑ m : Fin 5, poleNLin Q x m (Pi.single S (1 : K)) * v_j m) := by
            simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            rw [hMf S, zero_add]
          rw [hvj_split, Fin.sum_univ_three, Fin.sum_univ_five] at hmul
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_five,
            Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
            show (4 : Fin 5).val = 4 from rfl, Nat.reduceLT, lt_irrefl, nat_ne_43_sa, ↓reduceDIte, ↓reduceIte,
            fin3_mk0_sa, fin3_mk1_sa, fin3_mk2_sa, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, v,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination -hmul
    · -- Case 2b: BOTH `M_f * v_j = 0` AND `M_N * v_j = 0` → `n = 4` (`Fin 3` for `w̃`, col `3` for `-1`)!
      push Not at hMN
      refine ex4_cofinite_of_aug_inj x f j fun m₀ hm₀ ↦ ?_
      let M : Matrix (Option (Vertex 5)) (Fin 4) (Polynomial K) := fun row col ↦
        match row with
        | none => 1
        | some S =>
          if h : col.val < 3 then
            Polynomial.C (poleCoefV5 Q x f (S₃ ⟨col.val, h⟩) S) +
              Polynomial.C (poleNLin Q x (S₃ ⟨col.val, h⟩) (Pi.single S (1 : K))) * Polynomial.X
          else
            Polynomial.C (poleNLin Q x m₀ (Pi.single S (1 : K))) * Polynomial.X
      refine ⟨Option (Vertex 5), inferInstance, inferInstance, 4, M, ?_, ?_⟩
      · intro v hv
        have hv012 : (fun a : Fin 3 ↦ v ⟨a.val, by omega⟩) = 0 := by
          refine hS₃_ind _ fun S₂ hS₂ ↦ ?_
          have h0 := congrFun hv (some S₂)
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_four,
            Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            Nat.reduceLT, lt_irrefl, ↓reduceDIte, fin3_mk0_sa, fin3_mk1_sa, fin3_mk2_sa,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, mul_zero, add_zero, zero_mul] at h0
          rw [Fin.sum_univ_three]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin4_mk0_sa, fin4_mk1_sa, fin4_mk2_sa]
          linear_combination h0
        have hv0 : v 0 = 0 := congrFun hv012 0
        have hv1 : v 1 = 0 := congrFun hv012 1
        have hv2 : v 2 = 0 := congrFun hv012 2
        have hv3 : v 3 = 0 := by
          have h0 := congrFun hv none
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_four,
            Polynomial.eval_one, one_mul, hv0, hv1, hv2, zero_add] at h0
          exact h0
        funext k; fin_cases k <;> assumption
      · rintro t ht ⟨c, hcj, hceq⟩
        obtain ⟨α, ct, _, hsum_ct, hsum_g⟩ := hdecomp c hcj
        let v : Fin 4 → K := ![t * ct 0, t * ct 1, t * ct 2, -1]
        refine ⟨v, fun hv0 ↦ by simpa [v] using congrFun hv0 3, ?_⟩
        ext row
        cases row with
        | none =>
          have hbot := hceq (v5Of [])
          have hN_bot : ∀ m : Fin 5, poleNLin Q x m (Pi.single (v5Of []) (1 : K)) =
              eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
            rw [poleNLin_single_eq, if_pos ⟨v5Of_nil_false_sa m, wt_v5Of_nil_sa⟩, rem_v5Of_nil_sa m]
          have hC_bot : ∀ m : Fin 5, poleConsLin Q x (f + t) m (Pi.single (v5Of []) (1 : K)) =
              t * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := fun m ↦ by
            rw [poleConsLin_single_add, hN_bot m,
              poleCoefV5_eq_of_false Q x f m (v5Of []) bot4V (v5Of_nil_false_sa m) wt_v5Of_nil_sa (rem_v5Of_nil_sa m)]
            unfold poleCoef; rw [hEb]; ring
          rw [hN_bot m₀] at hbot; simp_rw [hC_bot] at hbot
          have hsum1 : t * ∑ a : Fin 3, ct a = 1 := by
            rw [← hsum_ct, Finset.mul_sum]
            have h1 : (∑ m ∈ Finset.univ.erase j, t * c m) * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) =
                1 * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
              rw [one_mul, Finset.sum_mul]; (conv_rhs => rw [hbot]); refine Finset.sum_congr rfl fun m _ ↦ by ring
            exact mul_right_cancel₀ halp h1
          rw [Fin.sum_univ_three] at hsum1
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_four,
            Polynomial.eval_one, one_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination hsum1
        | some S =>
          have hEq := hceq S
          rw [hsum_g (fun m ↦ poleConsLin Q x (f + t) m (Pi.single S (1 : K)))] at hEq
          have hmul := congrArg (t * ·) hEq
          simp_rw [poleConsLin_single_add] at hmul
          have hvj_zero : ∑ m : Fin 5, (poleCoefV5 Q x f m S + t * poleNLin Q x m (Pi.single S (1 : K))) * v_j m = 0 := by
            simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            rw [hMf S, hMN S, mul_zero, add_zero]
          rw [hvj_zero, mul_zero, zero_add, Fin.sum_univ_three] at hmul
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map, Matrix.of_apply, M, Fin.sum_univ_four,
            Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
            Nat.reduceLT, lt_irrefl, ↓reduceDIte, fin3_mk0_sa, fin3_mk1_sa, fin3_mk2_sa,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination -hmul

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T


