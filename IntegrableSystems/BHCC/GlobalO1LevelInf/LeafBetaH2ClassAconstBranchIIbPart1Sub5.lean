module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub1

/-!
# Corner A at y₃: setup

Part 5 of the Branch `(II'b)` elimination.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section BranchIIbKill

variable {K : Type*} [Field K]

open LeafBetaH2ClassAconstBranchIIbPart1Internal

namespace LeafBetaH2ClassAconstBranchIIbPart1Internal

set_option maxHeartbeats 2400000 in
/-- Step 3.5b-3a (`branchIIb_y1_dvd_A0_cornerA_y3_setup`): Extracts the exact divisibility and `L₃-U₄`
ratio package under Corner A at `y₃ = w3Sub 3` given `pairWronskian B₂0 A₀01 (w3Sub 2) = 0`. -/
theorem branchIIb_y1_dvd_A0_cornerA_y3_setup [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hA010 : evalZeroVar (w3Sub 1) (pderiv w23SubB (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB1_y1 : evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)) = 0)
    (hA100_ne : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) ≠ 0)
    (hWy2 : pairWronskian
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))))
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))) (w3Sub 2) = 0)
    (hB20_y3 : evalZeroVar (w3Sub 3) (evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)))) = 0)
    (hA001_y3_ne : evalZeroVar (w3Sub 3) (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))) ≠ 0)
    (ha0_w12 : evalZeroVar w12SubB (evalZeroVar (w3Sub 3) (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))))) = 0) :
    let B₂ := pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))
    let A₁_y10 := evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))
    let B₂0 := evalZeroVar w23SubB B₂
    let A₀01 := evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))
    let b1 := pderiv (w3Sub 3) B₂0
    let a0 := evalZeroVar (w3Sub 3) A₀01
    let a1 := pderiv (w3Sub 3) A₀01
    let b01 := evalZeroVar w12SubB b1
    let b11 := pderiv w12SubB b1
    let a10 := pderiv w12SubB a0
    let a01 := evalZeroVar w12SubB a1
    let a11 := pderiv w12SubB a1
    b01 ≠ 0 ∧ evalZeroVar w02SubB b1 = 0 ∧ evalZeroVar w02SubB a10 = 0 ∧
      evalZeroVar w02SubB a01 = 0 ∧ evalZeroVar w02SubB a11 ≠ 0 ∧
      evalZeroVar (w3Sub 3) B₂ = 0 ∧ evalZeroVar w02SubB B₂ = 0 ∧
      evalZeroVar (w3Sub 3) A₁_y10 = 0 ∧ evalZeroVar w02SubB A₁_y10 = 0 ∧
      (∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (upperProf P a 0) b11 * eval (a ∘ lowerInitSub 1) a0 =
          eval (upperProf P a 0) b01 * eval (a ∘ lowerInitSub 1) a1) ∧
      (∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (a ∘ lowerInitSub 3) A₁_y10 * eval (upperProf P a 4) (pderiv w02SubB a10) =
          eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 4) (evalZeroVar w02SubB a11)) := by
  intro B₂ A₁_y10 B₂0 A₀01 b1 a0 a1 b01 b11 a10 a01 a11
  have hMA := h.multiAffine
  set A₀ := evalZeroVar (w3Sub 0) (topASub P)
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set A₀' := pderiv (w3Sub 1) A₀
  set A₁00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₁)
  set A₁_y11 := pderiv (w3Sub 1) A₁
  obtain ⟨⟨hB20_ne, hA001_ne⟩, hE1, hE2⟩ := branchIIb_y1_dvd_A0_E1_E2 h hB0 hA000 hA010 hB1_y1 hA100_ne
  obtain ⟨hrel_w, _, _⟩ := branchIIb_B2_ratio_indep_w23 h hB0 hA000 hA010 hB1_y1 hA100_ne
  have hA_eq : topASub P = A₀ + X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)); linear_combination h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0)); rwa [hB0, add_zero] at h1
  have hA₀_deg : ∀ v, A₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topBSub_le_one hMA v)
  have hB₂_deg : ∀ v, B₂.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hA₀'_deg : ∀ v, A₀'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₀_deg v)
  have hB₂0_deg : ∀ v, B₂0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₂_deg v)
  have hA₀01_deg : ∀ v, A₀01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₀'_deg v)
  have hA₁00_deg : ∀ v, A₁00.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v))
  have hB1_eq : B₁ = X (w3Sub 1) * B₂ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1)); rwa [hB1_y1, add_zero] at h1
  have hA₀_eq : A₀ = X (w3Sub 1) * A₀' := by
    have h1 := decomp_w23_y1 A₀ hA₀_deg; rw [hA000, hA010, mul_zero, zero_add, zero_add] at h1
    have h2 := eq_X_mul_pderiv_add_evalZeroVar (hA₀'_deg w23SubB); linear_combination h1 - X (w3Sub 1) * h2
  have hA₁_y1_sp : A₁ = A₁_y10 + X (w3Sub 1) * A₁_y11 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 1)); linear_combination h1
  have hA₀_y0 : w3Sub 0 ∉ A₀.vars := notMem_vars_evalZeroVar (w3Sub 0) (topASub P)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hA₀'_y0 : w3Sub 0 ∉ A₀'.vars := notMem_vars_pd_of_notMem _ _ _ hA₀_y0
  have hA₀'_y1 : w3Sub 1 ∉ A₀'.vars := notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1))
  have hB₂_y0 : w3Sub 0 ∉ B₂.vars := notMem_vars_pd_of_notMem _ _ _ hB₁_y0
  have hB₂_y1 : w3Sub 1 ∉ B₂.vars := notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1))
  have hA₁_y10_y0 : w3Sub 0 ∉ A₁_y10.vars := notMem_vars_ez_of_notMem _ _ _ hA₁_y0
  have hA₁_y10_y1 : w3Sub 1 ∉ A₁_y10.vars := notMem_vars_evalZeroVar (w3Sub 1) A₁
  have hA₁_y11_y0 : w3Sub 0 ∉ A₁_y11.vars := notMem_vars_pd_of_notMem _ _ _ hA₁_y0
  have hA₁_y11_y1 : w3Sub 1 ∉ A₁_y11.vars := notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1))
  have hB₂0_y0 : w3Sub 0 ∉ B₂0.vars := notMem_vars_ez_of_notMem _ _ _ hB₂_y0
  have hB₂0_y1 : w3Sub 1 ∉ B₂0.vars := notMem_vars_ez_of_notMem _ _ _ hB₂_y1
  have hA₀01_y0 : w3Sub 0 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ hA₀'_y0
  have hA₀01_y1 : w3Sub 1 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ hA₀'_y1
  have hA₁00_y0 : w3Sub 0 ∉ A₁00.vars := notMem_vars_ez_of_notMem _ _ _ hA₁_y10_y0
  have hA₁00_y1 : w3Sub 1 ∉ A₁00.vars := notMem_vars_ez_of_notMem _ _ _ hA₁_y10_y1
  have hA₁_y10_ne : A₁_y10 ≠ 0 := fun h0 ↦ hA100_ne (by show evalZeroVar w23SubB A₁_y10 = 0; rw [h0, map_zero])
  have hB₂_ne : B₂ ≠ 0 := fun h0 ↦ hB20_ne (by show evalZeroVar w23SubB B₂ = 0; rw [h0, map_zero])
  have hA₀'_ne : A₀' ≠ 0 := fun h0 ↦ hA001_ne (by show evalZeroVar w23SubB A₀' = 0; rw [h0, map_zero])
  have hb1_deg : ∀ v, b1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₂0_deg v)
  have ha0_deg : ∀ v, a0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₀01_deg v)
  have ha1_deg : ∀ v, a1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₀01_deg v)
  have hb01_deg : ∀ v, b01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb1_deg v)
  have hb11_deg : ∀ v, b11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb1_deg v)
  have ha10_deg : ∀ v, a10.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha0_deg v)
  have ha01_deg : ∀ v, a01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (ha1_deg v)
  have ha11_deg : ∀ v, a11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha1_deg v)
  have hB20_fac : B₂0 = X (w3Sub 3) * b1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₂0_deg (w3Sub 3)); rwa [hB20_y3, add_zero] at h1
  have hA001_sp : A₀01 = a0 + X (w3Sub 3) * a1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA₀01_deg (w3Sub 3)); linear_combination h1
  have ha0_fac : a0 = X w12SubB * a10 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha0_deg w12SubB); rwa [ha0_w12, add_zero] at h1
  have hb1_sp : b1 = b01 + X w12SubB * b11 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb1_deg w12SubB); linear_combination h1
  have ha1_sp : a1 = a01 + X w12SubB * a11 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha1_deg w12SubB); linear_combination h1
  have hb1_ne : b1 ≠ 0 := fun h0 ↦ hB20_ne (by show B₂0 = 0; rw [hB20_fac, h0, mul_zero])
  have ha10_ne : a10 ≠ 0 := fun h0 ↦ hA001_y3_ne (by show a0 = 0; rw [ha0_fac, h0, mul_zero])
  have hB₂_y3 : evalZeroVar (w3Sub 3) B₂ = 0 := by
    have h1 := congrArg (evalZeroVar (w3Sub 3)) hrel_w
    rw [map_mul, map_mul, hB20_y3, zero_mul] at h1
    have hB21_y3 : evalZeroVar (w3Sub 3) (pderiv w23SubB B₂) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_right hA001_y3_ne
    have h2 := congrArg (evalZeroVar (w3Sub 3)) (eq_X_mul_pderiv_add_evalZeroVar (hB₂_deg w23SubB))
    simp only [map_add, map_mul, evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 3), hB21_y3,
      show evalZeroVar (w3Sub 3) (evalZeroVar w23SubB B₂) = 0 from hB20_y3,
      mul_zero, add_zero] at h2
    exact h2
  have hA₀'_y3_ne : evalZeroVar (w3Sub 3) A₀' ≠ 0 := fun h0 ↦ hA001_y3_ne (by
    show evalZeroVar (w3Sub 3) (evalZeroVar w23SubB A₀') = 0; rw [evalZeroVar_comm, h0, map_zero])
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg h)
  have hb01_y0 : w3Sub 0 ∉ b01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)
  have hb01_y1 : w3Sub 1 ∉ b01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1)
  have hb01_y3 : w3Sub 3 ∉ b01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))
  have hb01_w12 : w12SubB ∉ b01.vars := notMem_vars_evalZeroVar w12SubB b1
  have hb11_y0 : w3Sub 0 ∉ b11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)
  have hb11_y1 : w3Sub 1 ∉ b11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1)
  have hb11_y3 : w3Sub 3 ∉ b11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))
  have hb11_w12 : w12SubB ∉ b11.vars := notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w12SubB)
  have ha10_y0 : w3Sub 0 ∉ a10.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0)
  have ha10_y1 : w3Sub 1 ∉ a10.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y1)
  have ha10_y3 : w3Sub 3 ∉ a10.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01)
  have ha10_w12 : w12SubB ∉ a10.vars := notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w12SubB)
  have ha01_y0 : w3Sub 0 ∉ a01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0)
  have ha01_y1 : w3Sub 1 ∉ a01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1)
  have ha01_y3 : w3Sub 3 ∉ a01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3)))
  have ha01_w12 : w12SubB ∉ a01.vars := notMem_vars_evalZeroVar w12SubB a1
  have ha11_y0 : w3Sub 0 ∉ a11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0)
  have ha11_y1 : w3Sub 1 ∉ a11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1)
  have ha11_y3 : w3Sub 3 ∉ a11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3)))
  have ha11_w12 : w12SubB ∉ a11.vars := notMem_vars_pderiv_of_degreeOf_le_one (ha1_deg w12SubB)
  let e04 : InitialVertex 4 := edgeY5 0 4 (by decide)
  let e14 : InitialVertex 4 := edgeY5 1 4 (by decide)
  let e03 : InitialVertex 4 := edgeY5 0 3 (by decide)
  let e13 : InitialVertex 4 := edgeY5 1 3 (by decide)
  let e24 : InitialVertex 4 := edgeY5 2 4 (by decide)
  let e34 : InitialVertex 4 := edgeY5 3 4 (by decide)
  have he04_L0 : e04 = lowerInitSub 0 (w3Sub 3) := by decide
  have he04_L4 : e04 = lowerInitSub 4 (w3Sub 0) := by decide
  have he14_L1 : e14 = lowerInitSub 1 (w3Sub 3) := by decide
  have he14_L4 : e14 = lowerInitSub 4 (w3Sub 1) := by decide
  have he04_bit1 : e04.1 1 = true := by decide
  have he14_bit0 : e14.1 0 = true := by decide
  have hw12_U1 : Cube.weight (Fin.insertNth 1 true w12SubB.1) < 4 ∧ upperInitSub 1 w12SubB = e04 := by decide
  have hw12_U0 : Cube.weight (Fin.insertNth 0 true w12SubB.1) < 4 ∧ upperInitSub 0 w12SubB = e14 := by decide
  have hU1_e04_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy3 : w3Sub 3 ∉ Q.vars)
      (hQw : w12SubB ∉ Q.vars) (b : InitialData 4 K) (s : K) :
      eval (upperProf P (update b e04 s) 1) Q = eval (upperProf P b 1) Q := by
    refine eval_upperProf_update_indep hMA 1 e04 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b s
    · exact hQw (by
        have h2 : u = w12SubB := eq_of_insertNth_eq_upperInitSub 1 u w12SubB _ hw12_U1.1 heq hw12_U1.2
        rwa [← h2])
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hQy0 (by rwa [show upSlot 1 0 = w3Sub 0 by decide] at hmem))
      · exact False.elim (hm rfl)
      · exact by decide
      · exact by decide
      · exact False.elim (hQy3 (by rwa [show upSlot 1 4 = w3Sub 3 by decide] at hmem))
  have hU4_e04_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (b : InitialData 4 K) (s : K) :
      eval (upperProf P (update b e04 s) 4) Q = eval (upperProf P b 4) Q := by
    refine eval_upperProf_update_indep hMA 4 e04 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b s
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 4) heq
      simp only [Fin.insertNth_apply_same] at h1
      exact Bool.noConfusion (h1.trans (by decide : e04.1 4 = false))
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hQy0 (by rwa [show upSlot 4 0 = w3Sub 0 by decide] at hmem))
      · exact by decide
      · exact by decide
      · exact by decide
      · exact False.elim (hm rfl)
  have hU0_e04_ind (Q : MvPolynomial NonTop4 K) (hQy3 : w3Sub 3 ∉ Q.vars) (b : InitialData 4 K) (s : K) :
      eval (upperProf P (update b e04 s) 0) Q = eval (upperProf P b 0) Q := by
    refine eval_upperProf_update_indep hMA 0 e04 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b s
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
      simp only [Fin.insertNth_apply_same] at h1
      exact Bool.noConfusion (h1.trans (by decide : e04.1 0 = false))
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hm rfl)
      · exact by decide
      · exact by decide
      · exact by decide
      · exact False.elim (hQy3 (by rwa [show upSlot 0 4 = w3Sub 3 by decide] at hmem))
  have hU1_e14_ind (Q : MvPolynomial NonTop4 K) (hQy3 : w3Sub 3 ∉ Q.vars) (b : InitialData 4 K) (t : K) :
      eval (upperProf P (update b e14 t) 1) Q = eval (upperProf P b 1) Q := by
    refine eval_upperProf_update_indep hMA 1 e14 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b t
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
      simp only [Fin.insertNth_apply_same] at h1
      exact Bool.noConfusion (h1.trans (by decide : e14.1 1 = false))
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact by decide
      · exact False.elim (hm rfl)
      · exact by decide
      · exact by decide
      · exact False.elim (hQy3 (by rwa [show upSlot 1 4 = w3Sub 3 by decide] at hmem))
  have hU4_e14_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (b : InitialData 4 K) (t : K) :
      eval (upperProf P (update b e14 t) 4) Q = eval (upperProf P b 4) Q := by
    refine eval_upperProf_update_indep hMA 4 e14 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b t
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 4) heq
      simp only [Fin.insertNth_apply_same] at h1
      exact Bool.noConfusion (h1.trans (by decide : e14.1 4 = false))
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact by decide
      · exact False.elim (hQy1 (by rwa [show upSlot 4 1 = w3Sub 1 by decide] at hmem))
      · exact by decide
      · exact by decide
      · exact False.elim (hm rfl)
  -- **Step 1 (`b01 ≠ 0`):** Exact twin of `y2` with `r = 4, e04, e14`.
  have hb01_ne : b01 ≠ 0 := by
    intro hb01_0
    have hb1_fac : b1 = X w12SubB * b11 := by rw [hb1_sp, hb01_0, zero_add]
    let G1 : MvPolynomial (InitialVertex 4) K :=
      X e04 * rename (lowerInitSub 4) A₁_y10 * rename (lowerInitSub 4) B₂ *
      rename (lowerInitSub 0) a0 * rename (lowerInitSub 1) b1 *
      clearedUpperEval P 4 B₂0 * clearedUpperEval P 1 a10 * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG1 : G1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (MvPolynomial.X_ne_zero e04) (rename_lowerInitSub_ne_zero 4 hA₁_y10_ne))
        (rename_lowerInitSub_ne_zero 4 hB₂_ne)) (rename_lowerInitSub_ne_zero 0 hA001_y3_ne))
        (rename_lowerInitSub_ne_zero 1 hb1_ne)) (clearedUpperEval_ne_zero h 4 hB₂0_deg hB20_ne))
        (clearedUpperEval_ne_zero h 1 ha10_deg ha10_ne)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG1
    simp only [G1, map_mul, map_prod, eval_X, eval_rename] at ha
    have hae04 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
    have haA10_4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
    have haa0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
    have hab1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haB20_4 : eval (upperProf P a 4) B₂0 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      rw [eval_clearedUpperEval 4 hB₂0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haa10_1 : eval (upperProf P a 1) a10 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 1 ha10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have ht1_id (s : K) (hs : s ≠ 0) (hsA : ∀ m : Fin 5, eval (update a e04 s) (lowerA4 (polyFn P) m) ≠ 0) :
        eval (a ∘ lowerInitSub 4) A₁_y10 * eval (a ∘ lowerInitSub 1) b1 *
            (eval (a ∘ lowerInitSub 0) a0 + s * eval (a ∘ lowerInitSub 0) a1) *
            eval (upperProf P a 4) B₂0 * (s * eval (upperProf P a 1) a10) +
          eval (a ∘ lowerInitSub 4) B₂ * (s * eval (upperProf P a 1) b11) *
            (s * eval (a ∘ lowerInitSub 0) b1) * eval (a ∘ lowerInitSub 1) a0 * eval (upperProf P a 4) A₁00 = 0 := by
      let b := update a e04 s
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e14 then Polynomial.X else Polynomial.C (b x)) Gbad
      have hbadP_ev (t : K) : badP.eval t = eval (update b e14 t) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e14 <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (b e14)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ hsA m) hev
      let A0p4 := eval (a ∘ lowerInitSub 4) A₀'; let B2_4 := eval (a ∘ lowerInitSub 4) B₂
      let A10_4 := eval (a ∘ lowerInitSub 4) A₁_y10; let A11_4 := eval (a ∘ lowerInitSub 4) A₁_y11
      let denp : Polynomial K := Polynomial.C (s * A10_4) + Polynomial.C (A0p4 + s * A11_4) * Polynomial.X
      let Zp : Polynomial K := -Polynomial.C (s * B2_4) * Polynomial.X
      let b1_U1 := s * eval (upperProf P a 1) b11
      let a0_U1 := s * eval (upperProf P a 1) a10
      let a1_U1 := eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11
      let a0_0 := eval (a ∘ lowerInitSub 0) a0 + s * eval (a ∘ lowerInitSub 0) a1
      let b0_0 := s * eval (a ∘ lowerInitSub 0) b1
      let Pt : Polynomial K :=
        Zp * Polynomial.C b1_U1 * (Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) b1 * a0_0 * MvPolynomial.eval (upperProf P a 4) A₀01) +
            Polynomial.C (b0_0 * MvPolynomial.eval (upperProf P a 4) A₁00) * (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) a0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) a1))) -
          Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) b1 * a0_0 * MvPolynomial.eval (upperProf P a 4) B₂0) *
            (denp * Polynomial.C a0_U1 + Zp * Polynomial.C a1_U1)
      have hPt : Pt = 0 := poly_eq_zero_of_eval_zero_outside Pt badP hbadP_ne fun t ht ↦ by
        rw [hbadP_ev] at ht; dsimp only [Gbad] at ht; rw [map_prod] at ht
        have htA : ∀ m : Fin 5, eval (update b e14 t) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp ht) m (Finset.mem_univ m)
        have hcr := hE2 4 (Or.inr (Or.inr rfl)) (update b e14 t) htA
        have hden_ne : s * A10_4 + (A0p4 + s * A11_4) * t ≠ 0 := by
          have hrA := htA 4
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 4 e14 (w3Sub 1) he14_L4 b t,
            hA_eq, hA₀_eq, hA₁_y1_sp] at hrA
          simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
            eval_update_of_notMem hA₀'_y1, eval_update_of_notMem hA₁_y10_y1, eval_update_of_notMem hA₁_y11_y1] at hrA
          have h0 : (b ∘ lowerInitSub 4) (w3Sub 0) = s := by
            change update a e04 s (lowerInitSub 4 (w3Sub 0)) = s; rw [← he04_L4, update_self]
          rw [h0, eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 A₀' hA₀'_y0 a s,
            eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 A₁_y10 hA₁_y10_y0 a s,
            eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 A₁_y11 hA₁_y11_y0 a s] at hrA
          intro h0_den; exact hrA (by dsimp only [A0p4, A10_4, A11_4] at h0_den; linear_combination h0_den)
        have hZ4t : lowerZ P id (update b e14 t) 4 = -(s * B2_4 * t) / (s * A10_4 + (A0p4 + s * A11_4) * t) := by
          rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 4 e14 (w3Sub 1) he14_L4 b t, hB_eq, hB1_eq, hA_eq, hA₀_eq, hA₁_y1_sp]
          simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
            eval_update_of_notMem hB₂_y1, eval_update_of_notMem hA₀'_y1,
            eval_update_of_notMem hA₁_y10_y1, eval_update_of_notMem hA₁_y11_y1]
          have h0 : (b ∘ lowerInitSub 4) (w3Sub 0) = s := by
            change update a e04 s (lowerInitSub 4 (w3Sub 0)) = s; rw [← he04_L4, update_self]
          rw [h0, eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 B₂ hB₂_y0 a s,
            eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 A₀' hA₀'_y0 a s,
            eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 A₁_y10 hA₁_y10_y0 a s,
            eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 A₁_y11 hA₁_y11_y0 a s]
          dsimp only [A0p4, B2_4, A10_4, A11_4]; ring
        have hZmul : (s * A10_4 + (A0p4 + s * A11_4) * t) * lowerZ P id (update b e14 t) 4 = -(s * B2_4 * t) := by
          rw [hZ4t]; exact mul_div_cancel₀ _ hden_ne
        have hU1w : upperProf P (update b e14 t) 1 w12SubB = s := by
          rw [upperProf_eq_of_upperInitSub _ 1 w12SubB hw12_U1.1 hw12_U1.2, update_of_ne (by decide : e04 ≠ e14)]
          dsimp only [b]; rw [update_self]
        have hU1y : upperProf P (update b e14 t) 1 (w3Sub 3) = lowerZ P id (update b e14 t) 4 := by
          rw [← show upSlot 1 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide : (4 : Fin 5) ≠ 1)]
        have hBU1 : eval (upperProf P (update b e14 t) 1) B₂0 = lowerZ P id (update b e14 t) 4 * b1_U1 := by
          rw [hB20_fac, hb1_fac, map_mul, map_mul, eval_X, eval_X, hU1w, hU1y,
            hU1_e14_ind b11 hb11_y3 b t, hU1_e04_ind b11 hb11_y0 hb11_y3 hb11_w12 a s]
        have hAU1 : eval (upperProf P (update b e14 t) 1) A₀01 = a0_U1 + lowerZ P id (update b e14 t) 4 * a1_U1 := by
          rw [hA001_sp, ha0_fac, ha1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
            hU1_e14_ind a10 ha10_y3 b t, hU1_e14_ind a01 ha01_y3 b t, hU1_e14_ind a11 ha11_y3 b t,
            hU1_e04_ind a10 ha10_y0 ha10_y3 ha10_w12 a s,
            hU1_e04_ind a01 ha01_y0 ha01_y3 ha01_w12 a s,
            hU1_e04_ind a11 ha11_y0 ha11_y3 ha11_w12 a s]
        have hBU1' : (s * A10_4 + (A0p4 + s * A11_4) * t) * eval (upperProf P (update b e14 t) 1) B₂0 = Zp.eval t * b1_U1 := by
          rw [hBU1]; simp only [Zp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
          linear_combination b1_U1 * hZmul
        have hAU1' : (s * A10_4 + (A0p4 + s * A11_4) * t) * eval (upperProf P (update b e14 t) 1) A₀01 = denp.eval t * a0_U1 + Zp.eval t * a1_U1 := by
          rw [hAU1]; simp only [denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
          linear_combination a1_U1 * hZmul
        rw [eval_update_rename_lower_indep 0 e14 he14_bit0 b t B₂0, eval_update_rename_lower_indep 0 e14 he14_bit0 b t A₀01,
          comp_update_lowerInitSub_eq 0 e04 (w3Sub 3) he04_L0 a s,
          eval_update_linear (hB₂0_deg (w3Sub 3)), hB20_y3, map_zero, zero_add,
          eval_update_linear (hA₀01_deg (w3Sub 3)),
          comp_update_lowerInitSub_eq 1 e14 (w3Sub 3) he14_L1 b t,
          eval_update_linear (hB₂0_deg (w3Sub 3)), hB20_y3, map_zero, zero_add,
          eval_update_linear (hA₀01_deg (w3Sub 3)),
          eval_update_rename_lower_indep 1 e04 he04_bit1 a s b1,
          eval_update_rename_lower_indep 1 e04 he04_bit1 a s a0,
          eval_update_rename_lower_indep 1 e04 he04_bit1 a s a1,
          hU4_e14_ind A₀01 hA₀01_y1 b t, hU4_e14_ind A₁00 hA₁00_y1 b t, hU4_e14_ind B₂0 hB₂0_y1 b t,
          hU4_e04_ind A₀01 hA₀01_y0 a s, hU4_e04_ind A₁00 hA₁00_y0 a s, hU4_e04_ind B₂0 hB₂0_y0 a s] at hcr
        dsimp only [Pt]
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rw [← hBU1', ← hAU1']
        dsimp only [a0_0, b0_0]
        linear_combination (s * A10_4 + (A0p4 + s * A11_4) * t) * hcr
      have hc1 := congrArg (fun r' : Polynomial K ↦ r'.coeff 1) hPt
      dsimp only [Pt, denp, Zp] at hc1
      simp [Polynomial.coeff_X,
Polynomial.coeff_mul,
        Finset.Nat.antidiagonal_succ] at hc1
      have hfac : -s * (eval (a ∘ lowerInitSub 4) A₁_y10 * eval (a ∘ lowerInitSub 1) b1 * a0_0 *
            eval (upperProf P a 4) B₂0 * a0_U1 +
          eval (a ∘ lowerInitSub 4) B₂ * b1_U1 * b0_0 * eval (a ∘ lowerInitSub 1) a0 * eval (upperProf P a 4) A₁00) = 0 := by
        dsimp only [A10_4, B2_4] at hc1; linear_combination hc1
      exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hs)
    let Gbad : MvPolynomial (InitialVertex 4) K := X e04 * ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e04 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e04 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e04 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e04)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_mul, map_prod, eval_X] at hev
      exact mul_ne_zero hae04 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
    have hq := quad_coeffs_eq_zero_outside
      (0 : K)
      (eval (a ∘ lowerInitSub 4) A₁_y10 * eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 *
        eval (upperProf P a 4) B₂0 * eval (upperProf P a 1) a10)
      (eval (a ∘ lowerInitSub 4) A₁_y10 * eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a1 *
        eval (upperProf P a 4) B₂0 * eval (upperProf P a 1) a10 +
        eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 1) b11 * eval (a ∘ lowerInitSub 0) b1 *
        eval (a ∘ lowerInitSub 1) a0 * eval (upperProf P a 4) A₁00)
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_mul, map_prod, eval_X, update_self] at hs
        have h1 := ht1_id s (left_ne_zero_of_mul hs) (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)) m (Finset.mem_univ m))
        linear_combination h1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero haA10_4 hab1_1) haa0_0) haB20_4) haa10_1 hq.2.1
  -- **Step 2:** From `(E1)` at `e04 → 0` (`s^2`) + `e24 = U₀.w02`, deduce `hE1_b11_b01_ev` and `pairWronskian b11 b01 w02SubB = 0`!
  have hE1_b11_b01_ev : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (upperProf P a 0) b11 * eval (a ∘ lowerInitSub 1) a0 =
        eval (upperProf P a 0) b01 * eval (a ∘ lowerInitSub 1) a1 := by
      have hpoly : clearedUpperEval P 0 b11 * rename (lowerInitSub 1) a0 -
          clearedUpperEval P 0 b01 * rename (lowerInitSub 1) a1 = 0 := by
        let G2 : MvPolynomial (InitialVertex 4) K :=
          X e04 * X e14 * rename (lowerInitSub 4) B₂ * rename (lowerInitSub 4) A₀' *
          rename (lowerInitSub 0) a0 * rename (lowerInitSub 0) b1 * rename (lowerInitSub 1) b1 *
          clearedUpperEval P 0 a10 * clearedUpperEval P 1 b01 * (∏ m : Fin 5, lowerA4 (polyFn P) m)
        have hG2 : G2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (MvPolynomial.X_ne_zero e04) (MvPolynomial.X_ne_zero e14)) (rename_lowerInitSub_ne_zero 4 hB₂_ne))
            (rename_lowerInitSub_ne_zero 4 hA₀'_ne)) (rename_lowerInitSub_ne_zero 0 hA001_y3_ne))
            (rename_lowerInitSub_ne_zero 0 hb1_ne)) (rename_lowerInitSub_ne_zero 1 hb1_ne))
            (clearedUpperEval_ne_zero h 0 ha10_deg ha10_ne)) (clearedUpperEval_ne_zero h 1 hb01_deg hb01_ne))
            (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G2) hG2 fun a ha ↦ ?_
        simp only [G2, map_mul, map_prod, eval_X, eval_rename] at ha
        have hae14 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))
        have haB2_4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))
        have haA0p_4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
        have hab1_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have haa10_0 : eval (upperProf P a 0) a10 ≠ 0 := by
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
          rw [eval_clearedUpperEval 0 ha10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
        have hab01_1 : eval (upperProf P a 1) b01 ≠ 0 := by
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
          rw [eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
        have hU0_e14_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy3 : w3Sub 3 ∉ Q.vars)
            (hQw : w12SubB ∉ Q.vars) (b : InitialData 4 K) (t' : K) :
            eval (upperProf P (update b e14 t') 0) Q = eval (upperProf P b 0) Q := by
          refine eval_upperProf_update_indep hMA 0 e14 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b t'
          · exact hQw (by
              have h2 : u = w12SubB := eq_of_insertNth_eq_upperInitSub 0 u w12SubB _ hw12_U0.1 heq hw12_U0.2
              rwa [← h2])
          · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
            · exact False.elim (hm rfl)
            · exact False.elim (hQy0 (by rwa [show upSlot 0 1 = w3Sub 0 by decide] at hmem))
            · exact by decide
            · exact by decide
            · exact False.elim (hQy3 (by rwa [show upSlot 0 4 = w3Sub 3 by decide] at hmem))
        have he1_s2 (t : K) (ht : t ≠ 0) (htA : ∀ m : Fin 5, eval (update a e14 t) (lowerA4 (polyFn P) m) ≠ 0) :
            eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 *
                (eval (upperProf P a 0) b01 + t * eval (upperProf P a 0) b11) *
                (eval (a ∘ lowerInitSub 4) A₀' * eval (upperProf P a 1) a10 - eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 1) a01) -
              eval (a ∘ lowerInitSub 0) b1 * (eval (a ∘ lowerInitSub 1) a0 + t * eval (a ∘ lowerInitSub 1) a1) *
                eval (upperProf P a 0) a10 * eval (a ∘ lowerInitSub 4) A₀' * eval (upperProf P a 1) b01 = 0 := by
          let b := update a e14 t
          let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
          let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e04 then Polynomial.X else Polynomial.C (b x)) Gbad
          have hbadP_ev (s : K) : badP.eval s = eval (update b e04 s) Gbad := by
            dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
            | C c => simp
            | add f g hf hg => simp [hf, hg]
            | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e04 <;> simp [hx]
          have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
            have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (b e04)) h0
            rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
            dsimp only [Gbad] at hev; rw [map_prod] at hev
            exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ htA m) hev
          let A0p4 := eval (a ∘ lowerInitSub 4) A₀'; let B2_4 := eval (a ∘ lowerInitSub 4) B₂
          let A10_4 := eval (a ∘ lowerInitSub 4) A₁_y10; let A11_4 := eval (a ∘ lowerInitSub 4) A₁_y11
          let denp : Polynomial K := Polynomial.C (t * A0p4) + Polynomial.C (A10_4 + t * A11_4) * Polynomial.X
          let Zp : Polynomial K := -Polynomial.C (t * B2_4) * Polynomial.X
          let b1_U0 := eval (upperProf P a 0) b01 + t * eval (upperProf P a 0) b11
          let a0_U0 := t * eval (upperProf P a 0) a10
          let a1_U0 := eval (upperProf P a 0) a01 + t * eval (upperProf P a 0) a11
          let Ps : Polynomial K :=
            Polynomial.C (t * MvPolynomial.eval (a ∘ lowerInitSub 1) b1) *
                (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) a0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) a1)) *
                (Zp * Polynomial.C b1_U0) *
                (Polynomial.X * denp * Polynomial.C (MvPolynomial.eval (upperProf P a 1) a10) +
                  Zp * (Polynomial.C (MvPolynomial.eval (upperProf P a 1) a01) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 1) a11))) -
              Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) b1 * (MvPolynomial.eval (a ∘ lowerInitSub 1) a0 + t * MvPolynomial.eval (a ∘ lowerInitSub 1) a1)) *
                (denp * Polynomial.C a0_U0 + Zp * Polynomial.C a1_U0) *
                (Zp * (Polynomial.C (MvPolynomial.eval (upperProf P a 1) b01) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 1) b11)))
          have hPs : Ps = 0 := poly_eq_zero_of_eval_zero_outside Ps badP hbadP_ne fun s hs ↦ by
            rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
            have hsA : ∀ m : Fin 5, eval (update b e04 s) (lowerA4 (polyFn P) m) ≠ 0 :=
              fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
            have hcr := hE1 (update b e04 s) hsA
            have hden_ne : t * A0p4 + (A10_4 + t * A11_4) * s ≠ 0 := by
              have hrA := hsA 4
              rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 4 e04 (w3Sub 0) he04_L4 b s,
                hA_eq, hA₀_eq, hA₁_y1_sp] at hrA
              simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
                eval_update_of_notMem hA₀'_y0, eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0] at hrA
              have h1 : (b ∘ lowerInitSub 4) (w3Sub 1) = t := by
                change update a e14 t (lowerInitSub 4 (w3Sub 1)) = t; rw [← he14_L4, update_self]
              rw [h1, eval_update_lower_indep_of_notMem 4 e14 (w3Sub 1) he14_L4 A₀' hA₀'_y1 a t,
                eval_update_lower_indep_of_notMem 4 e14 (w3Sub 1) he14_L4 A₁_y10 hA₁_y10_y1 a t,
                eval_update_lower_indep_of_notMem 4 e14 (w3Sub 1) he14_L4 A₁_y11 hA₁_y11_y1 a t] at hrA
              intro h0_den; exact hrA (by dsimp only [A0p4, A10_4, A11_4] at h0_den; linear_combination h0_den)
            have hZ4s : lowerZ P id (update b e04 s) 4 = -(t * B2_4 * s) / (t * A0p4 + (A10_4 + t * A11_4) * s) := by
              rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 4 e04 (w3Sub 0) he04_L4 b s, hB_eq, hB1_eq, hA_eq, hA₀_eq, hA₁_y1_sp]
              simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
                eval_update_of_notMem hB₂_y0, eval_update_of_notMem hA₀'_y0,
                eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0]
              have h1 : (b ∘ lowerInitSub 4) (w3Sub 1) = t := by
                change update a e14 t (lowerInitSub 4 (w3Sub 1)) = t; rw [← he14_L4, update_self]
              rw [h1, eval_update_lower_indep_of_notMem 4 e14 (w3Sub 1) he14_L4 B₂ hB₂_y1 a t,
                eval_update_lower_indep_of_notMem 4 e14 (w3Sub 1) he14_L4 A₀' hA₀'_y1 a t,
                eval_update_lower_indep_of_notMem 4 e14 (w3Sub 1) he14_L4 A₁_y10 hA₁_y10_y1 a t,
                eval_update_lower_indep_of_notMem 4 e14 (w3Sub 1) he14_L4 A₁_y11 hA₁_y11_y1 a t]
              dsimp only [A0p4, B2_4, A10_4, A11_4]; ring
            have hZmul : (t * A0p4 + (A10_4 + t * A11_4) * s) * lowerZ P id (update b e04 s) 4 = -(t * B2_4 * s) := by
              rw [hZ4s]; exact mul_div_cancel₀ _ hden_ne
            have hU0w : upperProf P (update b e04 s) 0 w12SubB = t := by
              rw [upperProf_eq_of_upperInitSub _ 0 w12SubB hw12_U0.1 hw12_U0.2, update_of_ne (by decide : e14 ≠ e04)]
              dsimp only [b]; rw [update_self]
            have hU0y : upperProf P (update b e04 s) 0 (w3Sub 3) = lowerZ P id (update b e04 s) 4 := by
              rw [← show upSlot 0 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide : (4 : Fin 5) ≠ 0)]
            have hU1w : upperProf P (update b e04 s) 1 w12SubB = s := by
              rw [upperProf_eq_of_upperInitSub _ 1 w12SubB hw12_U1.1 hw12_U1.2, update_self]
            have hU1y : upperProf P (update b e04 s) 1 (w3Sub 3) = lowerZ P id (update b e04 s) 4 := by
              rw [← show upSlot 1 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide : (4 : Fin 5) ≠ 1)]
            have hBU0 : eval (upperProf P (update b e04 s) 0) B₂0 = lowerZ P id (update b e04 s) 4 * b1_U0 := by
              rw [hB20_fac, hb1_sp, map_mul, map_add, map_mul, eval_X, eval_X, hU0w, hU0y,
                hU0_e04_ind b01 hb01_y3 b s, hU0_e04_ind b11 hb11_y3 b s,
                hU0_e14_ind b01 hb01_y0 hb01_y3 hb01_w12 a t, hU0_e14_ind b11 hb11_y0 hb11_y3 hb11_w12 a t]
            have hAU0 : eval (upperProf P (update b e04 s) 0) A₀01 = a0_U0 + lowerZ P id (update b e04 s) 4 * a1_U0 := by
              rw [hA001_sp, ha0_fac, ha1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU0w, hU0y,
                hU0_e04_ind a10 ha10_y3 b s, hU0_e04_ind a01 ha01_y3 b s, hU0_e04_ind a11 ha11_y3 b s,
                hU0_e14_ind a10 ha10_y0 ha10_y3 ha10_w12 a t,
                hU0_e14_ind a01 ha01_y0 ha01_y3 ha01_w12 a t,
                hU0_e14_ind a11 ha11_y0 ha11_y3 ha11_w12 a t]
            have hBU1 : eval (upperProf P (update b e04 s) 1) B₂0 =
                lowerZ P id (update b e04 s) 4 * (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) := by
              rw [hB20_fac, hb1_sp, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
                hU1_e04_ind b01 hb01_y0 hb01_y3 hb01_w12 b s, hU1_e04_ind b11 hb11_y0 hb11_y3 hb11_w12 b s,
                hU1_e14_ind b01 hb01_y3 a t, hU1_e14_ind b11 hb11_y3 a t]
            have hAU1 : eval (upperProf P (update b e04 s) 1) A₀01 =
                s * eval (upperProf P a 1) a10 +
                lowerZ P id (update b e04 s) 4 * (eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11) := by
              rw [hA001_sp, ha0_fac, ha1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
                hU1_e04_ind a10 ha10_y0 ha10_y3 ha10_w12 b s,
                hU1_e04_ind a01 ha01_y0 ha01_y3 ha01_w12 b s,
                hU1_e04_ind a11 ha11_y0 ha11_y3 ha11_w12 b s,
                hU1_e14_ind a10 ha10_y3 a t, hU1_e14_ind a01 ha01_y3 a t, hU1_e14_ind a11 ha11_y3 a t]
            have hBU0' : (t * A0p4 + (A10_4 + t * A11_4) * s) * eval (upperProf P (update b e04 s) 0) B₂0 = Zp.eval s * b1_U0 := by
              rw [hBU0]; simp only [Zp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
              linear_combination b1_U0 * hZmul
            have hAU0' : (t * A0p4 + (A10_4 + t * A11_4) * s) * eval (upperProf P (update b e04 s) 0) A₀01 = denp.eval s * a0_U0 + Zp.eval s * a1_U0 := by
              rw [hAU0]; simp only [denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
              linear_combination a1_U0 * hZmul
            have hBU1' : (t * A0p4 + (A10_4 + t * A11_4) * s) * eval (upperProf P (update b e04 s) 1) B₂0 =
                Zp.eval s * (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) := by
              rw [hBU1]; simp only [Zp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
              linear_combination (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) * hZmul
            have hAU1' : (t * A0p4 + (A10_4 + t * A11_4) * s) * eval (upperProf P (update b e04 s) 1) A₀01 =
                s * denp.eval s * eval (upperProf P a 1) a10 +
                  Zp.eval s * (eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11) := by
              rw [hAU1]; simp only [denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
              linear_combination (eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11) * hZmul
            rw [eval_update_rename_lower_indep 1 e04 he04_bit1 b s B₂0, eval_update_rename_lower_indep 1 e04 he04_bit1 b s A₀01,
              comp_update_lowerInitSub_eq 1 e14 (w3Sub 3) he14_L1 a t,
              eval_update_linear (hB₂0_deg (w3Sub 3)), hB20_y3, map_zero, zero_add,
              eval_update_linear (hA₀01_deg (w3Sub 3)),
              comp_update_lowerInitSub_eq 0 e04 (w3Sub 3) he04_L0 b s,
              eval_update_linear (hB₂0_deg (w3Sub 3)), hB20_y3, map_zero, zero_add,
              eval_update_linear (hA₀01_deg (w3Sub 3)),
              eval_update_rename_lower_indep 0 e14 he14_bit0 a t b1,
              eval_update_rename_lower_indep 0 e14 he14_bit0 a t a0,
              eval_update_rename_lower_indep 0 e14 he14_bit0 a t a1] at hcr
            dsimp only [Ps]
            simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            rw [← hBU0', ← hAU1', ← hAU0', ← hBU1']
            linear_combination (t * A0p4 + (A10_4 + t * A11_4) * s) ^ 2 * hcr
          have hc2 := congrArg (fun r' : Polynomial K ↦ r'.coeff 2) hPs
          have hcoeff2 : ∀ (c1 d0 d1 z1 u0 u1 v0 w0 w1 w2 : K),
              (Polynomial.C c1 * (Polynomial.C u0 + Polynomial.X * Polynomial.C u1) *
                (-Polynomial.C z1 * Polynomial.X * Polynomial.C v0) *
                (Polynomial.X * (Polynomial.C d0 + Polynomial.C d1 * Polynomial.X) * Polynomial.C w0 +
                  (-Polynomial.C z1 * Polynomial.X) * (Polynomial.C w1 + Polynomial.X * Polynomial.C w2))).coeff 2 =
              -c1 * u0 * z1 * v0 * (d0 * w0 - z1 * w1) := by
            intro c1 d0 d1 z1 u0 u1 v0 w0 w1 w2
            simp [Polynomial.coeff_X,
Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]; ring
          have hcoeff2b : ∀ (c2 d0 d1 z1 a0' a1' b0' b1' : K),
              (Polynomial.X * Polynomial.C c2 *
                ((Polynomial.C d0 + Polynomial.C d1 * Polynomial.X) * Polynomial.C a0' + (-Polynomial.C z1 * Polynomial.X) * Polynomial.C a1') *
                (-Polynomial.C z1 * Polynomial.X * (Polynomial.C b0' + Polynomial.X * Polynomial.C b1'))).coeff 2 =
              -c2 * d0 * a0' * z1 * b0' := by
            intro c2 d0 d1 z1 a0' a1' b0' b1'
            simp [Polynomial.coeff_X,
Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]; ring
          dsimp only [Ps, denp, Zp] at hc2
          rw [Polynomial.coeff_zero, Polynomial.coeff_sub, hcoeff2, hcoeff2b] at hc2
          have hfac : -(t ^ 3 * B2_4) *
              (eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 * b1_U0 *
                  (A0p4 * eval (upperProf P a 1) a10 - B2_4 * eval (upperProf P a 1) a01) -
                eval (a ∘ lowerInitSub 0) b1 * (eval (a ∘ lowerInitSub 1) a0 + t * eval (a ∘ lowerInitSub 1) a1) *
                  eval (upperProf P a 0) a10 * A0p4 * eval (upperProf P a 1) b01) = 0 := by
            dsimp only [a0_U0, A0p4, B2_4] at hc2; linear_combination hc2
          exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 ht) haB2_4))
        let Gbad : MvPolynomial (InitialVertex 4) K := X e14 * ∏ m : Fin 5, lowerA4 (polyFn P) m
        let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e14 then Polynomial.X else Polynomial.C (a x)) Gbad
        have hbadP_ev (t : K) : badP.eval t = eval (update a e14 t) Gbad := by
          dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
          | C c => simp
          | add f g hf hg => simp [hf, hg]
          | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e14 <;> simp [hx]
        have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
          have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e14)) h0
          rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
          dsimp only [Gbad] at hev; rw [map_mul, map_prod, eval_X] at hev
          exact mul_ne_zero hae14 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
        have hlin := lin_coeffs_eq_zero_outside
          (eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 * eval (upperProf P a 0) b01 *
              (eval (a ∘ lowerInitSub 4) A₀' * eval (upperProf P a 1) a10 - eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 1) a01) -
            eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a0 *
              eval (upperProf P a 0) a10 * eval (a ∘ lowerInitSub 4) A₀' * eval (upperProf P a 1) b01)
          (eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 * eval (upperProf P a 0) b11 *
              (eval (a ∘ lowerInitSub 4) A₀' * eval (upperProf P a 1) a10 - eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 1) a01) -
            eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a1 *
              eval (upperProf P a 0) a10 * eval (a ∘ lowerInitSub 4) A₀' * eval (upperProf P a 1) b01)
          badP hbadP_ne fun t ht ↦ by
            rw [hbadP_ev] at ht; dsimp only [Gbad] at ht; rw [map_mul, map_prod, eval_X, update_self] at ht
            have h1 := he1_s2 t (left_ne_zero_of_mul ht) (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht)) m (Finset.mem_univ m))
            linear_combination h1
        have helim : eval (a ∘ lowerInitSub 0) b1 * eval (upperProf P a 0) a10 *
            eval (a ∘ lowerInitSub 4) A₀' * eval (upperProf P a 1) b01 *
            (eval (upperProf P a 0) b11 * eval (a ∘ lowerInitSub 1) a0 -
              eval (upperProf P a 0) b01 * eval (a ∘ lowerInitSub 1) a1) = 0 := by
          linear_combination eval (upperProf P a 0) b01 * hlin.2 - eval (upperProf P a 0) b11 * hlin.1
        have hinner := (mul_eq_zero.mp helim).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hab1_0 haa10_0) haA0p_4) hab01_1)
        simp only [map_sub, map_mul, eval_rename,
          eval_clearedUpperEval 0 hb11_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 0 hb01_deg a (fun k _ ↦ haA k)]
        linear_combination (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) * hinner
      intro a haA
      have h1 := congrArg (MvPolynomial.eval a) hpoly
      simp only [map_zero, map_sub, map_mul, eval_rename,
        eval_clearedUpperEval 0 hb11_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 0 hb01_deg a (fun k _ ↦ haA k)] at h1
      have hfac : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
          (eval (upperProf P a 0) b11 * eval (a ∘ lowerInitSub 1) a0 -
            eval (upperProf P a 0) b01 * eval (a ∘ lowerInitSub 1) a1) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k))
  have hW_b11_b01 : pairWronskian b11 b01 w02SubB = 0 := by
    have hw02_U0 : Cube.weight (Fin.insertNth 0 true w02SubB.1) < 4 ∧ upperInitSub 0 w02SubB = e24 := by decide
    have he24_bit1 : e24.1 1 = true := by decide
    have hU0_e24_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
        (hQy3 : w3Sub 3 ∉ Q.vars) (hQw : w02SubB ∉ Q.vars) (b : InitialData 4 K) (s : K) :
        eval (upperProf P (update b e24 s) 0) Q = eval (upperProf P b 0) Q := by
      refine eval_upperProf_update_indep hMA 0 e24 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b s
      · exact hQw (by
          have h2 : u = w02SubB := eq_of_insertNth_eq_upperInitSub 0 u w02SubB _ hw02_U0.1 heq hw02_U0.2
          rwa [← h2])
      · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hm rfl)
        · exact False.elim (hQy0 (by rwa [show upSlot 0 1 = w3Sub 0 by decide] at hmem))
        · exact False.elim (hQy1 (by rwa [show upSlot 0 2 = w3Sub 1 by decide] at hmem))
        · exact by decide
        · exact False.elim (hQy3 (by rwa [show upSlot 0 4 = w3Sub 3 by decide] at hmem))
    let G0 : MvPolynomial (InitialVertex 4) K := rename (lowerInitSub 1) a0 * ∏ m : Fin 5, lowerA4 (polyFn P) m
    have hG0 : G0 ≠ 0 := mul_ne_zero (rename_lowerInitSub_ne_zero 1 hA001_y3_ne) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    refine eq_zero_of_eval_upperProf_zero h 0 (pairWronskian b11 b01 w02SubB) G0 hG0 fun a ha haA ↦ ?_
    simp only [G0, map_mul, eval_rename] at ha
    have haa0_1 := left_ne_zero_of_mul ha
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e24 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e24 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e24 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e24)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    have hlin := lin_coeffs_eq_zero_outside
      (eval (upperProf P a 0) (evalZeroVar w02SubB b11) * eval (a ∘ lowerInitSub 1) a0 -
        eval (upperProf P a 0) (evalZeroVar w02SubB b01) * eval (a ∘ lowerInitSub 1) a1)
      (eval (upperProf P a 0) (pderiv w02SubB b11) * eval (a ∘ lowerInitSub 1) a0 -
        eval (upperProf P a 0) (pderiv w02SubB b01) * eval (a ∘ lowerInitSub 1) a1)
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ m : Fin 5, eval (update a e24 s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
        have hcr := hE1_b11_b01_ev (update a e24 s) hsA
        have hU0w : upperProf P (update a e24 s) 0 w02SubB = s := by
          rw [upperProf_eq_of_upperInitSub _ 0 w02SubB hw02_U0.1 hw02_U0.2, update_self]
        rw [eq_X_mul_pderiv_add_evalZeroVar (hb11_deg w02SubB), eq_X_mul_pderiv_add_evalZeroVar (hb01_deg w02SubB),
          map_add, map_mul, map_add, map_mul, eval_X, hU0w,
          hU0_e24_ind (pderiv w02SubB b11) (notMem_vars_pd_of_notMem _ _ _ hb11_y0) (notMem_vars_pd_of_notMem _ _ _ hb11_y1)
            (notMem_vars_pd_of_notMem _ _ _ hb11_y3) (notMem_vars_pderiv_of_degreeOf_le_one (hb11_deg w02SubB)) a s,
          hU0_e24_ind (evalZeroVar w02SubB b11) (notMem_vars_ez_of_notMem _ _ _ hb11_y0) (notMem_vars_ez_of_notMem _ _ _ hb11_y1)
            (notMem_vars_ez_of_notMem _ _ _ hb11_y3) (notMem_vars_evalZeroVar w02SubB b11) a s,
          hU0_e24_ind (pderiv w02SubB b01) (notMem_vars_pd_of_notMem _ _ _ hb01_y0) (notMem_vars_pd_of_notMem _ _ _ hb01_y1)
            (notMem_vars_pd_of_notMem _ _ _ hb01_y3) (notMem_vars_pderiv_of_degreeOf_le_one (hb01_deg w02SubB)) a s,
          hU0_e24_ind (evalZeroVar w02SubB b01) (notMem_vars_ez_of_notMem _ _ _ hb01_y0) (notMem_vars_ez_of_notMem _ _ _ hb01_y1)
            (notMem_vars_ez_of_notMem _ _ _ hb01_y3) (notMem_vars_evalZeroVar w02SubB b01) a s,
          eval_update_rename_lower_indep 1 e24 he24_bit1 a s a0,
          eval_update_rename_lower_indep 1 e24 he24_bit1 a s a1] at hcr
        linear_combination hcr
    have hfac : eval (a ∘ lowerInitSub 1) a0 *
        (eval (upperProf P a 0) (pderiv w02SubB b11) * eval (upperProf P a 0) (evalZeroVar w02SubB b01) -
          eval (upperProf P a 0) (evalZeroVar w02SubB b11) * eval (upperProf P a 0) (pderiv w02SubB b01)) = 0 := by
      linear_combination eval (upperProf P a 0) (evalZeroVar w02SubB b01) * hlin.2 -
        eval (upperProf P a 0) (pderiv w02SubB b01) * hlin.1
    have hinner := (mul_eq_zero.mp hfac).resolve_left haa0_1
    rw [pairWronskian, map_sub, map_mul, map_mul]
    have h11 := congrArg (MvPolynomial.eval (upperProf P a 0)) (eq_X_mul_pderiv_add_evalZeroVar (hb11_deg w02SubB))
    have h01 := congrArg (MvPolynomial.eval (upperProf P a 0)) (eq_X_mul_pderiv_add_evalZeroVar (hb01_deg w02SubB))
    simp only [map_add, map_mul] at h11 h01
    rw [h11, h01]; linear_combination hinner
  -- **Step 3:** From `hWy2`, extract `pairWronskian b01 a10 (w3Sub 2) = 0` and `pairWronskian b01 a01 (w3Sub 2) = 0`!
  have hW_b01_a10_y2 : pairWronskian b01 a10 (w3Sub 2) = 0 := by
    have h1 : pderiv (w3Sub 2) B₂0 = X (w3Sub 3) * pderiv (w3Sub 2) b1 := by
      rw [hB20_fac, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 3 ≠ w3Sub 2)]; simp
    have h2 : pderiv (w3Sub 2) A₀01 = pderiv (w3Sub 2) a0 + X (w3Sub 3) * pderiv (w3Sub 2) a1 := by
      rw [hA001_sp, map_add, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 3 ≠ w3Sub 2)]; simp
    have hW := hWy2; change pderiv (w3Sub 2) B₂0 * A₀01 - B₂0 * pderiv (w3Sub 2) A₀01 = 0 at hW
    rw [h1, h2, hB20_fac, hA001_sp] at hW
    have hW1 : X (w3Sub 3) * (pderiv (w3Sub 2) b1 * a0 - b1 * pderiv (w3Sub 2) a0 +
        X (w3Sub 3) * (pderiv (w3Sub 2) b1 * a1 - b1 * pderiv (w3Sub 2) a1)) = 0 := by linear_combination hW
    have hW2 := mul_left_cancel₀ (MvPolynomial.X_ne_zero (w3Sub 3)) (hW1.trans (mul_zero _).symm)
    have hW3 := congrArg (evalZeroVar (w3Sub 3)) hW2
    simp only [map_add, map_sub, map_mul, evalZeroVar_X_self, zero_mul, add_zero, map_zero,
      show evalZeroVar (w3Sub 3) (pderiv (w3Sub 2) b1) = pderiv (w3Sub 2) b1 from
        evalZeroVar_eq_self_of_notMem (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))),
      show evalZeroVar (w3Sub 3) b1 = b1 from
        evalZeroVar_eq_self_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))),
      show evalZeroVar (w3Sub 3) a0 = a0 from
        evalZeroVar_eq_self_of_notMem (notMem_vars_evalZeroVar (w3Sub 3) A₀01),
      show evalZeroVar (w3Sub 3) (pderiv (w3Sub 2) a0) = pderiv (w3Sub 2) a0 from
        evalZeroVar_eq_self_of_notMem (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01))] at hW3
    have h3 : pderiv (w3Sub 2) a0 = X w12SubB * pderiv (w3Sub 2) a10 := by
      rw [ha0_fac, Derivation.leibniz, pderiv_X_of_ne (by decide : w12SubB ≠ w3Sub 2)]; simp
    rw [h3, ha0_fac] at hW3
    have hW4 : X w12SubB * (pderiv (w3Sub 2) b1 * a10 - b1 * pderiv (w3Sub 2) a10) = 0 := by linear_combination hW3
    have hW5 := mul_left_cancel₀ (MvPolynomial.X_ne_zero w12SubB) (hW4.trans (mul_zero _).symm)
    have hW6 := congrArg (evalZeroVar w12SubB) hW5
    simp only [map_sub, map_mul, map_zero,
      ← pderiv_evalZeroVar_of_ne (by decide : w3Sub 2 ≠ w12SubB),
      evalZeroVar_eq_self_of_notMem ha10_w12] at hW6
    exact hW6
  have hW_b01_a01_y2 : pairWronskian b01 a01 (w3Sub 2) = 0 := by
    have h1 := congrArg (evalZeroVar w12SubB) hWy2
    rw [pairWronskian, map_sub, map_mul, map_mul,
      ← pderiv_evalZeroVar_of_ne (by decide : w3Sub 2 ≠ w12SubB),
      ← pderiv_evalZeroVar_of_ne (by decide : w3Sub 2 ≠ w12SubB), map_zero] at h1
    have hB_ez : evalZeroVar w12SubB B₂0 = X (w3Sub 3) * b01 := by
      rw [hB20_fac, map_mul, evalZeroVar_X_of_ne (by decide : w3Sub 3 ≠ w12SubB)]
    have hA_ez : evalZeroVar w12SubB A₀01 = X (w3Sub 3) * a01 := by
      rw [hA001_sp, map_add, map_mul, ha0_w12, zero_add, evalZeroVar_X_of_ne (by decide : w3Sub 3 ≠ w12SubB)]
    rw [hB_ez, hA_ez] at h1
    have hp1 : pderiv (w3Sub 2) (X (w3Sub 3) * b01) = X (w3Sub 3) * pderiv (w3Sub 2) b01 := by
      rw [Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 3 ≠ w3Sub 2)]; simp
    have hp2 : pderiv (w3Sub 2) (X (w3Sub 3) * a01) = X (w3Sub 3) * pderiv (w3Sub 2) a01 := by
      rw [Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 3 ≠ w3Sub 2)]; simp
    rw [hp1, hp2] at h1
    have h2 : (X (w3Sub 3) * X (w3Sub 3)) * pairWronskian b01 a01 (w3Sub 2) = 0 := by
      rw [pairWronskian]; linear_combination h1
    exact mul_left_cancel₀ (mul_ne_zero (MvPolynomial.X_ne_zero (w3Sub 3)) (MvPolynomial.X_ne_zero (w3Sub 3)))
      (h2.trans (mul_zero _).symm)
  -- **Step 4:** From `(E2)` (`r = 4`) at `e04 → 0` (`s^1`), vary `t = e13 = L₃.y₁ = U₄.w02` (using `hW_b01_a10_y2`, `hW_b01_a01_y2`)
  -- to get `w02 ∣ a10`, `w02 ∣ b01`, `w02 ∣ b11`, hence `w02 ∣ B₂0` and `w02 ∣ A₁00`!
  have hC4 (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
      (hae14 : a e14 ≠ 0) (haA0p4 : eval (a ∘ lowerInitSub 4) A₀' ≠ 0)
      (hab1_1 : eval (a ∘ lowerInitSub 1) b1 ≠ 0) (haa0_0 : eval (a ∘ lowerInitSub 0) a0 ≠ 0) :
      eval (a ∘ lowerInitSub 4) B₂ *
          (eval (upperProf P a 4) A₀01 * eval (upperProf P a 1) b01 -
            eval (upperProf P a 4) B₂0 * eval (upperProf P a 1) a01) +
        eval (a ∘ lowerInitSub 4) A₀' * eval (upperProf P a 4) B₂0 * eval (upperProf P a 1) a10 = 0 := by
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e04 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e04 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e04 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e04)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    let t := a e14
    let A0p4 := eval (a ∘ lowerInitSub 4) A₀'; let B2_4 := eval (a ∘ lowerInitSub 4) B₂
    let A10_4 := eval (a ∘ lowerInitSub 4) A₁_y10; let A11_4 := eval (a ∘ lowerInitSub 4) A₁_y11
    let denp : Polynomial K := Polynomial.C (t * A0p4) + Polynomial.C (A10_4 + t * A11_4) * Polynomial.X
    let Zp : Polynomial K := -Polynomial.C (t * B2_4) * Polynomial.X
    let Ps : Polynomial K :=
      Zp * (Polynomial.C (eval (upperProf P a 1) b01) + Polynomial.X * Polynomial.C (eval (upperProf P a 1) b11)) *
          (Polynomial.C (eval (a ∘ lowerInitSub 1) B₂0 * eval (upperProf P a 4) A₀01) *
              (Polynomial.C (eval (a ∘ lowerInitSub 0) a0) + Polynomial.X * Polynomial.C (eval (a ∘ lowerInitSub 0) a1)) +
            Polynomial.X * Polynomial.C (eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a 4) A₁00)) -
        Polynomial.C (eval (a ∘ lowerInitSub 1) B₂0 * eval (upperProf P a 4) B₂0) *
          (Polynomial.C (eval (a ∘ lowerInitSub 0) a0) + Polynomial.X * Polynomial.C (eval (a ∘ lowerInitSub 0) a1)) *
          (Polynomial.X * denp * Polynomial.C (eval (upperProf P a 1) a10) +
            Zp * (Polynomial.C (eval (upperProf P a 1) a01) + Polynomial.X * Polynomial.C (eval (upperProf P a 1) a11)))
    have hPs : Ps = 0 := poly_eq_zero_of_eval_zero_outside Ps badP hbadP_ne fun s hs ↦ by
      rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
      have hsA : ∀ m : Fin 5, eval (update a e04 s) (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
      have hcr := hE2 4 (Or.inr (Or.inr rfl)) (update a e04 s) hsA
      have hden_ne : t * A0p4 + (A10_4 + t * A11_4) * s ≠ 0 := by
        have hrA := hsA 4
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 4 e04 (w3Sub 0) he04_L4 a s,
          hA_eq, hA₀_eq, hA₁_y1_sp] at hrA
        simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
          eval_update_of_notMem hA₀'_y0, eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0] at hrA
        have h1 : (a ∘ lowerInitSub 4) (w3Sub 1) = t := by change a (lowerInitSub 4 (w3Sub 1)) = a e14; rw [← he14_L4]
        rw [h1] at hrA; intro h0_den; exact hrA (by dsimp only [A0p4, A10_4, A11_4] at h0_den; linear_combination h0_den)
      have hZ4s : lowerZ P id (update a e04 s) 4 = -(t * B2_4 * s) / (t * A0p4 + (A10_4 + t * A11_4) * s) := by
        rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 4 e04 (w3Sub 0) he04_L4 a s, hB_eq, hB1_eq, hA_eq, hA₀_eq, hA₁_y1_sp]
        simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
          eval_update_of_notMem hB₂_y0, eval_update_of_notMem hA₀'_y0,
          eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0]
        have h1 : (a ∘ lowerInitSub 4) (w3Sub 1) = t := by change a (lowerInitSub 4 (w3Sub 1)) = a e14; rw [← he14_L4]
        rw [h1]; dsimp only [A0p4, B2_4, A10_4, A11_4]; ring
      have hZmul : (t * A0p4 + (A10_4 + t * A11_4) * s) * lowerZ P id (update a e04 s) 4 = -(t * B2_4 * s) := by
        rw [hZ4s]; exact mul_div_cancel₀ _ hden_ne
      have hU1w : upperProf P (update a e04 s) 1 w12SubB = s := by
        rw [upperProf_eq_of_upperInitSub _ 1 w12SubB hw12_U1.1 hw12_U1.2, update_self]
      have hU1y : upperProf P (update a e04 s) 1 (w3Sub 3) = lowerZ P id (update a e04 s) 4 := by
        rw [← show upSlot 1 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide : (4 : Fin 5) ≠ 1)]
      have hBU1 : eval (upperProf P (update a e04 s) 1) B₂0 =
          lowerZ P id (update a e04 s) 4 * (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) := by
        rw [hB20_fac, hb1_sp, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
          hU1_e04_ind b01 hb01_y0 hb01_y3 hb01_w12 a s, hU1_e04_ind b11 hb11_y0 hb11_y3 hb11_w12 a s]
      have hAU1 : eval (upperProf P (update a e04 s) 1) A₀01 =
          s * eval (upperProf P a 1) a10 +
          lowerZ P id (update a e04 s) 4 * (eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11) := by
        rw [hA001_sp, ha0_fac, ha1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
          hU1_e04_ind a10 ha10_y0 ha10_y3 ha10_w12 a s,
          hU1_e04_ind a01 ha01_y0 ha01_y3 ha01_w12 a s,
          hU1_e04_ind a11 ha11_y0 ha11_y3 ha11_w12 a s]
      have hBU1' : (t * A0p4 + (A10_4 + t * A11_4) * s) * eval (upperProf P (update a e04 s) 1) B₂0 =
          Zp.eval s * (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) := by
        rw [hBU1]; simp only [Zp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) * hZmul
      have hAU1' : (t * A0p4 + (A10_4 + t * A11_4) * s) * eval (upperProf P (update a e04 s) 1) A₀01 =
          s * denp.eval s * eval (upperProf P a 1) a10 +
            Zp.eval s * (eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11) := by
        rw [hAU1]; simp only [denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination (eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11) * hZmul
      rw [eval_update_rename_lower_indep 1 e04 he04_bit1 a s B₂0, eval_update_rename_lower_indep 1 e04 he04_bit1 a s A₀01,
        comp_update_lowerInitSub_eq 0 e04 (w3Sub 3) he04_L0 a s,
        eval_update_linear (hB₂0_deg (w3Sub 3)), hB20_y3, map_zero, zero_add,
        eval_update_linear (hA₀01_deg (w3Sub 3)),
        hU4_e04_ind A₀01 hA₀01_y0 a s, hU4_e04_ind A₁00 hA₁00_y0 a s, hU4_e04_ind B₂0 hB₂0_y0 a s] at hcr
      dsimp only [Ps]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [← hBU1', ← hAU1']
      linear_combination (t * A0p4 + (A10_4 + t * A11_4) * s) * hcr
    have hc1 := congrArg (fun r' : Polynomial K ↦ r'.coeff 1) hPs
    dsimp only [Ps, denp, Zp] at hc1
    simp [Polynomial.coeff_X,
Polynomial.coeff_mul,
      Finset.Nat.antidiagonal_succ] at hc1
    have hB20_L1 : eval (a ∘ lowerInitSub 1) B₂0 = t * eval (a ∘ lowerInitSub 1) b1 := by
      rw [hB20_fac, map_mul, eval_X]; congr 1; change a (lowerInitSub 1 (w3Sub 3)) = a e14; rw [← he14_L1]
    rw [hB20_L1] at hc1
    have hfac : -(t ^ 2 * eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0) *
        (B2_4 * (eval (upperProf P a 4) A₀01 * eval (upperProf P a 1) b01 -
            eval (upperProf P a 4) B₂0 * eval (upperProf P a 1) a01) +
          A0p4 * eval (upperProf P a 4) B₂0 * eval (upperProf P a 1) a10) = 0 := by
      linear_combination hc1
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hae14) hab1_1) haa0_0))
  -- Vary `t = e13 = L₃.y₁ = U₄.w02` in `hC4`!
  have he13_L3 : e13 = lowerInitSub 3 (w3Sub 1) := by decide
  have he03_L3 : e03 = lowerInitSub 3 (w3Sub 0) := by decide
  have he13_bit4 : e13.1 4 = true := by decide
  have he13_bit0 : e13.1 0 = true := by decide
  have he13_L1 : e13 = lowerInitSub 1 (w3Sub 2) := by decide
  have hw02_U4 : Cube.weight (Fin.insertNth 4 true w02SubB.1) < 4 ∧ upperInitSub 4 w02SubB = e13 := by decide
  have hw12_U4 : Cube.weight (Fin.insertNth 4 true w12SubB.1) < 4 ∧ upperInitSub 4 w12SubB = e03 := by decide
  have hU4_e13_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (hQy3 : w3Sub 3 ∉ Q.vars)
      (hQw : w02SubB ∉ Q.vars) (a : InitialData 4 K) (t : K) :
      eval (upperProf P (update a e13 t) 4) Q = eval (upperProf P a 4) Q := by
    refine eval_upperProf_update_indep hMA 4 e13 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · exact hQw (by
        have h2 : u = w02SubB := eq_of_insertNth_eq_upperInitSub 4 u w02SubB _ hw02_U4.1 heq hw02_U4.2
        rwa [← h2])
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact by decide
      · exact False.elim (hQy1 (by rwa [show upSlot 4 1 = w3Sub 1 by decide] at hmem))
      · exact by decide
      · exact False.elim (hQy3 (by rwa [show upSlot 4 3 = w3Sub 3 by decide] at hmem))
      · exact False.elim (hm rfl)
  -- Helper: `U₁` at `update a e13 t` differs from `U₁` at `a` ONLY at `w3Sub 2 = upSlot 1 3`!
  have hU1_e13_only_y2 (a : InitialData 4 K) (t : K) :
      upperProf P (update a e13 t) 1 = update (upperProf P a 1) (w3Sub 2) (lowerZ P id (update a e13 t) 3) := by
    funext u
    by_cases hu : u = w3Sub 2
    · subst hu; rw [update_self, ← show upSlot 1 3 = w3Sub 2 by decide, upperProf_upSlot P _ (by decide : (3 : Fin 5) ≠ 1)]
    · rw [update_of_ne hu]
      by_cases htop : u.1 = top4V
      · exact absurd htop u.2
      · by_cases hwt : ∃ m : Fin 5, ∃ hm : m ≠ 1, upSlot 1 m = u
        · obtain ⟨m, hm, rfl⟩ := hwt
          rw [upperProf_upSlot P _ hm, upperProf_upSlot P _ hm]
          have hm3 : m ≠ 3 := fun hm3' ↦ hu (by subst hm3'; decide)
          have hbit : e13.1 m = true := by
            fin_cases m
            · decide
            · exact False.elim (hm rfl)
            · decide
            · exact False.elim (hm3 rfl)
            · decide
          rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA,
            eval_update_rename_lower_indep m e13 hbit a t (topBSub P),
            eval_update_rename_lower_indep m e13 hbit a t (topASub P)]
        · push Not at hwt
          have h1 : ∀ m : Fin 5, ∀ hm : m ≠ 1, u ≠ upSlot 1 m := fun m hm h' ↦ hwt m hm h'.symm
          rw [upperProf_of_not_upSlot P _ 1 u h1, upperProf_of_not_upSlot P _ 1 u h1]
          have hne : upperInitSub 1 u ≠ e13 := fun heq ↦ by
            have hlt : Cube.weight (Fin.insertNth 1 true u.1) < 4 := by
              by_contra hge
              obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 1 u hge
              exact h1 _ hne_m heq_u
            have hbit := upperInitSub_bit_same 1 hlt
            rw [heq] at hbit
            exact Bool.noConfusion (hbit.symm.trans (by decide : e13.1 1 = false))
          exact update_of_ne hne _ _
  -- Extract `t^0, t^1, t^2` of `A₀01(U₄) = K * B₂0(U₄)` on `U₄` (with `K` indep of `t = e13`)!
  set B0p := evalZeroVar w02SubB b1; set B1p := pderiv w02SubB b1
  set A0p := evalZeroVar w02SubB a1; set A1p := pderiv w02SubB a1
  set a10_0 := evalZeroVar w02SubB a10; set a10p := pderiv w02SubB a10
  have ha10_w02_and_t1_t2 :
      a10_0 = 0 ∧
      (∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (a ∘ lowerInitSub 3) B₂ * (eval (upperProf P a 4) B0p * eval (upperProf P a 4) A1p -
            eval (upperProf P a 4) B1p * eval (upperProf P a 4) A0p) +
          eval (upperProf P a 4) a10p *
            (a e03 * (eval (upperProf P a 4) B1p * eval (a ∘ lowerInitSub 3) A₁_y10 -
                eval (upperProf P a 4) B0p * eval (a ∘ lowerInitSub 3) A₁_y11) -
              eval (upperProf P a 4) B0p * eval (a ∘ lowerInitSub 3) A₀') = 0) ∧
      (evalZeroVar w02SubB b1 = 0 →
        ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
          a e03 * eval (a ∘ lowerInitSub 3) A₁_y10 * eval (upperProf P a 4) a10p =
            eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 4) A0p) := by
    -- Core `t`-quadratic lemma at a single good `a`.
    have hcore (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
        (hae03 : a e03 ≠ 0) (hae14 : a e14 ≠ 0) (haA0p4 : eval (a ∘ lowerInitSub 4) A₀' ≠ 0)
        (haB2_4 : eval (a ∘ lowerInitSub 4) B₂ ≠ 0) (haa0_0 : eval (a ∘ lowerInitSub 0) a0 ≠ 0)
        (hab01_1 : eval (upperProf P a 1) b01 ≠ 0) (hab1_1 : eval (a ∘ lowerInitSub 1) b1 ≠ 0) :
        let K_val := (eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 1) a01 -
            eval (a ∘ lowerInitSub 4) A₀' * eval (upperProf P a 1) a10) /
            (eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 1) b01)
        let e0 := a e03
        eval (a ∘ lowerInitSub 3) A₁_y10 * eval (upperProf P a 4) a10_0 = 0 ∧
        (eval (upperProf P a 4) a10_0 = 0 →
          (-eval (upperProf P a 4) A0p * eval (a ∘ lowerInitSub 3) B₂ +
            eval (a ∘ lowerInitSub 3) A₁_y10 * eval (upperProf P a 4) a10p * e0 +
            eval (upperProf P a 4) B0p * eval (a ∘ lowerInitSub 3) B₂ * K_val = 0) ∧
          (eval (a ∘ lowerInitSub 3) A₀' * eval (upperProf P a 4) a10p -
            eval (upperProf P a 4) A1p * eval (a ∘ lowerInitSub 3) B₂ +
            eval (a ∘ lowerInitSub 3) A₁_y11 * eval (upperProf P a 4) a10p * e0 +
            eval (upperProf P a 4) B1p * eval (a ∘ lowerInitSub 3) B₂ * K_val = 0)) := by
      intro K_val e0
      have hB2b01_ne : eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 1) b01 ≠ 0 := mul_ne_zero haB2_4 hab01_1
      let Gbad : MvPolynomial (InitialVertex 4) K :=
        rename (lowerInitSub 1) b1 * clearedUpperEval P 1 b01 * ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e13 then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (t : K) : badP.eval t = eval (update a e13 t) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e13 <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e13)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; simp only [map_mul, map_prod, eval_rename,
          eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)] at hev
        exact mul_ne_zero (mul_ne_zero hab1_1 (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k) hab01_1))
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
      let A0p3 := eval (a ∘ lowerInitSub 3) A₀'; let B2_3 := eval (a ∘ lowerInitSub 3) B₂
      let A10_3 := eval (a ∘ lowerInitSub 3) A₁_y10; let A11_3 := eval (a ∘ lowerInitSub 3) A₁_y11
      let denp : Polynomial K := Polynomial.C (e0 * A10_3) + Polynomial.C (A0p3 + e0 * A11_3) * Polynomial.X
      let Zp : Polynomial K := -Polynomial.C (e0 * B2_3) * Polynomial.X
      let Pt : Polynomial K :=
        Polynomial.C e0 * (Polynomial.C (eval (upperProf P a 4) a10_0) + Polynomial.X * Polynomial.C (eval (upperProf P a 4) a10p)) * denp +
          Zp * ((Polynomial.C (eval (upperProf P a 4) A0p) + Polynomial.X * Polynomial.C (eval (upperProf P a 4) A1p)) -
            Polynomial.C K_val * (Polynomial.C (eval (upperProf P a 4) B0p) + Polynomial.X * Polynomial.C (eval (upperProf P a 4) B1p)))
      have hPt : Pt = 0 := poly_eq_zero_of_eval_zero_outside Pt badP hbadP_ne fun t ht ↦ by
        rw [hbadP_ev] at ht; dsimp only [Gbad] at ht; simp only [map_mul, map_prod, eval_rename] at ht
        have htA : ∀ m : Fin 5, eval (update a e13 t) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht)) m (Finset.mem_univ m)
        have htb1_1 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
        have htb01_1 : eval (upperProf P (update a e13 t) 1) b01 ≠ 0 := by
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
          rw [eval_clearedUpperEval 1 hb01_deg (update a e13 t) (fun k _ ↦ htA k)] at hcl; exact right_ne_zero_of_mul hcl
        have hte14 : update a e13 t e14 ≠ 0 := by rw [update_of_ne (by decide : e14 ≠ e13)]; exact hae14
        have htA0p4 : eval (update a e13 t ∘ lowerInitSub 4) A₀' ≠ 0 := by
          rw [eval_update_rename_lower_indep 4 e13 he13_bit4 a t A₀']; exact haA0p4
        have hta0_0 : eval (update a e13 t ∘ lowerInitSub 0) a0 ≠ 0 := by
          rw [eval_update_rename_lower_indep 0 e13 he13_bit0 a t a0]; exact haa0_0
        have hc4 := hC4 (update a e13 t) htA hte14 htA0p4 htb1_1 hta0_0
        rw [eval_update_rename_lower_indep 4 e13 he13_bit4 a t B₂,
          eval_update_rename_lower_indep 4 e13 he13_bit4 a t A₀'] at hc4
        -- By `hW_b01_a10_y2` and `hW_b01_a01_y2`, `U₁` ratios at `update a e13 t` equal those at `a`!
        have hca (F G : MvPolynomial NonTop4 K) (hFd : F.degreeOf (w3Sub 2) ≤ 1) (hGd : G.degreeOf (w3Sub 2) ≤ 1)
            (hW : pairWronskian F G (w3Sub 2) = 0) :
            eval (upperProf P (update a e13 t) 1) F * eval (upperProf P a 1) G =
              eval (upperProf P a 1) F * eval (upperProf P (update a e13 t) 1) G := by
          rw [hU1_e13_only_y2, mul_comm (eval (upperProf P a 1) F)]
          exact cross_update_of_pairWronskian_zero hFd hGd hW
            (upperProf P a 1) (lowerZ P id (update a e13 t) 3)
        have hca01 := hca b01 a01 (hb01_deg (w3Sub 2)) (ha01_deg (w3Sub 2)) hW_b01_a01_y2
        have hca10 := hca b01 a10 (hb01_deg (w3Sub 2)) (ha10_deg (w3Sub 2)) hW_b01_a10_y2
        have hA_K_B : eval (upperProf P (update a e13 t) 4) A₀01 - K_val * eval (upperProf P (update a e13 t) 4) B₂0 = 0 := by
          have hstep : (eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 1) b01 * eval (upperProf P (update a e13 t) 1) b01) *
              (eval (upperProf P (update a e13 t) 4) A₀01 - K_val * eval (upperProf P (update a e13 t) 4) B₂0) = 0 := by
            have hKmul : (eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 1) b01) * K_val =
                eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 1) a01 -
                  eval (a ∘ lowerInitSub 4) A₀' * eval (upperProf P a 1) a10 :=
              mul_div_cancel₀ _ hB2b01_ne
            linear_combination eval (upperProf P a 1) b01 * hc4 -
              eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P (update a e13 t) 4) B₂0 * hca01 +
              eval (a ∘ lowerInitSub 4) A₀' * eval (upperProf P (update a e13 t) 4) B₂0 * hca10 -
              eval (upperProf P (update a e13 t) 1) b01 * eval (upperProf P (update a e13 t) 4) B₂0 * hKmul
          exact (mul_eq_zero.mp hstep).resolve_left (mul_ne_zero hB2b01_ne htb01_1)
        have hden_ne : e0 * A10_3 + (A0p3 + e0 * A11_3) * t ≠ 0 := by
          have hrA := htA 3
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 3 e13 (w3Sub 1) he13_L3 a t,
            hA_eq, hA₀_eq, hA₁_y1_sp] at hrA
          simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
            eval_update_of_notMem hA₀'_y1, eval_update_of_notMem hA₁_y10_y1, eval_update_of_notMem hA₁_y11_y1] at hrA
          have h0 : (a ∘ lowerInitSub 3) (w3Sub 0) = e0 := by change a (lowerInitSub 3 (w3Sub 0)) = a e03; rw [← he03_L3]
          rw [h0] at hrA; intro h0_den; exact hrA (by dsimp only [A0p3, A10_3, A11_3] at h0_den; linear_combination h0_den)
        have hZ3t : lowerZ P id (update a e13 t) 3 = -(e0 * B2_3 * t) / (e0 * A10_3 + (A0p3 + e0 * A11_3) * t) := by
          rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 3 e13 (w3Sub 1) he13_L3 a t, hB_eq, hB1_eq, hA_eq, hA₀_eq, hA₁_y1_sp]
          simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
            eval_update_of_notMem hB₂_y1, eval_update_of_notMem hA₀'_y1,
            eval_update_of_notMem hA₁_y10_y1, eval_update_of_notMem hA₁_y11_y1]
          have h0 : (a ∘ lowerInitSub 3) (w3Sub 0) = e0 := by change a (lowerInitSub 3 (w3Sub 0)) = a e03; rw [← he03_L3]
          rw [h0]; dsimp only [A0p3, B2_3, A10_3, A11_3]; ring
        have hZmul : (e0 * A10_3 + (A0p3 + e0 * A11_3) * t) * lowerZ P id (update a e13 t) 3 = -(e0 * B2_3 * t) := by
          rw [hZ3t]; exact mul_div_cancel₀ _ hden_ne
        have hU4w02 : upperProf P (update a e13 t) 4 w02SubB = t := by
          rw [upperProf_eq_of_upperInitSub _ 4 w02SubB hw02_U4.1 hw02_U4.2, update_self]
        have hU4w12 : upperProf P (update a e13 t) 4 w12SubB = e0 := by
          rw [upperProf_eq_of_upperInitSub _ 4 w12SubB hw12_U4.1 hw12_U4.2, update_of_ne (by decide : e03 ≠ e13)]
        have hU4y3 : upperProf P (update a e13 t) 4 (w3Sub 3) = lowerZ P id (update a e13 t) 3 := by
          rw [← show upSlot 4 3 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide : (3 : Fin 5) ≠ 4)]
        have hlinU4 (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
            (hy1 : w3Sub 1 ∉ Q.vars) (hy3 : w3Sub 3 ∉ Q.vars) :
            eval (upperProf P (update a e13 t) 4) Q =
              eval (upperProf P a 4) (evalZeroVar w02SubB Q) + t * eval (upperProf P a 4) (pderiv w02SubB Q) := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd w02SubB)]
          rw [map_add, map_mul, eval_X, hU4w02,
            hU4_e13_ind (pderiv w02SubB Q) (notMem_vars_pd_of_notMem _ _ _ hy1) (notMem_vars_pd_of_notMem _ _ _ hy3)
              (notMem_vars_pderiv_of_degreeOf_le_one (hQd w02SubB)) a t,
            hU4_e13_ind (evalZeroVar w02SubB Q) (notMem_vars_ez_of_notMem _ _ _ hy1) (notMem_vars_ez_of_notMem _ _ _ hy3)
              (notMem_vars_evalZeroVar w02SubB Q) a t]; ring
        rw [hA001_sp, ha0_fac, hB20_fac, map_add, map_mul, map_mul, map_mul, eval_X, eval_X, hU4w12, hU4y3,
          hlinU4 a10 ha10_deg ha10_y1 ha10_y3,
          hlinU4 a1 ha1_deg (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1) (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3))),
          hlinU4 b1 hb1_deg (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1) (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))] at hA_K_B
        simp only [Pt, denp, Zp, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [a10_0, a10p, A0p, A1p, B0p, B1p]
        linear_combination (e0 * A10_3 + (A0p3 + e0 * A11_3) * t) * hA_K_B -
          ((eval (upperProf P a 4) (evalZeroVar w02SubB a1) + t * eval (upperProf P a 4) (pderiv w02SubB a1)) -
            K_val * (eval (upperProf P a 4) (evalZeroVar w02SubB b1) + t * eval (upperProf P a 4) (pderiv w02SubB b1))) * hZmul
      have hPt_eq : Pt =
          Polynomial.C (e0 * eval (upperProf P a 4) a10_0 * (e0 * A10_3)) +
          Polynomial.C (e0 * (eval (upperProf P a 4) a10_0 * (A0p3 + e0 * A11_3) +
            eval (upperProf P a 4) a10p * (e0 * A10_3) -
            B2_3 * (eval (upperProf P a 4) A0p - K_val * eval (upperProf P a 4) B0p))) * Polynomial.X ^ 1 +
          Polynomial.C (e0 * (eval (upperProf P a 4) a10p * (A0p3 + e0 * A11_3) -
            B2_3 * (eval (upperProf P a 4) A1p - K_val * eval (upperProf P a 4) B1p))) * Polynomial.X ^ 2 := by
        dsimp only [Pt, denp, Zp]; simp only [map_add, map_sub, map_mul]; ring
      rw [hPt_eq] at hPt
      have hc0 := congrArg (fun r' : Polynomial K ↦ r'.coeff 0) hPt
      have hc1 := congrArg (fun r' : Polynomial K ↦ r'.coeff 1) hPt
      have hc2 := congrArg (fun r' : Polynomial K ↦ r'.coeff 2) hPt
      simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc0 hc1 hc2
      refine ⟨(mul_eq_zero.mp (show e0 ^ 2 * (A10_3 * eval (upperProf P a 4) a10_0) = 0 by linear_combination hc0)).resolve_left (pow_ne_zero 2 hae03), fun h0 ↦ ⟨?_, ?_⟩⟩
      · rw [h0] at hc1
        exact (mul_eq_zero.mp (show e0 * (-eval (upperProf P a 4) A0p * B2_3 + A10_3 * eval (upperProf P a 4) a10p * e0 +
          eval (upperProf P a 4) B0p * B2_3 * K_val) = 0 by linear_combination hc1)).resolve_left hae03
      · exact (mul_eq_zero.mp (show e0 * (A0p3 * eval (upperProf P a 4) a10p - eval (upperProf P a 4) A1p * B2_3 +
          A11_3 * eval (upperProf P a 4) a10p * e0 + eval (upperProf P a 4) B1p * B2_3 * K_val) = 0 by linear_combination hc2)).resolve_left hae03
    let G4 : MvPolynomial (InitialVertex 4) K :=
      X e03 * X e14 * rename (lowerInitSub 4) A₀' * rename (lowerInitSub 4) B₂ *
      rename (lowerInitSub 0) a0 * clearedUpperEval P 1 b01 * rename (lowerInitSub 1) b1 *
      rename (lowerInitSub 3) A₁_y10 * rename (lowerInitSub 3) B₂ * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG4 : G4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (MvPolynomial.X_ne_zero e03) (MvPolynomial.X_ne_zero e14)) (rename_lowerInitSub_ne_zero 4 hA₀'_ne))
        (rename_lowerInitSub_ne_zero 4 hB₂_ne)) (rename_lowerInitSub_ne_zero 0 hA001_y3_ne))
        (clearedUpperEval_ne_zero h 1 hb01_deg hb01_ne)) (rename_lowerInitSub_ne_zero 1 hb1_ne))
        (rename_lowerInitSub_ne_zero 3 hA₁_y10_ne)) (rename_lowerInitSub_ne_zero 3 hB₂_ne))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    have ha10_0_eq : a10_0 = 0 := by
      refine eq_zero_of_eval_upperProf_zero h 4 a10_0 G4 hG4 fun a ha haA ↦ ?_
      simp only [G4, map_mul, map_prod, eval_X, eval_rename] at ha
      have hae03 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))
      have hae14 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))
      have haA0p4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))
      have haB2_4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      have haa0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      have hab01_1 : eval (upperProf P a 1) b01 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
        rw [eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hab1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have haA10_3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      exact (mul_eq_zero.mp (hcore a haA hae03 hae14 haA0p4 haB2_4 haa0_0 hab01_1 hab1_1).1).resolve_left haA10_3
    have hB0p_deg : ∀ v, B0p.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb1_deg v)
    have hB1p_deg : ∀ v, B1p.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb1_deg v)
    have hA0p_deg : ∀ v, A0p.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (ha1_deg v)
    have hA1p_deg : ∀ v, A1p.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha1_deg v)
    have ha10p_deg : ∀ v, a10p.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)
    have helim_poly :
        rename (lowerInitSub 3) B₂ * (clearedUpperEval P 4 B0p * clearedUpperEval P 4 A1p -
            clearedUpperEval P 4 B1p * clearedUpperEval P 4 A0p) +
          clearedUpperEval P 4 a10p *
            (X e03 * (clearedUpperEval P 4 B1p * rename (lowerInitSub 3) A₁_y10 -
                clearedUpperEval P 4 B0p * rename (lowerInitSub 3) A₁_y11) -
              clearedUpperEval P 4 B0p * rename (lowerInitSub 3) A₀') = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G4) hG4 fun a ha ↦ ?_
      simp only [G4, map_mul, map_prod, eval_X, eval_rename] at ha
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have hae03 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))
      have hae14 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))
      have haA0p4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))
      have haB2_4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      have haa0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      have hab01_1 : eval (upperProf P a 1) b01 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
        rw [eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hab1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have ⟨ht1, ht2⟩ := (hcore a haA hae03 hae14 haA0p4 haB2_4 haa0_0 hab01_1 hab1_1).2 (by rw [ha10_0_eq, map_zero])
      have hinner :
          eval (a ∘ lowerInitSub 3) B₂ * (eval (upperProf P a 4) B0p * eval (upperProf P a 4) A1p -
              eval (upperProf P a 4) B1p * eval (upperProf P a 4) A0p) +
            eval (upperProf P a 4) a10p *
              (a e03 * (eval (upperProf P a 4) B1p * eval (a ∘ lowerInitSub 3) A₁_y10 -
                  eval (upperProf P a 4) B0p * eval (a ∘ lowerInitSub 3) A₁_y11) -
                eval (upperProf P a 4) B0p * eval (a ∘ lowerInitSub 3) A₀') = 0 := by
        linear_combination eval (upperProf P a 4) B1p * ht1 - eval (upperProf P a 4) B0p * ht2
      simp only [map_add, map_sub, map_mul, eval_X, eval_rename,
        eval_clearedUpperEval 4 hB0p_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 4 hB1p_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 4 hA0p_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 4 hA1p_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 4 ha10p_deg a (fun k _ ↦ haA k)]
      linear_combination ((∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) ^ 2) * hinner
    refine ⟨ha10_0_eq, fun a haA ↦ ?_, fun hB0_zero ↦ ?_⟩
    · have h1 := congrArg (MvPolynomial.eval a) helim_poly
      simp only [map_zero, map_add, map_sub, map_mul, eval_X, eval_rename,
        eval_clearedUpperEval 4 hB0p_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 4 hB1p_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 4 hA0p_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 4 hA1p_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 4 ha10p_deg a (fun k _ ↦ haA k)] at h1
      have hfac : ((∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) ^ 2) *
          (eval (a ∘ lowerInitSub 3) B₂ * (eval (upperProf P a 4) B0p * eval (upperProf P a 4) A1p -
              eval (upperProf P a 4) B1p * eval (upperProf P a 4) A0p) +
            eval (upperProf P a 4) a10p *
              (a e03 * (eval (upperProf P a 4) B1p * eval (a ∘ lowerInitSub 3) A₁_y10 -
                  eval (upperProf P a 4) B0p * eval (a ∘ lowerInitSub 3) A₁_y11) -
                eval (upperProf P a 4) B0p * eval (a ∘ lowerInitSub 3) A₀')) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k))
    · have ht1_poly : X e03 * rename (lowerInitSub 3) A₁_y10 * clearedUpperEval P 4 a10p -
          rename (lowerInitSub 3) B₂ * clearedUpperEval P 4 A0p = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G4) hG4 fun a ha ↦ ?_
        simp only [G4, map_mul, map_prod, eval_X, eval_rename] at ha
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have hae03 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))
        have hae14 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))
        have haA0p4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))
        have haB2_4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
        have haa0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
        have hab01_1 : eval (upperProf P a 1) b01 ≠ 0 := by
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
          rw [eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
        have hab1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
        have ⟨ht1, _⟩ := (hcore a haA hae03 hae14 haA0p4 haB2_4 haa0_0 hab01_1 hab1_1).2 (by rw [ha10_0_eq, map_zero])
        rw [show B0p = 0 from hB0_zero, map_zero, zero_mul, zero_mul, add_zero] at ht1
        simp only [map_sub, map_mul, eval_X, eval_rename,
          eval_clearedUpperEval 4 ha10p_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 4 hA0p_deg a (fun k _ ↦ haA k)]
        linear_combination (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) * ht1
      intro a haA
      have h1 := congrArg (MvPolynomial.eval a) ht1_poly
      simp only [map_zero, map_sub, map_mul, eval_X, eval_rename,
        eval_clearedUpperEval 4 ha10p_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 4 hA0p_deg a (fun k _ ↦ haA k)] at h1
      have hfac : (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
          (a e03 * eval (a ∘ lowerInitSub 3) A₁_y10 * eval (upperProf P a 4) a10p -
            eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 4) A0p) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k))
  obtain ⟨ha10_w02, helim_ev, ht1_B0_zero⟩ := ha10_w02_and_t1_t2
  have ha10_fac : a10 = X w02SubB * a10p := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha10_deg w02SubB)
    rwa [show evalZeroVar w02SubB a10 = 0 from ha10_w02, add_zero] at h1
  have ha10p_ne : a10p ≠ 0 := fun h0 ↦ ha10_ne (by rw [ha10_fac, h0, mul_zero])
  -- Set `e03 = L₃.y₀ = U₄.w12 → 0` then `e34 = L₃.y₃ → 0` in `helim_ev` to deduce `w02 ∣ b01` ⇒ `w02 ∣ b1`!
  have hU4_e03_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy3 : w3Sub 3 ∉ Q.vars)
      (hQw : w12SubB ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a e03 s) 4) Q = eval (upperProf P a 4) Q := by
    refine eval_upperProf_update_indep hMA 4 e03 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · exact hQw (by
        have h2 : u = w12SubB := eq_of_insertNth_eq_upperInitSub 4 u w12SubB _ hw12_U4.1 heq hw12_U4.2
        rwa [← h2])
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hQy0 (by rwa [show upSlot 4 0 = w3Sub 0 by decide] at hmem))
      · exact by decide
      · exact by decide
      · exact False.elim (hQy3 (by rwa [show upSlot 4 3 = w3Sub 3 by decide] at hmem))
      · exact False.elim (hm rfl)
  have hU4_e34_ind (Q : MvPolynomial NonTop4 K) (hQy3 : w3Sub 3 ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a e34 s) 4) Q = eval (upperProf P a 4) Q := by
    refine eval_upperProf_update_indep hMA 4 e34 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 4) heq
      simp only [Fin.insertNth_apply_same] at h1
      exact Bool.noConfusion (h1.trans (by decide : e34.1 4 = false))
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact by decide
      · exact by decide
      · exact by decide
      · exact False.elim (hQy3 (by rwa [show upSlot 4 3 = w3Sub 3 by decide] at hmem))
      · exact False.elim (hm rfl)
  have he34_L3 : e34 = lowerInitSub 3 (w3Sub 3) := by decide
  have hb01_w02 : evalZeroVar w02SubB b01 = 0 := by
    have helim_e03_0 : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (a ∘ lowerInitSub 3) B₂ *
            (eval (upperProf P a 4) (evalZeroVar w02SubB b01) * eval (upperProf P a 4) (pderiv w02SubB a01) -
              eval (upperProf P a 4) (pderiv w02SubB b01) * eval (upperProf P a 4) (evalZeroVar w02SubB a01)) -
          eval (upperProf P a 4) a10p * eval (upperProf P a 4) (evalZeroVar w02SubB b01) * eval (a ∘ lowerInitSub 3) A₀' = 0 := by
      intro a haA
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e03 then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (s : K) : badP.eval s = eval (update a e03 s) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e03 <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e03)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
      have hB0p_sp : B0p = evalZeroVar w02SubB b01 + X w12SubB * evalZeroVar w02SubB b11 := by
        show evalZeroVar w02SubB b1 = _; rw [hb1_sp, map_add, map_mul, evalZeroVar_X_of_ne (by decide : w12SubB ≠ w02SubB)]
      have hB1p_sp : B1p = pderiv w02SubB b01 + X w12SubB * pderiv w02SubB b11 := by
        show pderiv w02SubB b1 = _; rw [hb1_sp, map_add, Derivation.leibniz, pderiv_X_of_ne (by decide : w12SubB ≠ w02SubB)]; simp
      have hA0p_sp : A0p = evalZeroVar w02SubB a01 + X w12SubB * evalZeroVar w02SubB a11 := by
        show evalZeroVar w02SubB a1 = _; rw [ha1_sp, map_add, map_mul, evalZeroVar_X_of_ne (by decide : w12SubB ≠ w02SubB)]
      have hA1p_sp : A1p = pderiv w02SubB a01 + X w12SubB * pderiv w02SubB a11 := by
        show pderiv w02SubB a1 = _; rw [ha1_sp, map_add, Derivation.leibniz, pderiv_X_of_ne (by decide : w12SubB ≠ w02SubB)]; simp
      let B0p_P : Polynomial K := Polynomial.C (eval (upperProf P a 4) (evalZeroVar w02SubB b01)) +
        Polynomial.X * Polynomial.C (eval (upperProf P a 4) (evalZeroVar w02SubB b11))
      let B1p_P : Polynomial K := Polynomial.C (eval (upperProf P a 4) (pderiv w02SubB b01)) +
        Polynomial.X * Polynomial.C (eval (upperProf P a 4) (pderiv w02SubB b11))
      let A0p_P : Polynomial K := Polynomial.C (eval (upperProf P a 4) (evalZeroVar w02SubB a01)) +
        Polynomial.X * Polynomial.C (eval (upperProf P a 4) (evalZeroVar w02SubB a11))
      let A1p_P : Polynomial K := Polynomial.C (eval (upperProf P a 4) (pderiv w02SubB a01)) +
        Polynomial.X * Polynomial.C (eval (upperProf P a 4) (pderiv w02SubB a11))
      let Ps : Polynomial K :=
        Polynomial.C (eval (a ∘ lowerInitSub 3) B₂) * (B0p_P * A1p_P - B1p_P * A0p_P) +
          Polynomial.C (eval (upperProf P a 4) a10p) *
            (Polynomial.X * (B1p_P * Polynomial.C (eval (a ∘ lowerInitSub 3) A₁_y10) -
                B0p_P * Polynomial.C (eval (a ∘ lowerInitSub 3) A₁_y11)) -
              B0p_P * Polynomial.C (eval (a ∘ lowerInitSub 3) A₀'))
      have hPs : Ps = 0 := poly_eq_zero_of_eval_zero_outside Ps badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ m : Fin 5, eval (update a e03 s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
        have hcr := helim_ev (update a e03 s) hsA
        have hU4w : upperProf P (update a e03 s) 4 w12SubB = s := by
          rw [upperProf_eq_of_upperInitSub _ 4 w12SubB hw12_U4.1 hw12_U4.2, update_self]
        rw [update_self,
          eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 B₂ hB₂_y0 a s,
          eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 A₀' hA₀'_y0 a s,
          eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 A₁_y10 hA₁_y10_y0 a s,
          eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 A₁_y11 hA₁_y11_y0 a s,
          hU4_e03_ind a10p (notMem_vars_pd_of_notMem _ _ _ ha10_y0) (notMem_vars_pd_of_notMem _ _ _ ha10_y3)
            (notMem_vars_pd_of_notMem _ _ _ ha10_w12) a s,
          hB0p_sp, hB1p_sp, hA0p_sp, hA1p_sp] at hcr
        simp only [map_add, map_mul, eval_X, hU4w,
          hU4_e03_ind (evalZeroVar w02SubB b01) (notMem_vars_ez_of_notMem _ _ _ hb01_y0) (notMem_vars_ez_of_notMem _ _ _ hb01_y3) (notMem_vars_ez_of_notMem _ _ _ hb01_w12) a s,
          hU4_e03_ind (evalZeroVar w02SubB b11) (notMem_vars_ez_of_notMem _ _ _ hb11_y0) (notMem_vars_ez_of_notMem _ _ _ hb11_y3) (notMem_vars_ez_of_notMem _ _ _ hb11_w12) a s,
          hU4_e03_ind (pderiv w02SubB b01) (notMem_vars_pd_of_notMem _ _ _ hb01_y0) (notMem_vars_pd_of_notMem _ _ _ hb01_y3) (notMem_vars_pd_of_notMem _ _ _ hb01_w12) a s,
          hU4_e03_ind (pderiv w02SubB b11) (notMem_vars_pd_of_notMem _ _ _ hb11_y0) (notMem_vars_pd_of_notMem _ _ _ hb11_y3) (notMem_vars_pd_of_notMem _ _ _ hb11_w12) a s,
          hU4_e03_ind (evalZeroVar w02SubB a01) (notMem_vars_ez_of_notMem _ _ _ ha01_y0) (notMem_vars_ez_of_notMem _ _ _ ha01_y3) (notMem_vars_ez_of_notMem _ _ _ ha01_w12) a s,
          hU4_e03_ind (evalZeroVar w02SubB a11) (notMem_vars_ez_of_notMem _ _ _ ha11_y0) (notMem_vars_ez_of_notMem _ _ _ ha11_y3) (notMem_vars_ez_of_notMem _ _ _ ha11_w12) a s,
          hU4_e03_ind (pderiv w02SubB a01) (notMem_vars_pd_of_notMem _ _ _ ha01_y0) (notMem_vars_pd_of_notMem _ _ _ ha01_y3) (notMem_vars_pd_of_notMem _ _ _ ha01_w12) a s,
          hU4_e03_ind (pderiv w02SubB a11) (notMem_vars_pd_of_notMem _ _ _ ha11_y0) (notMem_vars_pd_of_notMem _ _ _ ha11_y3) (notMem_vars_pd_of_notMem _ _ _ ha11_w12) a s] at hcr
        simp only [Ps, B0p_P, B1p_P, A0p_P, A1p_P, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination hcr
      have hc0 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) hPs
      simp only [Ps, B0p_P, B1p_P, A0p_P, A1p_P, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero, zero_sub] at hc0
      linear_combination hc0
    -- Send `e34 = L₃.y₃ → 0` in `helim_e03_0`!
    by_contra hne
    let G5 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 3) (evalZeroVar (w3Sub 3) A₀') * clearedUpperEval P 4 a10p *
      clearedUpperEval P 4 (evalZeroVar w02SubB b01) * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG5 : G5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 3 hA₀'_y3_ne)
        (clearedUpperEval_ne_zero h 4 (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)) ha10p_ne))
        (clearedUpperEval_ne_zero h 4 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb01_deg v)) hne))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG5
    simp only [G5, map_mul, map_prod, eval_rename] at ha
    have haA0p3 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haa10p : eval (upperProf P a 4) a10p ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      rw [eval_clearedUpperEval 4 (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)) a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    have hab01 : eval (upperProf P a 4) (evalZeroVar w02SubB b01) ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 4 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb01_deg v)) a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e34 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e34 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e34 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e34)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    have hlin := lin_coeffs_eq_zero_outside
      (-eval (upperProf P a 4) a10p * eval (upperProf P a 4) (evalZeroVar w02SubB b01) *
        eval (a ∘ lowerInitSub 3) (evalZeroVar (w3Sub 3) A₀'))
      (eval (a ∘ lowerInitSub 3) (pderiv (w3Sub 3) B₂) *
          (eval (upperProf P a 4) (evalZeroVar w02SubB b01) * eval (upperProf P a 4) (pderiv w02SubB a01) -
            eval (upperProf P a 4) (pderiv w02SubB b01) * eval (upperProf P a 4) (evalZeroVar w02SubB a01)) -
        eval (upperProf P a 4) a10p * eval (upperProf P a 4) (evalZeroVar w02SubB b01) *
          eval (a ∘ lowerInitSub 3) (pderiv (w3Sub 3) A₀'))
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ m : Fin 5, eval (update a e34 s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
        have hcr := helim_e03_0 (update a e34 s) hsA
        rw [comp_update_lowerInitSub_eq 3 e34 (w3Sub 3) he34_L3 a s,
          eval_update_linear (hB₂_deg (w3Sub 3)), hB₂_y3, map_zero, zero_add,
          eval_update_linear (hA₀'_deg (w3Sub 3)),
          hU4_e34_ind a10p (notMem_vars_pd_of_notMem _ _ _ ha10_y3) a s,
          hU4_e34_ind (evalZeroVar w02SubB b01) (notMem_vars_ez_of_notMem _ _ _ hb01_y3) a s,
          hU4_e34_ind (pderiv w02SubB b01) (notMem_vars_pd_of_notMem _ _ _ hb01_y3) a s,
          hU4_e34_ind (evalZeroVar w02SubB a01) (notMem_vars_ez_of_notMem _ _ _ ha01_y3) a s,
          hU4_e34_ind (pderiv w02SubB a01) (notMem_vars_pd_of_notMem _ _ _ ha01_y3) a s] at hcr
        linear_combination hcr
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr haa10p) hab01) haA0p3 hlin.1
  have hb11_w02 : evalZeroVar w02SubB b11 = 0 :=
    evalZeroVar_eq_zero_of_pairWronskian_zero (hb11_deg w02SubB) (hb01_deg w02SubB) hW_b11_b01 hb01_ne hb01_w02
  have hb1_w02 : evalZeroVar w02SubB b1 = 0 := by
    rw [hb1_sp, map_add, map_mul, hb01_w02, hb11_w02, mul_zero, add_zero]
  -- **Step 5:** Plug `hb1_w02` into `ht1_B0_zero` ⇒ `w02 ∣ a01`, `hcoeff1_ev`, `w02 ∤ a11`, `w02 ∣ B₂`, `y₃ ∣ A₁_y10`, `w02 ∣ A₁_y10`!
  have ht1_ev := ht1_B0_zero hb1_w02
  have hA0p_sp : A0p = evalZeroVar w02SubB a01 + X w12SubB * evalZeroVar w02SubB a11 := by
    show evalZeroVar w02SubB a1 = _; rw [ha1_sp, map_add, map_mul, evalZeroVar_X_of_ne (by decide : w12SubB ≠ w02SubB)]
  have hlin_e03 (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
      eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 4) (evalZeroVar w02SubB a01) = 0 ∧
      eval (a ∘ lowerInitSub 3) A₁_y10 * eval (upperProf P a 4) a10p =
        eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 4) (evalZeroVar w02SubB a11) := by
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e03 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e03 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e03 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e03)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    have hlin := lin_coeffs_eq_zero_outside
      (-eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 4) (evalZeroVar w02SubB a01))
      (eval (a ∘ lowerInitSub 3) A₁_y10 * eval (upperProf P a 4) a10p -
        eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 4) (evalZeroVar w02SubB a11))
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ m : Fin 5, eval (update a e03 s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
        have hcr := ht1_ev (update a e03 s) hsA
        have hU4w : upperProf P (update a e03 s) 4 w12SubB = s := by
          rw [upperProf_eq_of_upperInitSub _ 4 w12SubB hw12_U4.1 hw12_U4.2, update_self]
        rw [update_self,
          eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 A₁_y10 hA₁_y10_y0 a s,
          eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 B₂ hB₂_y0 a s,
          hU4_e03_ind a10p (notMem_vars_pd_of_notMem _ _ _ ha10_y0) (notMem_vars_pd_of_notMem _ _ _ ha10_y3)
            (notMem_vars_pd_of_notMem _ _ _ ha10_w12) a s,
          hA0p_sp, map_add, map_mul, eval_X, hU4w,
          hU4_e03_ind (evalZeroVar w02SubB a01) (notMem_vars_ez_of_notMem _ _ _ ha01_y0) (notMem_vars_ez_of_notMem _ _ _ ha01_y3) (notMem_vars_ez_of_notMem _ _ _ ha01_w12) a s,
          hU4_e03_ind (evalZeroVar w02SubB a11) (notMem_vars_ez_of_notMem _ _ _ ha11_y0) (notMem_vars_ez_of_notMem _ _ _ ha11_y3) (notMem_vars_ez_of_notMem _ _ _ ha11_w12) a s] at hcr
        linear_combination hcr
    exact ⟨neg_eq_zero.mp (by linear_combination hlin.1), sub_eq_zero.mp hlin.2⟩
  have ha01_w02 : evalZeroVar w02SubB a01 = 0 := by
    refine eq_zero_of_eval_upperProf_zero h 4 (evalZeroVar w02SubB a01) (rename (lowerInitSub 3) B₂ * ∏ m : Fin 5, lowerA4 (polyFn P) m)
      (mul_ne_zero (rename_lowerInitSub_ne_zero 3 hB₂_ne) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha haA ↦ ?_
    rw [map_mul, eval_rename] at ha
    exact (mul_eq_zero.mp (hlin_e03 a haA).1).resolve_left (left_ne_zero_of_mul ha)
  have hcoeff1_ev : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (a ∘ lowerInitSub 3) A₁_y10 * eval (upperProf P a 4) a10p =
        eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 4) (evalZeroVar w02SubB a11) :=
    fun a haA ↦ (hlin_e03 a haA).2
  have ha11_w02_ne : evalZeroVar w02SubB a11 ≠ 0 := by
    intro h0
    let G5 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 3) A₁_y10 * clearedUpperEval P 4 a10p * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG5 : G5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 3 hA₁_y10_ne)
        (clearedUpperEval_ne_zero h 4 (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)) ha10p_ne))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG5
    simp only [G5, map_mul, map_prod, eval_rename] at ha
    have haA10 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haa10p : eval (upperProf P a 4) a10p ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 4 (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)) a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    have hcr := hcoeff1_ev a haA; rw [h0, map_zero, mul_zero] at hcr
    exact mul_ne_zero haA10 haa10p hcr
  have hA001_w02_ne : evalZeroVar w02SubB A₀01 ≠ 0 := fun h0 ↦ ha11_w02_ne (by
    have h1 := congrArg (pderiv w12SubB ∘ pderiv (w3Sub 3)) h0
    simp only [Function.comp_apply, map_zero,
      pderiv_evalZeroVar_of_ne (by decide : w3Sub 3 ≠ w02SubB),
      pderiv_evalZeroVar_of_ne (by decide : w12SubB ≠ w02SubB)] at h1
    exact h1)
  have hB20_w02 : evalZeroVar w02SubB B₂0 = 0 := by rw [hB20_fac, map_mul, hb1_w02, mul_zero]
  have hB₂_w02 : evalZeroVar w02SubB B₂ = 0 := by
    have h1 := congrArg (evalZeroVar w02SubB) hrel_w
    rw [map_mul, map_mul, hB20_w02, zero_mul] at h1
    have hB21_w02 : evalZeroVar w02SubB (pderiv w23SubB B₂) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_right hA001_w02_ne
    have h2 := congrArg (evalZeroVar w02SubB) (eq_X_mul_pderiv_add_evalZeroVar (hB₂_deg w23SubB))
    simp only [map_add, map_mul, evalZeroVar_X_of_ne (by decide : w23SubB ≠ w02SubB), hB21_w02,
      show evalZeroVar w02SubB (evalZeroVar w23SubB B₂) = 0 from hB20_w02,
      mul_zero, add_zero] at h2
    exact h2
  have hA1_y10_y3 : evalZeroVar (w3Sub 3) A₁_y10 = 0 := by
    by_contra hne
    let G5 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 3) (evalZeroVar (w3Sub 3) A₁_y10) * clearedUpperEval P 4 a10p *
      (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG5 : G5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 3 hne)
        (clearedUpperEval_ne_zero h 4 (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)) ha10p_ne))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG5
    simp only [G5, map_mul, map_prod, eval_rename] at ha
    have haA10 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haa10p : eval (upperProf P a 4) a10p ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 4 (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)) a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e34 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e34 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e34 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e34)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    have hlin := lin_coeffs_eq_zero_outside
      (eval (a ∘ lowerInitSub 3) (evalZeroVar (w3Sub 3) A₁_y10) * eval (upperProf P a 4) a10p)
      (eval (a ∘ lowerInitSub 3) (pderiv (w3Sub 3) A₁_y10) * eval (upperProf P a 4) a10p -
        eval (a ∘ lowerInitSub 3) (pderiv (w3Sub 3) B₂) * eval (upperProf P a 4) (evalZeroVar w02SubB a11))
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ m : Fin 5, eval (update a e34 s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
        have hcr := hcoeff1_ev (update a e34 s) hsA
        rw [comp_update_lowerInitSub_eq 3 e34 (w3Sub 3) he34_L3 a s,
          eval_update_linear ((degreeOf_evalZeroVar_le _ _ _).trans (hA₁_deg (w3Sub 3))),
          eval_update_linear (hB₂_deg (w3Sub 3)), hB₂_y3, map_zero, zero_add,
          hU4_e34_ind a10p (notMem_vars_pd_of_notMem _ _ _ ha10_y3) a s,
          hU4_e34_ind (evalZeroVar w02SubB a11) (notMem_vars_ez_of_notMem _ _ _ ha11_y3) a s] at hcr
        linear_combination hcr
    exact mul_ne_zero haA10 haa10p hlin.1
  let v3_w02 : InitialVertex 4 := lowerInitSub 3 w02SubB
  have hU4_v3_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (hQy3 : w3Sub 3 ∉ Q.vars)
      (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a v3_w02 s) 4) Q = eval (upperProf P a 4) Q := by
    refine eval_upperProf_update_indep hMA 4 v3_w02 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 4) heq
      simp only [Fin.insertNth_apply_same] at h1
      exact Bool.noConfusion (h1.trans (by decide : v3_w02.1 4 = false))
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact by decide
      · exact False.elim (hQy1 (by rwa [show upSlot 4 1 = w3Sub 1 by decide] at hmem))
      · exact by decide
      · exact False.elim (hQy3 (by rwa [show upSlot 4 3 = w3Sub 3 by decide] at hmem))
      · exact False.elim (hm rfl)
  have hA1_y10_w02 : evalZeroVar w02SubB A₁_y10 = 0 := by
    by_contra hne
    let G5 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 3) (evalZeroVar w02SubB A₁_y10) * clearedUpperEval P 4 a10p *
      (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG5 : G5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 3 hne)
        (clearedUpperEval_ne_zero h 4 (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)) ha10p_ne))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG5
    simp only [G5, map_mul, map_prod, eval_rename] at ha
    have haA10 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haa10p : eval (upperProf P a 4) a10p ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 4 (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)) a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = v3_w02 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a v3_w02 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = v3_w02 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a v3_w02)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    have hlin := lin_coeffs_eq_zero_outside
      (eval (a ∘ lowerInitSub 3) (evalZeroVar w02SubB A₁_y10) * eval (upperProf P a 4) a10p)
      (eval (a ∘ lowerInitSub 3) (pderiv w02SubB A₁_y10) * eval (upperProf P a 4) a10p -
        eval (a ∘ lowerInitSub 3) (pderiv w02SubB B₂) * eval (upperProf P a 4) (evalZeroVar w02SubB a11))
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ m : Fin 5, eval (update a v3_w02 s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
        have hcr := hcoeff1_ev (update a v3_w02 s) hsA
        rw [comp_update_lowerInitSub_eq 3 v3_w02 w02SubB rfl a s,
          eval_update_linear ((degreeOf_evalZeroVar_le _ _ _).trans (hA₁_deg w02SubB)),
          eval_update_linear (hB₂_deg w02SubB), hB₂_w02, map_zero, zero_add,
          hU4_v3_ind a10p (notMem_vars_pd_of_notMem _ _ _ ha10_y1) (notMem_vars_pd_of_notMem _ _ _ ha10_y3) a s,
          hU4_v3_ind (evalZeroVar w02SubB a11) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1))) (notMem_vars_ez_of_notMem _ _ _ ha11_y3) a s] at hcr
        linear_combination hcr
    exact mul_ne_zero haA10 haa10p hlin.1
  exact ⟨hb01_ne, hb1_w02, ha10_w02, ha01_w02, ha11_w02_ne, hB₂_y3, hB₂_w02, hA1_y10_y3, hA1_y10_w02,
    hE1_b11_b01_ev, hcoeff1_ev⟩


end LeafBetaH2ClassAconstBranchIIbPart1Internal

end BranchIIbKill

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
