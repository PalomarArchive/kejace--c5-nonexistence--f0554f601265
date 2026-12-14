module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub1

/-!
# Corner A at y₂

Part 4 of the Branch `(II'b)` elimination.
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

set_option maxHeartbeats 1200000 in
/-- Step 3.5b-2 (`branchIIb_y1_dvd_A0_kill_cornerA_y2`): Kills Corner A at `y₂ = w3Sub 2`
(`y₂ ∣ B₂0`, `y₂ ∤ A₀01`, `w13 ∣ evalZeroVar y₂ A₀01`) under `A₀00 = A₀10 = B₁_y1 = 0`, `A₁00 ≠ 0`. -/
theorem branchIIb_y1_dvd_A0_kill_cornerA_y2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hA010 : evalZeroVar (w3Sub 1) (pderiv w23SubB (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB1_y1 : evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)) = 0)
    (hA100_ne : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) ≠ 0)
    (hB20_y2 : evalZeroVar (w3Sub 2) (evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)))) = 0)
    (hA001_y2_ne : evalZeroVar (w3Sub 2) (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))) ≠ 0)
    (ha0_w13 : evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))))) = 0) :
    False := by
  have hMA := h.multiAffine
  set A₀ := evalZeroVar (w3Sub 0) (topASub P)
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set B₂ := pderiv (w3Sub 1) B₁
  set A₀' := pderiv (w3Sub 1) A₀
  set B₂0 := evalZeroVar w23SubB B₂
  set A₀01 := evalZeroVar w23SubB A₀'
  set A₁00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₁)
  set A₁_y10 := evalZeroVar (w3Sub 1) A₁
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
  have hB₂0_w23 : w23SubB ∉ B₂0.vars := notMem_vars_evalZeroVar w23SubB B₂
  have hA₀01_y0 : w3Sub 0 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ hA₀'_y0
  have hA₀01_y1 : w3Sub 1 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ hA₀'_y1
  have hA₀01_w23 : w23SubB ∉ A₀01.vars := notMem_vars_evalZeroVar w23SubB A₀'
  have hA₁00_y0 : w3Sub 0 ∉ A₁00.vars := notMem_vars_ez_of_notMem _ _ _ hA₁_y10_y0
  have hA₁00_y1 : w3Sub 1 ∉ A₁00.vars := notMem_vars_ez_of_notMem _ _ _ hA₁_y10_y1
  have hA₁00_w23 : w23SubB ∉ A₁00.vars := notMem_vars_evalZeroVar w23SubB A₁_y10
  have hA₁_y10_ne : A₁_y10 ≠ 0 := fun h0 ↦ hA100_ne (by show evalZeroVar w23SubB A₁_y10 = 0; rw [h0, map_zero])
  have hB₂_ne : B₂ ≠ 0 := fun h0 ↦ hB20_ne (by show evalZeroVar w23SubB B₂ = 0; rw [h0, map_zero])
  have hA₀'_ne : A₀' ≠ 0 := fun h0 ↦ hA001_ne (by show evalZeroVar w23SubB A₀' = 0; rw [h0, map_zero])
  have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ hB₂_ne (by show pderiv (w3Sub 1) B₁ = 0; rw [h0, map_zero])
  set b1 := pderiv (w3Sub 2) B₂0
  set a0 := evalZeroVar (w3Sub 2) A₀01
  set a1 := pderiv (w3Sub 2) A₀01
  set b01 := evalZeroVar w13SubB b1
  set b11 := pderiv w13SubB b1
  set a10 := pderiv w13SubB a0
  set a01 := evalZeroVar w13SubB a1
  set a11 := pderiv w13SubB a1
  have hb1_deg : ∀ v, b1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₂0_deg v)
  have ha0_deg : ∀ v, a0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₀01_deg v)
  have ha1_deg : ∀ v, a1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₀01_deg v)
  have hb01_deg : ∀ v, b01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb1_deg v)
  have hb11_deg : ∀ v, b11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb1_deg v)
  have ha10_deg : ∀ v, a10.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha0_deg v)
  have ha01_deg : ∀ v, a01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (ha1_deg v)
  have ha11_deg : ∀ v, a11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha1_deg v)
  have hB20_fac : B₂0 = X (w3Sub 2) * b1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₂0_deg (w3Sub 2)); rwa [hB20_y2, add_zero] at h1
  have hA001_sp : A₀01 = a0 + X (w3Sub 2) * a1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA₀01_deg (w3Sub 2)); linear_combination h1
  have ha0_fac : a0 = X w13SubB * a10 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha0_deg w13SubB); rwa [ha0_w13, add_zero] at h1
  have hb1_sp : b1 = b01 + X w13SubB * b11 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb1_deg w13SubB); linear_combination h1
  have ha1_sp : a1 = a01 + X w13SubB * a11 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha1_deg w13SubB); linear_combination h1
  have hb1_ne : b1 ≠ 0 := fun h0 ↦ hB20_ne (by change B₂0 = 0; rw [hB20_fac, h0, mul_zero])
  have ha10_ne : a10 ≠ 0 := fun h0 ↦ hA001_y2_ne (by show a0 = 0; rw [ha0_fac, h0, mul_zero])
  have hB₂_y2 : evalZeroVar (w3Sub 2) B₂ = 0 := by
    have h1 := congrArg (evalZeroVar (w3Sub 2)) hrel_w
    rw [map_mul, map_mul, hB20_y2, zero_mul] at h1
    have hB21_y2 : evalZeroVar (w3Sub 2) (pderiv w23SubB B₂) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_right hA001_y2_ne
    have h2 := congrArg (evalZeroVar (w3Sub 2)) (eq_X_mul_pderiv_add_evalZeroVar (hB₂_deg w23SubB))
    simp only [map_add, map_mul, evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 2), hB21_y2,
      show evalZeroVar (w3Sub 2) (evalZeroVar w23SubB B₂) = 0 from hB20_y2,
      mul_zero, add_zero] at h2
    exact h2
  have hB1_y2 : evalZeroVar (w3Sub 2) B₁ = 0 := by rw [hB1_eq, map_mul, hB₂_y2, mul_zero]
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg h)
  -- Membership non-occurrence facts for `b01, b11, a10, a01, a11`.
  have hb01_y0 : w3Sub 0 ∉ b01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)
  have hb01_y1 : w3Sub 1 ∉ b01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1)
  have hb01_y2 : w3Sub 2 ∉ b01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 2)))
  have hb01_w23 : w23SubB ∉ b01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_w23)
  have hb01_w13 : w13SubB ∉ b01.vars := notMem_vars_evalZeroVar w13SubB b1
  have hb11_y0 : w3Sub 0 ∉ b11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)
  have hb11_y1 : w3Sub 1 ∉ b11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1)
  have hb11_y2 : w3Sub 2 ∉ b11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 2)))
  have hb11_w23 : w23SubB ∉ b11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_w23)
  have hb11_w13 : w13SubB ∉ b11.vars := notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w13SubB)
  have ha10_y0 : w3Sub 0 ∉ a10.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0)
  have ha10_y1 : w3Sub 1 ∉ a10.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y1)
  have ha10_y2 : w3Sub 2 ∉ a10.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 2) A₀01)
  have ha10_w23 : w23SubB ∉ a10.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_w23)
  have ha10_w13 : w13SubB ∉ a10.vars := notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w13SubB)
  have ha01_y0 : w3Sub 0 ∉ a01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0)
  have ha01_y1 : w3Sub 1 ∉ a01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1)
  have ha01_y2 : w3Sub 2 ∉ a01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 2)))
  have ha01_w23 : w23SubB ∉ a01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_w23)
  have ha01_w13 : w13SubB ∉ a01.vars := notMem_vars_evalZeroVar w13SubB a1
  have ha11_y0 : w3Sub 0 ∉ a11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0)
  have ha11_y1 : w3Sub 1 ∉ a11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1)
  have ha11_y2 : w3Sub 2 ∉ a11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 2)))
  have ha11_w23 : w23SubB ∉ a11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_w23)
  have ha11_w13 : w13SubB ∉ a11.vars := notMem_vars_pderiv_of_degreeOf_le_one (ha1_deg w13SubB)
  -- Vertex coordinates.
  let e03 : InitialVertex 4 := edgeY5 0 3 (by decide)
  let e13 : InitialVertex 4 := edgeY5 1 3 (by decide)
  let e_s : InitialVertex 4 := edgeY5 0 2 (by decide)
  let e12 : InitialVertex 4 := edgeY5 1 2 (by decide)
  let e23 : InitialVertex 4 := edgeY5 2 3 (by decide)
  have he03_L0 : e03 = lowerInitSub 0 (w3Sub 2) := by decide
  have he03_L3 : e03 = lowerInitSub 3 (w3Sub 0) := by decide
  have he13_L1 : e13 = lowerInitSub 1 (w3Sub 2) := by decide
  have he13_L3 : e13 = lowerInitSub 3 (w3Sub 1) := by decide
  have he03_bit1 : e03.1 1 = true := by decide
  have he13_bit0 : e13.1 0 = true := by decide
  have hw13_U1 : Cube.weight (Fin.insertNth 1 true w13SubB.1) < 4 ∧ upperInitSub 1 w13SubB = e03 := by decide
  have hw13_U0 : Cube.weight (Fin.insertNth 0 true w13SubB.1) < 4 ∧ upperInitSub 0 w13SubB = e13 := by decide
  have hU1_e03_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy2 : w3Sub 2 ∉ Q.vars)
      (hQw : w13SubB ∉ Q.vars) (b : InitialData 4 K) (s : K) :
      eval (upperProf P (update b e03 s) 1) Q = eval (upperProf P b 1) Q := by
    refine eval_upperProf_update_indep hMA 1 e03 Q (fun u hu hw heq ↦ ?_) (fun m hm hmem ↦ ?_) b s
    · exact hQw (by
        have h2 : u = w13SubB := eq_of_insertNth_eq_upperInitSub 1 u w13SubB _ hw13_U1.1 heq hw13_U1.2
        rwa [← h2])
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hQy0 (by rwa [show upSlot 1 0 = w3Sub 0 by decide] at hmem))
      · exact False.elim (hm rfl)
      · exact by decide
      · exact False.elim (hQy2 (by rwa [show upSlot 1 3 = w3Sub 2 by decide] at hmem))
      · exact by decide
  have hU3_e03_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (b : InitialData 4 K) (s : K) :
      eval (upperProf P (update b e03 s) 3) Q = eval (upperProf P b 3) Q := by
    refine eval_upperProf_update_indep hMA 3 e03 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b s
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 3) heq
      simp only [Fin.insertNth_apply_same] at h1
      exact Bool.noConfusion (h1.trans (by decide : e03.1 3 = false))
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hQy0 (by rwa [show upSlot 3 0 = w3Sub 0 by decide] at hmem))
      · exact by decide
      · exact by decide
      · exact False.elim (hm rfl)
      · exact by decide
  have hU0_e03_ind (Q : MvPolynomial NonTop4 K) (hQy2 : w3Sub 2 ∉ Q.vars) (b : InitialData 4 K) (s : K) :
      eval (upperProf P (update b e03 s) 0) Q = eval (upperProf P b 0) Q := by
    refine eval_upperProf_update_indep hMA 0 e03 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b s
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
      simp only [Fin.insertNth_apply_same] at h1
      exact Bool.noConfusion (h1.trans (by decide : e03.1 0 = false))
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hm rfl)
      · exact by decide
      · exact by decide
      · exact False.elim (hQy2 (by rwa [show upSlot 0 3 = w3Sub 2 by decide] at hmem))
      · exact by decide
  have hU1_e13_ind (Q : MvPolynomial NonTop4 K) (hQy2 : w3Sub 2 ∉ Q.vars) (b : InitialData 4 K) (t : K) :
      eval (upperProf P (update b e13 t) 1) Q = eval (upperProf P b 1) Q := by
    refine eval_upperProf_update_indep hMA 1 e13 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b t
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
      simp only [Fin.insertNth_apply_same] at h1
      exact Bool.noConfusion (h1.trans (by decide : e13.1 1 = false))
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact by decide
      · exact False.elim (hm rfl)
      · exact by decide
      · exact False.elim (hQy2 (by rwa [show upSlot 1 3 = w3Sub 2 by decide] at hmem))
      · exact by decide
  have hU3_e13_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (b : InitialData 4 K) (t : K) :
      eval (upperProf P (update b e13 t) 3) Q = eval (upperProf P b 3) Q := by
    refine eval_upperProf_update_indep hMA 3 e13 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b t
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 3) heq
      simp only [Fin.insertNth_apply_same] at h1
      exact Bool.noConfusion (h1.trans (by decide : e13.1 3 = false))
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact by decide
      · exact False.elim (hQy1 (by rwa [show upSlot 3 1 = w3Sub 1 by decide] at hmem))
      · exact by decide
      · exact False.elim (hm rfl)
      · exact by decide
  -- **Step 1 (`b01 ≠ 0`):** From `(E2)` (`r = 3`) at `t = e13 → 0` (`t^1`), then `s = e03 → 0` (`s^1`).
  have hb01_ne : b01 ≠ 0 := by
    intro hb01_0
    have hb1_fac : b1 = X w13SubB * b11 := by rw [hb1_sp, hb01_0, zero_add]
    let G1 : MvPolynomial (InitialVertex 4) K :=
      X e03 * rename (lowerInitSub 3) A₁_y10 * rename (lowerInitSub 3) B₂ *
      rename (lowerInitSub 0) a0 * rename (lowerInitSub 1) b1 *
      clearedUpperEval P 3 B₂0 * clearedUpperEval P 1 a10 * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG1 : G1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (MvPolynomial.X_ne_zero e03) (rename_lowerInitSub_ne_zero 3 hA₁_y10_ne))
        (rename_lowerInitSub_ne_zero 3 hB₂_ne)) (rename_lowerInitSub_ne_zero 0 hA001_y2_ne))
        (rename_lowerInitSub_ne_zero 1 hb1_ne)) (clearedUpperEval_ne_zero h 3 hB₂0_deg hB20_ne))
        (clearedUpperEval_ne_zero h 1 ha10_deg ha10_ne)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG1
    simp only [G1, map_mul, map_prod, eval_X, eval_rename] at ha
    have hae03 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
    have haA10_3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
    have haa0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
    have hab1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haB20_3 : eval (upperProf P a 3) B₂0 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      rw [eval_clearedUpperEval 3 hB₂0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haa10_1 : eval (upperProf P a 1) a10 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 1 ha10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have ht1_id (s : K) (hs : s ≠ 0) (hsA : ∀ m : Fin 5, eval (update a e03 s) (lowerA4 (polyFn P) m) ≠ 0) :
        eval (a ∘ lowerInitSub 3) A₁_y10 * eval (a ∘ lowerInitSub 1) b1 *
            (eval (a ∘ lowerInitSub 0) a0 + s * eval (a ∘ lowerInitSub 0) a1) *
            eval (upperProf P a 3) B₂0 * (s * eval (upperProf P a 1) a10) +
          eval (a ∘ lowerInitSub 3) B₂ * (s * eval (upperProf P a 1) b11) *
            (s * eval (a ∘ lowerInitSub 0) b1) * eval (a ∘ lowerInitSub 1) a0 * eval (upperProf P a 3) A₁00 = 0 := by
      let b := update a e03 s
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e13 then Polynomial.X else Polynomial.C (b x)) Gbad
      have hbadP_ev (t : K) : badP.eval t = eval (update b e13 t) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e13 <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (b e13)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ hsA m) hev
      let A0p3 := eval (a ∘ lowerInitSub 3) A₀'; let B2_3 := eval (a ∘ lowerInitSub 3) B₂
      let A10_3 := eval (a ∘ lowerInitSub 3) A₁_y10; let A11_3 := eval (a ∘ lowerInitSub 3) A₁_y11
      let denp : Polynomial K := Polynomial.C (s * A10_3) + Polynomial.C (A0p3 + s * A11_3) * Polynomial.X
      let Zp : Polynomial K := -Polynomial.C (s * B2_3) * Polynomial.X
      let b1_U1 := s * eval (upperProf P a 1) b11
      let a0_U1 := s * eval (upperProf P a 1) a10
      let a1_U1 := eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11
      let a0_0 := eval (a ∘ lowerInitSub 0) a0 + s * eval (a ∘ lowerInitSub 0) a1
      let b0_0 := s * eval (a ∘ lowerInitSub 0) b1
      let Pt : Polynomial K :=
        Zp * Polynomial.C b1_U1 * (Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) b1 * a0_0 * MvPolynomial.eval (upperProf P a 3) A₀01) +
            Polynomial.C (b0_0 * MvPolynomial.eval (upperProf P a 3) A₁00) * (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) a0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) a1))) -
          Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) b1 * a0_0 * MvPolynomial.eval (upperProf P a 3) B₂0) *
            (denp * Polynomial.C a0_U1 + Zp * Polynomial.C a1_U1)
      have hPt : Pt = 0 := poly_eq_zero_of_eval_zero_outside Pt badP hbadP_ne fun t ht ↦ by
        rw [hbadP_ev] at ht; dsimp only [Gbad] at ht; rw [map_prod] at ht
        have htA : ∀ m : Fin 5, eval (update b e13 t) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp ht) m (Finset.mem_univ m)
        have hcr := hE2 3 (Or.inr (Or.inl rfl)) (update b e13 t) htA
        have hden_ne : s * A10_3 + (A0p3 + s * A11_3) * t ≠ 0 := by
          have hrA := htA 3
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 3 e13 (w3Sub 1) he13_L3 b t,
            hA_eq, hA₀_eq, hA₁_y1_sp] at hrA
          simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
            eval_update_of_notMem hA₀'_y1, eval_update_of_notMem hA₁_y10_y1, eval_update_of_notMem hA₁_y11_y1] at hrA
          have h0 : (b ∘ lowerInitSub 3) (w3Sub 0) = s := by
            change update a e03 s (lowerInitSub 3 (w3Sub 0)) = s; rw [← he03_L3, update_self]
          rw [h0, eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 A₀' hA₀'_y0 a s,
            eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 A₁_y10 hA₁_y10_y0 a s,
            eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 A₁_y11 hA₁_y11_y0 a s] at hrA
          intro h0_den; exact hrA (by dsimp only [A0p3, A10_3, A11_3] at h0_den; linear_combination h0_den)
        have hZ3t : lowerZ P id (update b e13 t) 3 = -(s * B2_3 * t) / (s * A10_3 + (A0p3 + s * A11_3) * t) := by
          rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 3 e13 (w3Sub 1) he13_L3 b t, hB_eq, hB1_eq, hA_eq, hA₀_eq, hA₁_y1_sp]
          simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
            eval_update_of_notMem hB₂_y1, eval_update_of_notMem hA₀'_y1,
            eval_update_of_notMem hA₁_y10_y1, eval_update_of_notMem hA₁_y11_y1]
          have h0 : (b ∘ lowerInitSub 3) (w3Sub 0) = s := by
            change update a e03 s (lowerInitSub 3 (w3Sub 0)) = s; rw [← he03_L3, update_self]
          rw [h0, eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 B₂ hB₂_y0 a s,
            eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 A₀' hA₀'_y0 a s,
            eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 A₁_y10 hA₁_y10_y0 a s,
            eval_update_lower_indep_of_notMem 3 e03 (w3Sub 0) he03_L3 A₁_y11 hA₁_y11_y0 a s]
          dsimp only [A0p3, B2_3, A10_3, A11_3]; ring
        have hZmul : (s * A10_3 + (A0p3 + s * A11_3) * t) * lowerZ P id (update b e13 t) 3 = -(s * B2_3 * t) := by
          rw [hZ3t]; exact mul_div_cancel₀ _ hden_ne
        have hU1w : upperProf P (update b e13 t) 1 w13SubB = s := by
          rw [upperProf_eq_of_upperInitSub _ 1 w13SubB hw13_U1.1 hw13_U1.2, update_of_ne (by decide : e03 ≠ e13)]
          dsimp only [b]; rw [update_self]
        have hU1y : upperProf P (update b e13 t) 1 (w3Sub 2) = lowerZ P id (update b e13 t) 3 := by
          rw [← show upSlot 1 3 = w3Sub 2 by decide, upperProf_upSlot P _ (by decide : (3 : Fin 5) ≠ 1)]
        have hBU1 : eval (upperProf P (update b e13 t) 1) B₂0 = lowerZ P id (update b e13 t) 3 * b1_U1 := by
          rw [hB20_fac, hb1_fac, map_mul, map_mul, eval_X, eval_X, hU1w, hU1y,
            hU1_e13_ind b11 hb11_y2 b t, hU1_e03_ind b11 hb11_y0 hb11_y2 hb11_w13 a s]
        have hAU1 : eval (upperProf P (update b e13 t) 1) A₀01 = a0_U1 + lowerZ P id (update b e13 t) 3 * a1_U1 := by
          rw [hA001_sp, ha0_fac, ha1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
            hU1_e13_ind a10 ha10_y2 b t, hU1_e13_ind a01 ha01_y2 b t, hU1_e13_ind a11 ha11_y2 b t,
            hU1_e03_ind a10 ha10_y0 ha10_y2 ha10_w13 a s,
            hU1_e03_ind a01 ha01_y0 ha01_y2 ha01_w13 a s,
            hU1_e03_ind a11 ha11_y0 ha11_y2 ha11_w13 a s]
        have hBU1' : (s * A10_3 + (A0p3 + s * A11_3) * t) * eval (upperProf P (update b e13 t) 1) B₂0 = Zp.eval t * b1_U1 := by
          rw [hBU1]; simp only [Zp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
          linear_combination b1_U1 * hZmul
        have hAU1' : (s * A10_3 + (A0p3 + s * A11_3) * t) * eval (upperProf P (update b e13 t) 1) A₀01 = denp.eval t * a0_U1 + Zp.eval t * a1_U1 := by
          rw [hAU1]; simp only [denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
          linear_combination a1_U1 * hZmul
        rw [eval_update_rename_lower_indep 0 e13 he13_bit0 b t B₂0, eval_update_rename_lower_indep 0 e13 he13_bit0 b t A₀01,
          comp_update_lowerInitSub_eq 0 e03 (w3Sub 2) he03_L0 a s,
          eval_update_linear (hB₂0_deg (w3Sub 2)), hB20_y2, map_zero, zero_add,
          eval_update_linear (hA₀01_deg (w3Sub 2)),
          comp_update_lowerInitSub_eq 1 e13 (w3Sub 2) he13_L1 b t,
          eval_update_linear (hB₂0_deg (w3Sub 2)), hB20_y2, map_zero, zero_add,
          eval_update_linear (hA₀01_deg (w3Sub 2)),
          eval_update_rename_lower_indep 1 e03 he03_bit1 a s b1,
          eval_update_rename_lower_indep 1 e03 he03_bit1 a s a0,
          eval_update_rename_lower_indep 1 e03 he03_bit1 a s a1,
          hU3_e13_ind A₀01 hA₀01_y1 b t, hU3_e13_ind A₁00 hA₁00_y1 b t, hU3_e13_ind B₂0 hB₂0_y1 b t,
          hU3_e03_ind A₀01 hA₀01_y0 a s, hU3_e03_ind A₁00 hA₁00_y0 a s, hU3_e03_ind B₂0 hB₂0_y0 a s] at hcr
        dsimp only [Pt]
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rw [← hBU1', ← hAU1']
        dsimp only [a0_0, b0_0]
        linear_combination (s * A10_3 + (A0p3 + s * A11_3) * t) * hcr
      have hc1 := congrArg (fun r' : Polynomial K ↦ r'.coeff 1) hPt
      dsimp only [Pt, denp, Zp] at hc1
      simp [Polynomial.coeff_X,
Polynomial.coeff_mul,
        Finset.Nat.antidiagonal_succ] at hc1
      have hfac : -s * (eval (a ∘ lowerInitSub 3) A₁_y10 * eval (a ∘ lowerInitSub 1) b1 * a0_0 *
            eval (upperProf P a 3) B₂0 * a0_U1 +
          eval (a ∘ lowerInitSub 3) B₂ * b1_U1 * b0_0 * eval (a ∘ lowerInitSub 1) a0 * eval (upperProf P a 3) A₁00) = 0 := by
        dsimp only [A10_3, B2_3] at hc1; linear_combination hc1
      exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hs)
    let Gbad : MvPolynomial (InitialVertex 4) K := X e03 * ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e03 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e03 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e03 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e03)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_mul, map_prod, eval_X] at hev
      exact mul_ne_zero hae03 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
    have hq := quad_coeffs_eq_zero_outside
      (0 : K)
      (eval (a ∘ lowerInitSub 3) A₁_y10 * eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 *
        eval (upperProf P a 3) B₂0 * eval (upperProf P a 1) a10)
      (eval (a ∘ lowerInitSub 3) A₁_y10 * eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a1 *
        eval (upperProf P a 3) B₂0 * eval (upperProf P a 1) a10 +
        eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 1) b11 * eval (a ∘ lowerInitSub 0) b1 *
        eval (a ∘ lowerInitSub 1) a0 * eval (upperProf P a 3) A₁00)
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_mul, map_prod, eval_X, update_self] at hs
        have h1 := ht1_id s (left_ne_zero_of_mul hs) (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)) m (Finset.mem_univ m))
        linear_combination h1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero haA10_3 hab1_1) haa0_0) haB20_3) haa10_1 hq.2.1
  -- **Step 2:** From `(E1)` at `s = e03 → 0` (`s^2`), deduce `b11(U₀) * a0(L₁) = b01(U₀) * a1(L₁)`
  -- and `pairWronskian b11 b01 w03SubB = 0`.
  have hE1_b11_b01_ev : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (upperProf P a 0) b11 * eval (a ∘ lowerInitSub 1) a0 =
        eval (upperProf P a 0) b01 * eval (a ∘ lowerInitSub 1) a1 := by
    have hpoly : clearedUpperEval P 0 b11 * rename (lowerInitSub 1) a0 -
        clearedUpperEval P 0 b01 * rename (lowerInitSub 1) a1 = 0 := by
      let G2 : MvPolynomial (InitialVertex 4) K :=
        X e03 * X e13 * rename (lowerInitSub 3) B₂ * rename (lowerInitSub 3) A₀' *
        rename (lowerInitSub 0) a0 * rename (lowerInitSub 0) b1 * rename (lowerInitSub 1) b1 *
        clearedUpperEval P 0 a10 * clearedUpperEval P 1 b01 * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have hG2 : G2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (MvPolynomial.X_ne_zero e03) (MvPolynomial.X_ne_zero e13)) (rename_lowerInitSub_ne_zero 3 hB₂_ne))
          (rename_lowerInitSub_ne_zero 3 hA₀'_ne)) (rename_lowerInitSub_ne_zero 0 hA001_y2_ne))
          (rename_lowerInitSub_ne_zero 0 hb1_ne)) (rename_lowerInitSub_ne_zero 1 hb1_ne))
          (clearedUpperEval_ne_zero h 0 ha10_deg ha10_ne)) (clearedUpperEval_ne_zero h 1 hb01_deg hb01_ne))
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G2) hG2 fun a ha ↦ ?_
      simp only [G2, map_mul, map_prod, eval_X, eval_rename] at ha
      have hae13 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))
      have haB2_3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))
      have haA0p_3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      have hab1_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have haa10_0 : eval (upperProf P a 0) a10 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        rw [eval_clearedUpperEval 0 ha10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hab01_1 : eval (upperProf P a 1) b01 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        rw [eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hU0_e13_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy2 : w3Sub 2 ∉ Q.vars)
          (hQw : w13SubB ∉ Q.vars) (b : InitialData 4 K) (t' : K) :
          eval (upperProf P (update b e13 t') 0) Q = eval (upperProf P b 0) Q := by
        refine eval_upperProf_update_indep hMA 0 e13 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b t'
        · exact hQw (by
            have h2 : u = w13SubB := eq_of_insertNth_eq_upperInitSub 0 u w13SubB _ hw13_U0.1 heq hw13_U0.2
            rwa [← h2])
        · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hm rfl)
          · exact False.elim (hQy0 (by rwa [show upSlot 0 1 = w3Sub 0 by decide] at hmem))
          · exact by decide
          · exact False.elim (hQy2 (by rwa [show upSlot 0 3 = w3Sub 2 by decide] at hmem))
          · exact by decide
      have he1_s2 (t : K) (ht : t ≠ 0) (htA : ∀ m : Fin 5, eval (update a e13 t) (lowerA4 (polyFn P) m) ≠ 0) :
          eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 *
              (eval (upperProf P a 0) b01 + t * eval (upperProf P a 0) b11) *
              (eval (a ∘ lowerInitSub 3) A₀' * eval (upperProf P a 1) a10 - eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 1) a01) -
            eval (a ∘ lowerInitSub 0) b1 * (eval (a ∘ lowerInitSub 1) a0 + t * eval (a ∘ lowerInitSub 1) a1) *
              eval (upperProf P a 0) a10 * eval (a ∘ lowerInitSub 3) A₀' * eval (upperProf P a 1) b01 = 0 := by
        let b := update a e13 t
        let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
        let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e03 then Polynomial.X else Polynomial.C (b x)) Gbad
        have hbadP_ev (s : K) : badP.eval s = eval (update b e03 s) Gbad := by
          dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
          | C c => simp
          | add f g hf hg => simp [hf, hg]
          | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e03 <;> simp [hx]
        have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
          have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (b e03)) h0
          rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
          dsimp only [Gbad] at hev; rw [map_prod] at hev
          exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ htA m) hev
        let A0p3 := eval (a ∘ lowerInitSub 3) A₀'; let B2_3 := eval (a ∘ lowerInitSub 3) B₂
        let A10_3 := eval (a ∘ lowerInitSub 3) A₁_y10; let A11_3 := eval (a ∘ lowerInitSub 3) A₁_y11
        let denp : Polynomial K := Polynomial.C (t * A0p3) + Polynomial.C (A10_3 + t * A11_3) * Polynomial.X
        let Zp : Polynomial K := -Polynomial.C (t * B2_3) * Polynomial.X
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
          have hsA : ∀ m : Fin 5, eval (update b e03 s) (lowerA4 (polyFn P) m) ≠ 0 :=
            fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
          have hcr := hE1 (update b e03 s) hsA
          have hden_ne : t * A0p3 + (A10_3 + t * A11_3) * s ≠ 0 := by
            have hrA := hsA 3
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 3 e03 (w3Sub 0) he03_L3 b s,
              hA_eq, hA₀_eq, hA₁_y1_sp] at hrA
            simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
              eval_update_of_notMem hA₀'_y0, eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0] at hrA
            have h1 : (b ∘ lowerInitSub 3) (w3Sub 1) = t := by
              change update a e13 t (lowerInitSub 3 (w3Sub 1)) = t; rw [← he13_L3, update_self]
            rw [h1, eval_update_lower_indep_of_notMem 3 e13 (w3Sub 1) he13_L3 A₀' hA₀'_y1 a t,
              eval_update_lower_indep_of_notMem 3 e13 (w3Sub 1) he13_L3 A₁_y10 hA₁_y10_y1 a t,
              eval_update_lower_indep_of_notMem 3 e13 (w3Sub 1) he13_L3 A₁_y11 hA₁_y11_y1 a t] at hrA
            intro h0_den; exact hrA (by dsimp only [A0p3, A10_3, A11_3] at h0_den; linear_combination h0_den)
          have hZ3s : lowerZ P id (update b e03 s) 3 = -(t * B2_3 * s) / (t * A0p3 + (A10_3 + t * A11_3) * s) := by
            rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 3 e03 (w3Sub 0) he03_L3 b s, hB_eq, hB1_eq, hA_eq, hA₀_eq, hA₁_y1_sp]
            simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
              eval_update_of_notMem hB₂_y0, eval_update_of_notMem hA₀'_y0,
              eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0]
            have h1 : (b ∘ lowerInitSub 3) (w3Sub 1) = t := by
              change update a e13 t (lowerInitSub 3 (w3Sub 1)) = t; rw [← he13_L3, update_self]
            rw [h1, eval_update_lower_indep_of_notMem 3 e13 (w3Sub 1) he13_L3 B₂ hB₂_y1 a t,
              eval_update_lower_indep_of_notMem 3 e13 (w3Sub 1) he13_L3 A₀' hA₀'_y1 a t,
              eval_update_lower_indep_of_notMem 3 e13 (w3Sub 1) he13_L3 A₁_y10 hA₁_y10_y1 a t,
              eval_update_lower_indep_of_notMem 3 e13 (w3Sub 1) he13_L3 A₁_y11 hA₁_y11_y1 a t]
            dsimp only [A0p3, B2_3, A10_3, A11_3]; ring
          have hZmul : (t * A0p3 + (A10_3 + t * A11_3) * s) * lowerZ P id (update b e03 s) 3 = -(t * B2_3 * s) := by
            rw [hZ3s]; exact mul_div_cancel₀ _ hden_ne
          have hU0w : upperProf P (update b e03 s) 0 w13SubB = t := by
            rw [upperProf_eq_of_upperInitSub _ 0 w13SubB hw13_U0.1 hw13_U0.2, update_of_ne (by decide : e13 ≠ e03)]
            dsimp only [b]; rw [update_self]
          have hU0y : upperProf P (update b e03 s) 0 (w3Sub 2) = lowerZ P id (update b e03 s) 3 := by
            rw [← show upSlot 0 3 = w3Sub 2 by decide, upperProf_upSlot P _ (by decide : (3 : Fin 5) ≠ 0)]
          have hU1w : upperProf P (update b e03 s) 1 w13SubB = s := by
            rw [upperProf_eq_of_upperInitSub _ 1 w13SubB hw13_U1.1 hw13_U1.2, update_self]
          have hU1y : upperProf P (update b e03 s) 1 (w3Sub 2) = lowerZ P id (update b e03 s) 3 := by
            rw [← show upSlot 1 3 = w3Sub 2 by decide, upperProf_upSlot P _ (by decide : (3 : Fin 5) ≠ 1)]
          have hBU0 : eval (upperProf P (update b e03 s) 0) B₂0 = lowerZ P id (update b e03 s) 3 * b1_U0 := by
            rw [hB20_fac, hb1_sp, map_mul, map_add, map_mul, eval_X, eval_X, hU0w, hU0y,
              hU0_e03_ind b01 hb01_y2 b s, hU0_e03_ind b11 hb11_y2 b s,
              hU0_e13_ind b01 hb01_y0 hb01_y2 hb01_w13 a t, hU0_e13_ind b11 hb11_y0 hb11_y2 hb11_w13 a t]
          have hAU0 : eval (upperProf P (update b e03 s) 0) A₀01 = a0_U0 + lowerZ P id (update b e03 s) 3 * a1_U0 := by
            rw [hA001_sp, ha0_fac, ha1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU0w, hU0y,
              hU0_e03_ind a10 ha10_y2 b s, hU0_e03_ind a01 ha01_y2 b s, hU0_e03_ind a11 ha11_y2 b s,
              hU0_e13_ind a10 ha10_y0 ha10_y2 ha10_w13 a t,
              hU0_e13_ind a01 ha01_y0 ha01_y2 ha01_w13 a t,
              hU0_e13_ind a11 ha11_y0 ha11_y2 ha11_w13 a t]
          have hBU1 : eval (upperProf P (update b e03 s) 1) B₂0 =
              lowerZ P id (update b e03 s) 3 * (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) := by
            rw [hB20_fac, hb1_sp, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
              hU1_e03_ind b01 hb01_y0 hb01_y2 hb01_w13 b s, hU1_e03_ind b11 hb11_y0 hb11_y2 hb11_w13 b s,
              hU1_e13_ind b01 hb01_y2 a t, hU1_e13_ind b11 hb11_y2 a t]
          have hAU1 : eval (upperProf P (update b e03 s) 1) A₀01 =
              s * eval (upperProf P a 1) a10 +
              lowerZ P id (update b e03 s) 3 * (eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11) := by
            rw [hA001_sp, ha0_fac, ha1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
              hU1_e03_ind a10 ha10_y0 ha10_y2 ha10_w13 b s,
              hU1_e03_ind a01 ha01_y0 ha01_y2 ha01_w13 b s,
              hU1_e03_ind a11 ha11_y0 ha11_y2 ha11_w13 b s,
              hU1_e13_ind a10 ha10_y2 a t, hU1_e13_ind a01 ha01_y2 a t, hU1_e13_ind a11 ha11_y2 a t]
          have hBU0' : (t * A0p3 + (A10_3 + t * A11_3) * s) * eval (upperProf P (update b e03 s) 0) B₂0 = Zp.eval s * b1_U0 := by
            rw [hBU0]; simp only [Zp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
            linear_combination b1_U0 * hZmul
          have hAU0' : (t * A0p3 + (A10_3 + t * A11_3) * s) * eval (upperProf P (update b e03 s) 0) A₀01 = denp.eval s * a0_U0 + Zp.eval s * a1_U0 := by
            rw [hAU0]; simp only [denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
            linear_combination a1_U0 * hZmul
          have hBU1' : (t * A0p3 + (A10_3 + t * A11_3) * s) * eval (upperProf P (update b e03 s) 1) B₂0 =
              Zp.eval s * (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) := by
            rw [hBU1]; simp only [Zp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
            linear_combination (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) * hZmul
          have hAU1' : (t * A0p3 + (A10_3 + t * A11_3) * s) * eval (upperProf P (update b e03 s) 1) A₀01 =
              s * denp.eval s * eval (upperProf P a 1) a10 +
                Zp.eval s * (eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11) := by
            rw [hAU1]; simp only [denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
            linear_combination (eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11) * hZmul
          rw [eval_update_rename_lower_indep 1 e03 he03_bit1 b s B₂0, eval_update_rename_lower_indep 1 e03 he03_bit1 b s A₀01,
            comp_update_lowerInitSub_eq 1 e13 (w3Sub 2) he13_L1 a t,
            eval_update_linear (hB₂0_deg (w3Sub 2)), hB20_y2, map_zero, zero_add,
            eval_update_linear (hA₀01_deg (w3Sub 2)),
            comp_update_lowerInitSub_eq 0 e03 (w3Sub 2) he03_L0 b s,
            eval_update_linear (hB₂0_deg (w3Sub 2)), hB20_y2, map_zero, zero_add,
            eval_update_linear (hA₀01_deg (w3Sub 2)),
            eval_update_rename_lower_indep 0 e13 he13_bit0 a t b1,
            eval_update_rename_lower_indep 0 e13 he13_bit0 a t a0,
            eval_update_rename_lower_indep 0 e13 he13_bit0 a t a1] at hcr
          dsimp only [Ps]
          simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          rw [← hBU0', ← hAU1', ← hAU0', ← hBU1']
          linear_combination (t * A0p3 + (A10_3 + t * A11_3) * s) ^ 2 * hcr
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
        have hfac : -(t ^ 3 * B2_3) *
            (eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 * b1_U0 *
                (A0p3 * eval (upperProf P a 1) a10 - B2_3 * eval (upperProf P a 1) a01) -
              eval (a ∘ lowerInitSub 0) b1 * (eval (a ∘ lowerInitSub 1) a0 + t * eval (a ∘ lowerInitSub 1) a1) *
                eval (upperProf P a 0) a10 * A0p3 * eval (upperProf P a 1) b01) = 0 := by
          dsimp only [a0_U0, A0p3, B2_3] at hc2; linear_combination hc2
        exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 ht) haB2_3))
      let Gbad : MvPolynomial (InitialVertex 4) K := X e13 * ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e13 then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (t : K) : badP.eval t = eval (update a e13 t) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e13 <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e13)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_mul, map_prod, eval_X] at hev
        exact mul_ne_zero hae13 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
      have hlin := lin_coeffs_eq_zero_outside
        (eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 * eval (upperProf P a 0) b01 *
            (eval (a ∘ lowerInitSub 3) A₀' * eval (upperProf P a 1) a10 - eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 1) a01) -
          eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a0 *
            eval (upperProf P a 0) a10 * eval (a ∘ lowerInitSub 3) A₀' * eval (upperProf P a 1) b01)
        (eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 * eval (upperProf P a 0) b11 *
            (eval (a ∘ lowerInitSub 3) A₀' * eval (upperProf P a 1) a10 - eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 1) a01) -
          eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a1 *
            eval (upperProf P a 0) a10 * eval (a ∘ lowerInitSub 3) A₀' * eval (upperProf P a 1) b01)
        badP hbadP_ne fun t ht ↦ by
          rw [hbadP_ev] at ht; dsimp only [Gbad] at ht; rw [map_mul, map_prod, eval_X, update_self] at ht
          have h1 := he1_s2 t (left_ne_zero_of_mul ht) (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht)) m (Finset.mem_univ m))
          linear_combination h1
      have helim : eval (a ∘ lowerInitSub 0) b1 * eval (upperProf P a 0) a10 *
          eval (a ∘ lowerInitSub 3) A₀' * eval (upperProf P a 1) b01 *
          (eval (upperProf P a 0) b11 * eval (a ∘ lowerInitSub 1) a0 -
            eval (upperProf P a 0) b01 * eval (a ∘ lowerInitSub 1) a1) = 0 := by
        linear_combination eval (upperProf P a 0) b01 * hlin.2 - eval (upperProf P a 0) b11 * hlin.1
      have hinner := (mul_eq_zero.mp helim).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hab1_0 haa10_0) haA0p_3) hab01_1)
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
  -- From `hE1_b11_b01_ev`, vary `e23 = (1,1,0,0,1) = U₀.w03` (`∉ L₁, ∉ L₄`, `y₀, y₁, y₂ ∉ b11, b01`) ⇒ `pairWronskian b11 b01 w03SubB = 0`!
  have hW_b11_b01 : pairWronskian b11 b01 w03SubB = 0 := by
    have hw03_U0 : Cube.weight (Fin.insertNth 0 true w03SubB.1) < 4 ∧ upperInitSub 0 w03SubB = e23 := by decide
    have he23_bit1 : e23.1 1 = true := by decide
    have hU0_e23_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
        (hQy2 : w3Sub 2 ∉ Q.vars) (hQw : w03SubB ∉ Q.vars) (b : InitialData 4 K) (s : K) :
        eval (upperProf P (update b e23 s) 0) Q = eval (upperProf P b 0) Q := by
      refine eval_upperProf_update_indep hMA 0 e23 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) b s
      · exact hQw (by
          have h2 : u = w03SubB := eq_of_insertNth_eq_upperInitSub 0 u w03SubB _ hw03_U0.1 heq hw03_U0.2
          rwa [← h2])
      · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hm rfl)
        · exact False.elim (hQy0 (by rwa [show upSlot 0 1 = w3Sub 0 by decide] at hmem))
        · exact False.elim (hQy1 (by rwa [show upSlot 0 2 = w3Sub 1 by decide] at hmem))
        · exact False.elim (hQy2 (by rwa [show upSlot 0 3 = w3Sub 2 by decide] at hmem))
        · exact by decide
    let G0 : MvPolynomial (InitialVertex 4) K := rename (lowerInitSub 1) a0 * ∏ m : Fin 5, lowerA4 (polyFn P) m
    have hG0 : G0 ≠ 0 := mul_ne_zero (rename_lowerInitSub_ne_zero 1 hA001_y2_ne) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    refine eq_zero_of_eval_upperProf_zero h 0 (pairWronskian b11 b01 w03SubB) G0 hG0 fun a ha haA ↦ ?_
    simp only [G0, map_mul, eval_rename] at ha
    have haa0_1 := left_ne_zero_of_mul ha
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e23 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e23 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e23 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e23)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    have hlin := lin_coeffs_eq_zero_outside
      (eval (upperProf P a 0) (evalZeroVar w03SubB b11) * eval (a ∘ lowerInitSub 1) a0 -
        eval (upperProf P a 0) (evalZeroVar w03SubB b01) * eval (a ∘ lowerInitSub 1) a1)
      (eval (upperProf P a 0) (pderiv w03SubB b11) * eval (a ∘ lowerInitSub 1) a0 -
        eval (upperProf P a 0) (pderiv w03SubB b01) * eval (a ∘ lowerInitSub 1) a1)
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ m : Fin 5, eval (update a e23 s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
        have hcr := hE1_b11_b01_ev (update a e23 s) hsA
        have hU0w : upperProf P (update a e23 s) 0 w03SubB = s := by
          rw [upperProf_eq_of_upperInitSub _ 0 w03SubB hw03_U0.1 hw03_U0.2, update_self]
        rw [eq_X_mul_pderiv_add_evalZeroVar (hb11_deg w03SubB), eq_X_mul_pderiv_add_evalZeroVar (hb01_deg w03SubB),
          map_add, map_mul, map_add, map_mul, eval_X, hU0w,
          hU0_e23_ind (pderiv w03SubB b11) (notMem_vars_pd_of_notMem _ _ _ hb11_y0) (notMem_vars_pd_of_notMem _ _ _ hb11_y1)
            (notMem_vars_pd_of_notMem _ _ _ hb11_y2) (notMem_vars_pderiv_of_degreeOf_le_one (hb11_deg w03SubB)) a s,
          hU0_e23_ind (evalZeroVar w03SubB b11) (notMem_vars_ez_of_notMem _ _ _ hb11_y0) (notMem_vars_ez_of_notMem _ _ _ hb11_y1)
            (notMem_vars_ez_of_notMem _ _ _ hb11_y2) (notMem_vars_evalZeroVar w03SubB b11) a s,
          hU0_e23_ind (pderiv w03SubB b01) (notMem_vars_pd_of_notMem _ _ _ hb01_y0) (notMem_vars_pd_of_notMem _ _ _ hb01_y1)
            (notMem_vars_pd_of_notMem _ _ _ hb01_y2) (notMem_vars_pderiv_of_degreeOf_le_one (hb01_deg w03SubB)) a s,
          hU0_e23_ind (evalZeroVar w03SubB b01) (notMem_vars_ez_of_notMem _ _ _ hb01_y0) (notMem_vars_ez_of_notMem _ _ _ hb01_y1)
            (notMem_vars_ez_of_notMem _ _ _ hb01_y2) (notMem_vars_evalZeroVar w03SubB b01) a s,
          eval_update_rename_lower_indep 1 e23 he23_bit1 a s a0,
          eval_update_rename_lower_indep 1 e23 he23_bit1 a s a1] at hcr
        linear_combination hcr
    have hfac : eval (a ∘ lowerInitSub 1) a0 *
        (eval (upperProf P a 0) (pderiv w03SubB b11) * eval (upperProf P a 0) (evalZeroVar w03SubB b01) -
          eval (upperProf P a 0) (evalZeroVar w03SubB b11) * eval (upperProf P a 0) (pderiv w03SubB b01)) = 0 := by
      linear_combination eval (upperProf P a 0) (evalZeroVar w03SubB b01) * hlin.2 -
        eval (upperProf P a 0) (pderiv w03SubB b01) * hlin.1
    have hinner := (mul_eq_zero.mp hfac).resolve_left haa0_1
    rw [pairWronskian, map_sub, map_mul, map_mul]
    have h11 := congrArg (MvPolynomial.eval (upperProf P a 0)) (eq_X_mul_pderiv_add_evalZeroVar (hb11_deg w03SubB))
    have h01 := congrArg (MvPolynomial.eval (upperProf P a 0)) (eq_X_mul_pderiv_add_evalZeroVar (hb01_deg w03SubB))
    simp only [map_add, map_mul] at h11 h01
    rw [h11, h01]; linear_combination hinner
  -- **Step 3:** From `(E2)` (`r = 3`) at `s = e03 → 0` (`s^1`), then vary `e_s = (0,1,0,1,1) = L₂.y₀ = U₃.w13`
  -- to deduce the `U₃-L₂` identity!
  have hU3_L2_ev : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (upperProf P a 3) b01 * eval (upperProf P a 3) a10 * eval (a ∘ lowerInitSub 2) A₁ =
        eval (a ∘ lowerInitSub 2) B₁ *
            (eval (upperProf P a 3) b01 * eval (upperProf P a 3) a11 -
              eval (upperProf P a 3) b11 * eval (upperProf P a 3) a01) +
          eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) b11 * eval (upperProf P a 3) a10 := by
    have hC3 (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
        (hae13 : a e13 ≠ 0) (haA0p3 : eval (a ∘ lowerInitSub 3) A₀' ≠ 0)
        (hab1_1 : eval (a ∘ lowerInitSub 1) b1 ≠ 0) (haa0_0 : eval (a ∘ lowerInitSub 0) a0 ≠ 0) :
        eval (a ∘ lowerInitSub 3) B₂ *
            (eval (upperProf P a 3) A₀01 * eval (upperProf P a 1) b01 -
              eval (upperProf P a 3) B₂0 * eval (upperProf P a 1) a01) +
          eval (a ∘ lowerInitSub 3) A₀' * eval (upperProf P a 3) B₂0 * eval (upperProf P a 1) a10 = 0 := by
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
      let t := a e13
      let A0p3 := eval (a ∘ lowerInitSub 3) A₀'; let B2_3 := eval (a ∘ lowerInitSub 3) B₂
      let A10_3 := eval (a ∘ lowerInitSub 3) A₁_y10; let A11_3 := eval (a ∘ lowerInitSub 3) A₁_y11
      let denp : Polynomial K := Polynomial.C (t * A0p3) + Polynomial.C (A10_3 + t * A11_3) * Polynomial.X
      let Zp : Polynomial K := -Polynomial.C (t * B2_3) * Polynomial.X
      let Ps : Polynomial K :=
        Zp * (Polynomial.C (MvPolynomial.eval (upperProf P a 1) b01) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 1) b11)) *
            (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) B₂0 * MvPolynomial.eval (upperProf P a 3) A₀01) *
                (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) a0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) a1)) +
              Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) b1 * MvPolynomial.eval (a ∘ lowerInitSub 1) A₀01 * MvPolynomial.eval (upperProf P a 3) A₁00)) -
          Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) B₂0 * MvPolynomial.eval (upperProf P a 3) B₂0) *
            (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) a0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) a1)) *
            (Polynomial.X * denp * Polynomial.C (MvPolynomial.eval (upperProf P a 1) a10) +
              Zp * (Polynomial.C (MvPolynomial.eval (upperProf P a 1) a01) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 1) a11)))
      have hPs : Ps = 0 := poly_eq_zero_of_eval_zero_outside Ps badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ m : Fin 5, eval (update a e03 s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
        have hcr := hE2 3 (Or.inr (Or.inl rfl)) (update a e03 s) hsA
        have hden_ne : t * A0p3 + (A10_3 + t * A11_3) * s ≠ 0 := by
          have hrA := hsA 3
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 3 e03 (w3Sub 0) he03_L3 a s,
            hA_eq, hA₀_eq, hA₁_y1_sp] at hrA
          simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
            eval_update_of_notMem hA₀'_y0, eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0] at hrA
          have h1 : (a ∘ lowerInitSub 3) (w3Sub 1) = t := by change a (lowerInitSub 3 (w3Sub 1)) = a e13; rw [← he13_L3]
          rw [h1] at hrA; intro h0_den; exact hrA (by dsimp only [A0p3, A10_3, A11_3] at h0_den; linear_combination h0_den)
        have hZ3s : lowerZ P id (update a e03 s) 3 = -(t * B2_3 * s) / (t * A0p3 + (A10_3 + t * A11_3) * s) := by
          rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 3 e03 (w3Sub 0) he03_L3 a s, hB_eq, hB1_eq, hA_eq, hA₀_eq, hA₁_y1_sp]
          simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
            eval_update_of_notMem hB₂_y0, eval_update_of_notMem hA₀'_y0,
            eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0]
          have h1 : (a ∘ lowerInitSub 3) (w3Sub 1) = t := by change a (lowerInitSub 3 (w3Sub 1)) = a e13; rw [← he13_L3]
          rw [h1]; dsimp only [A0p3, B2_3, A10_3, A11_3]; ring
        have hZmul : (t * A0p3 + (A10_3 + t * A11_3) * s) * lowerZ P id (update a e03 s) 3 = -(t * B2_3 * s) := by
          rw [hZ3s]; exact mul_div_cancel₀ _ hden_ne
        have hU1w : upperProf P (update a e03 s) 1 w13SubB = s := by
          rw [upperProf_eq_of_upperInitSub _ 1 w13SubB hw13_U1.1 hw13_U1.2, update_self]
        have hU1y : upperProf P (update a e03 s) 1 (w3Sub 2) = lowerZ P id (update a e03 s) 3 := by
          rw [← show upSlot 1 3 = w3Sub 2 by decide, upperProf_upSlot P _ (by decide : (3 : Fin 5) ≠ 1)]
        have hBU1 : eval (upperProf P (update a e03 s) 1) B₂0 =
            lowerZ P id (update a e03 s) 3 * (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) := by
          rw [hB20_fac, hb1_sp, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
            hU1_e03_ind b01 hb01_y0 hb01_y2 hb01_w13 a s, hU1_e03_ind b11 hb11_y0 hb11_y2 hb11_w13 a s]
        have hAU1 : eval (upperProf P (update a e03 s) 1) A₀01 =
            s * eval (upperProf P a 1) a10 +
            lowerZ P id (update a e03 s) 3 * (eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11) := by
          rw [hA001_sp, ha0_fac, ha1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
            hU1_e03_ind a10 ha10_y0 ha10_y2 ha10_w13 a s,
            hU1_e03_ind a01 ha01_y0 ha01_y2 ha01_w13 a s,
            hU1_e03_ind a11 ha11_y0 ha11_y2 ha11_w13 a s]
        have hBU1' : (t * A0p3 + (A10_3 + t * A11_3) * s) * eval (upperProf P (update a e03 s) 1) B₂0 =
            Zp.eval s * (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) := by
          rw [hBU1]; simp only [Zp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
          linear_combination (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) * hZmul
        have hAU1' : (t * A0p3 + (A10_3 + t * A11_3) * s) * eval (upperProf P (update a e03 s) 1) A₀01 =
            s * denp.eval s * eval (upperProf P a 1) a10 +
              Zp.eval s * (eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11) := by
          rw [hAU1]; simp only [denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
          linear_combination (eval (upperProf P a 1) a01 + s * eval (upperProf P a 1) a11) * hZmul
        rw [eval_update_rename_lower_indep 1 e03 he03_bit1 a s B₂0, eval_update_rename_lower_indep 1 e03 he03_bit1 a s A₀01,
          comp_update_lowerInitSub_eq 0 e03 (w3Sub 2) he03_L0 a s,
          eval_update_linear (hB₂0_deg (w3Sub 2)), hB20_y2, map_zero, zero_add,
          eval_update_linear (hA₀01_deg (w3Sub 2)),
          hU3_e03_ind A₀01 hA₀01_y0 a s, hU3_e03_ind A₁00 hA₁00_y0 a s, hU3_e03_ind B₂0 hB₂0_y0 a s] at hcr
        dsimp only [Ps]
        simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rw [← hBU1', ← hAU1']
        linear_combination (t * A0p3 + (A10_3 + t * A11_3) * s) * hcr
      have hc1 := congrArg (fun r' : Polynomial K ↦ r'.coeff 1) hPs
      dsimp only [Ps, denp, Zp] at hc1
      simp [Polynomial.coeff_X,
Polynomial.coeff_mul,
        Finset.Nat.antidiagonal_succ] at hc1
      have hB20_L1 : eval (a ∘ lowerInitSub 1) B₂0 = t * eval (a ∘ lowerInitSub 1) b1 := by
        rw [hB20_fac, map_mul, eval_X]; congr 1; change a (lowerInitSub 1 (w3Sub 2)) = a e13; rw [← he13_L1]
      rw [hB20_L1] at hc1
      have hfac : -(t ^ 2 * eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0) *
          (B2_3 * (eval (upperProf P a 3) A₀01 * eval (upperProf P a 1) b01 -
              eval (upperProf P a 3) B₂0 * eval (upperProf P a 1) a01) +
            A0p3 * eval (upperProf P a 3) B₂0 * eval (upperProf P a 1) a10) = 0 := by
        linear_combination hc1
      exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hae13) hab1_1) haa0_0))
    -- Now vary `e_s = (0,1,0,1,1) = L₂.y₀ = U₃.w13` in `hC3`!
    have hpoly :
        clearedUpperEval P 3 b01 * clearedUpperEval P 3 a10 * rename (lowerInitSub 2) A₁ -
          (rename (lowerInitSub 2) B₁ *
              (clearedUpperEval P 3 b01 * clearedUpperEval P 3 a11 -
                clearedUpperEval P 3 b11 * clearedUpperEval P 3 a01) +
            rename (lowerInitSub 2) A₀ * clearedUpperEval P 3 b11 * clearedUpperEval P 3 a10) = 0 := by
      let G3 : MvPolynomial (InitialVertex 4) K :=
        X e13 * rename (lowerInitSub 3) A₀' * rename (lowerInitSub 3) B₂ *
        rename (lowerInitSub 1) b1 * rename (lowerInitSub 0) a0 * rename (lowerInitSub 2) B₁ *
        clearedUpperEval P 1 b01 * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have hG3 : G3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (MvPolynomial.X_ne_zero e13) (rename_lowerInitSub_ne_zero 3 hA₀'_ne))
          (rename_lowerInitSub_ne_zero 3 hB₂_ne)) (rename_lowerInitSub_ne_zero 1 hb1_ne))
          (rename_lowerInitSub_ne_zero 0 hA001_y2_ne)) (rename_lowerInitSub_ne_zero 2 hB₁_ne))
          (clearedUpperEval_ne_zero h 1 hb01_deg hb01_ne)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G3) hG3 fun a ha ↦ ?_
      simp only [G3, map_mul, map_prod, eval_X, eval_rename] at ha
      have hae13 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      have haA0p3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      have haB2_3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      have hab1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
      have haa0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have haB1_2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have hab01_1 : eval (upperProf P a 1) b01 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        rw [eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hes_L2 : e_s = lowerInitSub 2 (w3Sub 0) := by decide
      have hes_bit3 : e_s.1 3 = true := by decide
      have hes_bit1 : e_s.1 1 = true := by decide
      have hes_L0 : e_s = lowerInitSub 0 (w3Sub 1) := by decide
      have hw13_U3 : Cube.weight (Fin.insertNth 3 true w13SubB.1) < 4 ∧ upperInitSub 3 w13SubB = e_s := by decide
      have hw23_U1 : Cube.weight (Fin.insertNth 1 true w23SubB.1) < 4 ∧ upperInitSub 1 w23SubB = e_s := by decide
      have hU3_es_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy2 : w3Sub 2 ∉ Q.vars)
          (hQw : w13SubB ∉ Q.vars) (s : K) :
          eval (upperProf P (update a e_s s) 3) Q = eval (upperProf P a 3) Q := by
        refine eval_upperProf_update_indep hMA 3 e_s Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
        · exact hQw (by
            have h2 : u = w13SubB := eq_of_insertNth_eq_upperInitSub 3 u w13SubB _ hw13_U3.1 heq hw13_U3.2
            rwa [← h2])
        · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hQy0 (by rwa [show upSlot 3 0 = w3Sub 0 by decide] at hmem))
          · exact by decide
          · exact False.elim (hQy2 (by rwa [show upSlot 3 2 = w3Sub 2 by decide] at hmem))
          · exact False.elim (hm rfl)
          · exact by decide
      have hU1_es_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
          (hQw : w23SubB ∉ Q.vars) (s : K) :
          eval (upperProf P (update a e_s s) 1) Q = eval (upperProf P a 1) Q := by
        refine eval_upperProf_update_indep hMA 1 e_s Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
        · exact hQw (by
            have h2 : u = w23SubB := eq_of_insertNth_eq_upperInitSub 1 u w23SubB _ hw23_U1.1 heq hw23_U1.2
            rwa [← h2])
        · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hQy0 (by rwa [show upSlot 1 0 = w3Sub 0 by decide] at hmem))
          · exact False.elim (hm rfl)
          · exact False.elim (hQy1 (by rwa [show upSlot 1 2 = w3Sub 1 by decide] at hmem))
          · exact by decide
          · exact by decide
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP0 : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e_s then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP0_ev (s : K) : badP0.eval s = eval (update a e_s s) Gbad := by
        dsimp only [badP0]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e_s <;> simp [hx]
      have hbadP0_ne : badP0 ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e_s)) h0
        rw [hbadP0_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
      let badP : Polynomial K := Polynomial.X * badP0
      have hbadP_ne : badP ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hbadP0_ne
      let K_val : K :=
        (eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 1) a01 -
          eval (a ∘ lowerInitSub 3) A₀' * eval (upperProf P a 1) a10) /
          (eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 1) b01)
      have hB2b01_ne : eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 1) b01 ≠ 0 := mul_ne_zero haB2_3 hab01_1
      have hlin := lin_coeffs_eq_zero_outside
        (eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) a10 +
          eval (a ∘ lowerInitSub 2) B₁ * (K_val * eval (upperProf P a 3) b01 - eval (upperProf P a 3) a01))
        (eval (a ∘ lowerInitSub 2) A₁ * eval (upperProf P a 3) a10 +
          eval (a ∘ lowerInitSub 2) B₁ * (K_val * eval (upperProf P a 3) b11 - eval (upperProf P a 3) a11))
        badP hbadP_ne fun s hs ↦ by
          dsimp only [badP] at hs; rw [Polynomial.eval_mul, Polynomial.eval_X, hbadP0_ev] at hs
          have hs0 : s ≠ 0 := left_ne_zero_of_mul hs
          have hsA : ∀ m : Fin 5, eval (update a e_s s) (lowerA4 (polyFn P) m) ≠ 0 := by
            have h1 := right_ne_zero_of_mul hs; dsimp only [Gbad] at h1; rw [map_prod] at h1
            exact fun m ↦ (Finset.prod_ne_zero_iff.mp h1) m (Finset.mem_univ m)
          have hae13' : update a e_s s e13 ≠ 0 := by rw [update_of_ne (by decide : e13 ≠ e_s)]; exact hae13
          have haA0p3' : eval (update a e_s s ∘ lowerInitSub 3) A₀' ≠ 0 := by
            rw [eval_update_rename_lower_indep 3 e_s hes_bit3 a s A₀']; exact haA0p3
          have hab1_1' : eval (update a e_s s ∘ lowerInitSub 1) b1 ≠ 0 := by
            rw [eval_update_rename_lower_indep 1 e_s hes_bit1 a s b1]; exact hab1_1
          have haa0_0' : eval (update a e_s s ∘ lowerInitSub 0) a0 ≠ 0 := by
            rw [eval_update_lower_indep_of_notMem 0 e_s (w3Sub 1) hes_L0 a0
              (notMem_vars_ez_of_notMem _ _ _ hA₀01_y1) a s]; exact haa0_0
          have hc3 := hC3 (update a e_s s) hsA hae13' haA0p3' hab1_1' haa0_0'
          rw [eval_update_rename_lower_indep 3 e_s hes_bit3 a s B₂,
            eval_update_rename_lower_indep 3 e_s hes_bit3 a s A₀',
            hU1_es_ind b01 hb01_y0 hb01_y1 hb01_w23 s,
            hU1_es_ind a01 ha01_y0 ha01_y1 ha01_w23 s,
            hU1_es_ind a10 ha10_y0 ha10_y1 ha10_w23 s] at hc3
          have hden2 : eval (a ∘ lowerInitSub 2) A₀ + s * eval (a ∘ lowerInitSub 2) A₁ ≠ 0 := by
            have h2 := hsA 2
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 2 e_s (w3Sub 0) hes_L2 a s,
              hA_eq, map_add, map_mul, eval_X, update_self,
              eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0] at h2
            exact h2
          have hZ2s : lowerZ P id (update a e_s s) 2 =
              -(s * eval (a ∘ lowerInitSub 2) B₁) / (eval (a ∘ lowerInitSub 2) A₀ + s * eval (a ∘ lowerInitSub 2) A₁) := by
            rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 2 e_s (w3Sub 0) hes_L2 a s, hB_eq, hA_eq]
            simp only [map_add, map_mul, eval_X, update_self,
              eval_update_of_notMem hB₁_y0, eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0]
          have hU3w : upperProf P (update a e_s s) 3 w13SubB = s := by
            rw [upperProf_eq_of_upperInitSub _ 3 w13SubB hw13_U3.1 hw13_U3.2, update_self]
          have hU3y : upperProf P (update a e_s s) 3 (w3Sub 2) = lowerZ P id (update a e_s s) 2 := by
            rw [← show upSlot 3 2 = w3Sub 2 by decide, upperProf_upSlot P _ (by decide : (2 : Fin 5) ≠ 3)]
          have hBU3 : eval (upperProf P (update a e_s s) 3) B₂0 =
              lowerZ P id (update a e_s s) 2 * (eval (upperProf P a 3) b01 + s * eval (upperProf P a 3) b11) := by
            rw [hB20_fac, hb1_sp, map_mul, map_add, map_mul, eval_X, eval_X, hU3w, hU3y,
              hU3_es_ind b01 hb01_y0 hb01_y2 hb01_w13 s, hU3_es_ind b11 hb11_y0 hb11_y2 hb11_w13 s]
          have hAU3 : eval (upperProf P (update a e_s s) 3) A₀01 =
              s * eval (upperProf P a 3) a10 +
              lowerZ P id (update a e_s s) 2 * (eval (upperProf P a 3) a01 + s * eval (upperProf P a 3) a11) := by
            rw [hA001_sp, ha0_fac, ha1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU3w, hU3y,
              hU3_es_ind a10 ha10_y0 ha10_y2 ha10_w13 s,
              hU3_es_ind a01 ha01_y0 ha01_y2 ha01_w13 s,
              hU3_es_ind a11 ha11_y0 ha11_y2 ha11_w13 s]
          rw [hBU3, hAU3, hZ2s] at hc3
          have hK_eq : eval (upperProf P a 3) a10 * (eval (a ∘ lowerInitSub 2) A₀ + s * eval (a ∘ lowerInitSub 2) A₁) +
              eval (a ∘ lowerInitSub 2) B₁ * (K_val * (eval (upperProf P a 3) b01 + s * eval (upperProf P a 3) b11) -
                (eval (upperProf P a 3) a01 + s * eval (upperProf P a 3) a11)) = 0 := by
            have hstep : s * (eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 1) b01) *
                (eval (upperProf P a 3) a10 * (eval (a ∘ lowerInitSub 2) A₀ + s * eval (a ∘ lowerInitSub 2) A₁) +
                  eval (a ∘ lowerInitSub 2) B₁ * (K_val * (eval (upperProf P a 3) b01 + s * eval (upperProf P a 3) b11) -
                    (eval (upperProf P a 3) a01 + s * eval (upperProf P a 3) a11))) = 0 := by
              dsimp only [K_val]; field_simp [hden2, hB2b01_ne] at hc3 ⊢; linear_combination hc3
            exact (mul_eq_zero.mp hstep).resolve_left (mul_ne_zero hs0 hB2b01_ne)
          linear_combination hK_eq
      have hinner : eval (upperProf P a 3) b01 * eval (upperProf P a 3) a10 * eval (a ∘ lowerInitSub 2) A₁ -
            (eval (a ∘ lowerInitSub 2) B₁ *
                (eval (upperProf P a 3) b01 * eval (upperProf P a 3) a11 -
                  eval (upperProf P a 3) b11 * eval (upperProf P a 3) a01) +
              eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) b11 * eval (upperProf P a 3) a10) = 0 := by
        linear_combination eval (upperProf P a 3) b01 * hlin.2 - eval (upperProf P a 3) b11 * hlin.1
      simp only [map_sub, map_add, map_mul, eval_rename,
        eval_clearedUpperEval 3 hb01_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 hb11_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 ha10_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 ha01_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 ha11_deg a (fun k _ ↦ haA k)]
      linear_combination ((∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) ^ 2) * hinner
    intro a haA
    have h1 := congrArg (MvPolynomial.eval a) hpoly
    simp only [map_zero, map_sub, map_add, map_mul, eval_rename,
      eval_clearedUpperEval 3 hb01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 3 hb11_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 3 ha10_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 3 ha01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 3 ha11_deg a (fun k _ ↦ haA k)] at h1
    have hfac : ((∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) ^ 2) *
        (eval (upperProf P a 3) b01 * eval (upperProf P a 3) a10 * eval (a ∘ lowerInitSub 2) A₁ -
          (eval (a ∘ lowerInitSub 2) B₁ *
              (eval (upperProf P a 3) b01 * eval (upperProf P a 3) a11 -
                eval (upperProf P a 3) b11 * eval (upperProf P a 3) a01) +
            eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) b11 * eval (upperProf P a 3) a10)) = 0 := by
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)))
  -- **Step 4 (`w03 ∣ a10`):** Send `e12 = (1,0,0,1,1) = L₂.y₁ = U₃.w03 → 0` in `hU3_L2_ev`!
  have he12_L2 : e12 = lowerInitSub 2 (w3Sub 1) := by decide
  have hw03_U3 : Cube.weight (Fin.insertNth 3 true w03SubB.1) < 4 ∧ upperInitSub 3 w03SubB = e12 := by decide
  have hU3_e12_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
      (hQy2 : w3Sub 2 ∉ Q.vars) (hQw : w03SubB ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a e12 s) 3) Q = eval (upperProf P a 3) Q := by
    refine eval_upperProf_update_indep hMA 3 e12 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · exact hQw (by
        have h2 : u = w03SubB := eq_of_insertNth_eq_upperInitSub 3 u w03SubB _ hw03_U3.1 heq hw03_U3.2
        rwa [← h2])
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact by decide
      · exact False.elim (hQy1 (by rwa [show upSlot 3 1 = w3Sub 1 by decide] at hmem))
      · exact False.elim (hQy2 (by rwa [show upSlot 3 2 = w3Sub 2 by decide] at hmem))
      · exact False.elim (hm rfl)
      · exact by decide
  -- Helper: given `b01', b11', a10', a01', a11'` (all independent of `y₀, y₁, y₂`) satisfying the `U₃-L₂`
  -- identity, sending `e12 → 0` kills `evalZeroVar w03SubB b01' * evalZeroVar w03SubB a10' = 0`!
  have hU3_L2_e12_kill : ∀ (F0 F1 G10 G01 G11 : MvPolynomial NonTop4 K),
      (∀ v, F0.degreeOf v ≤ 1) → (∀ v, F1.degreeOf v ≤ 1) →
      (∀ v, G10.degreeOf v ≤ 1) → (∀ v, G01.degreeOf v ≤ 1) → (∀ v, G11.degreeOf v ≤ 1) →
      w3Sub 0 ∉ F0.vars → w3Sub 1 ∉ F0.vars → w3Sub 2 ∉ F0.vars →
      w3Sub 0 ∉ F1.vars → w3Sub 1 ∉ F1.vars → w3Sub 2 ∉ F1.vars →
      w3Sub 0 ∉ G10.vars → w3Sub 1 ∉ G10.vars → w3Sub 2 ∉ G10.vars →
      w3Sub 0 ∉ G01.vars → w3Sub 1 ∉ G01.vars → w3Sub 2 ∉ G01.vars →
      w3Sub 0 ∉ G11.vars → w3Sub 1 ∉ G11.vars → w3Sub 2 ∉ G11.vars →
      (∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (upperProf P a 3) F0 * eval (upperProf P a 3) G10 * eval (a ∘ lowerInitSub 2) A₁ =
          eval (a ∘ lowerInitSub 2) B₁ *
              (eval (upperProf P a 3) F0 * eval (upperProf P a 3) G11 -
                eval (upperProf P a 3) F1 * eval (upperProf P a 3) G01) +
            eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) F1 * eval (upperProf P a 3) G10) →
      evalZeroVar w03SubB F0 = 0 ∨ evalZeroVar w03SubB G10 = 0 := by
    intro F0 F1 G10 G01 G11 hF0d hF1d hG10d hG01d hG11d
      hF0y0 hF0y1 hF0y2 hF1y0 hF1y1 hF1y2 hG10y0 hG10y1 hG10y2 hG01y0 hG01y1 hG01y2 hG11y0 hG11y1 hG11y2 hrel
    by_contra hboth; push Not at hboth
    obtain ⟨hF0_ne, hG10_ne⟩ := hboth
    let G4 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 2) A₁_y10 * clearedUpperEval P 3 (evalZeroVar w03SubB F0) *
      clearedUpperEval P 3 (evalZeroVar w03SubB G10) * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG4 : G4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 2 hA₁_y10_ne)
        (clearedUpperEval_ne_zero h 3 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hF0d v)) hF0_ne))
        (clearedUpperEval_ne_zero h 3 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG10d v)) hG10_ne))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG4
    simp only [G4, map_mul, map_prod, eval_rename] at ha
    have haA10_2 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haF0 : eval (upperProf P a 3) (evalZeroVar w03SubB F0) ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      rw [eval_clearedUpperEval 3 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hF0d v)) a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    have haG10 : eval (upperProf P a 3) (evalZeroVar w03SubB G10) ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 3 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hG10d v)) a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e12 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e12 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e12 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e12)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    let f0_0 := eval (upperProf P a 3) (evalZeroVar w03SubB F0); let f0_1 := eval (upperProf P a 3) (pderiv w03SubB F0)
    let f1_0 := eval (upperProf P a 3) (evalZeroVar w03SubB F1); let f1_1 := eval (upperProf P a 3) (pderiv w03SubB F1)
    let g10_0 := eval (upperProf P a 3) (evalZeroVar w03SubB G10); let g10_1 := eval (upperProf P a 3) (pderiv w03SubB G10)
    let g01_0 := eval (upperProf P a 3) (evalZeroVar w03SubB G01); let g01_1 := eval (upperProf P a 3) (pderiv w03SubB G01)
    let g11_0 := eval (upperProf P a 3) (evalZeroVar w03SubB G11); let g11_1 := eval (upperProf P a 3) (pderiv w03SubB G11)
    let F0p : Polynomial K := Polynomial.C f0_0 + Polynomial.X * Polynomial.C f0_1
    let F1p : Polynomial K := Polynomial.C f1_0 + Polynomial.X * Polynomial.C f1_1
    let G10p : Polynomial K := Polynomial.C g10_0 + Polynomial.X * Polynomial.C g10_1
    let G01p : Polynomial K := Polynomial.C g01_0 + Polynomial.X * Polynomial.C g01_1
    let G11p : Polynomial K := Polynomial.C g11_0 + Polynomial.X * Polynomial.C g11_1
    let Ps : Polynomial K :=
      F0p * G10p * (Polynomial.C (eval (a ∘ lowerInitSub 2) A₁_y10) + Polynomial.X * Polynomial.C (eval (a ∘ lowerInitSub 2) A₁_y11)) -
        (Polynomial.X * Polynomial.C (eval (a ∘ lowerInitSub 2) B₂) * (F0p * G11p - F1p * G01p) +
          Polynomial.X * Polynomial.C (eval (a ∘ lowerInitSub 2) A₀') * F1p * G10p)
    have hPs : Ps = 0 := poly_eq_zero_of_eval_zero_outside Ps badP hbadP_ne fun s hs ↦ by
      rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
      have hsA : ∀ m : Fin 5, eval (update a e12 s) (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
      have hcr := hrel (update a e12 s) hsA
      have hU3w : upperProf P (update a e12 s) 3 w03SubB = s := by
        rw [upperProf_eq_of_upperInitSub _ 3 w03SubB hw03_U3.1 hw03_U3.2, update_self]
      have hlinU (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
          (hy0 : w3Sub 0 ∉ Q.vars) (hy1 : w3Sub 1 ∉ Q.vars) (hy2 : w3Sub 2 ∉ Q.vars) :
          eval (upperProf P (update a e12 s) 3) Q =
            eval (upperProf P a 3) (evalZeroVar w03SubB Q) + s * eval (upperProf P a 3) (pderiv w03SubB Q) := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd w03SubB)]
        rw [map_add, map_mul, eval_X, hU3w,
          hU3_e12_ind (pderiv w03SubB Q) (notMem_vars_pd_of_notMem _ _ _ hy0) (notMem_vars_pd_of_notMem _ _ _ hy1)
            (notMem_vars_pd_of_notMem _ _ _ hy2) (notMem_vars_pderiv_of_degreeOf_le_one (hQd w03SubB)) a s,
          hU3_e12_ind (evalZeroVar w03SubB Q) (notMem_vars_ez_of_notMem _ _ _ hy0) (notMem_vars_ez_of_notMem _ _ _ hy1)
            (notMem_vars_ez_of_notMem _ _ _ hy2) (notMem_vars_evalZeroVar w03SubB Q) a s]; ring
      rw [hlinU F0 hF0d hF0y0 hF0y1 hF0y2, hlinU F1 hF1d hF1y0 hF1y1 hF1y2,
        hlinU G10 hG10d hG10y0 hG10y1 hG10y2, hlinU G01 hG01d hG01y0 hG01y1 hG01y2,
        hlinU G11 hG11d hG11y0 hG11y1 hG11y2,
        comp_update_lowerInitSub_eq 2 e12 (w3Sub 1) he12_L2 a s,
        hA₁_y1_sp, hB1_eq, hA₀_eq] at hcr
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hA₁_y10_y1, eval_update_of_notMem hA₁_y11_y1,
        eval_update_of_notMem hB₂_y1, eval_update_of_notMem hA₀'_y1] at hcr
      simp only [Ps, F0p, F1p, G10p, G01p, G11p, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [f0_0, f0_1, f1_0, f1_1, g10_0, g10_1, g01_0, g01_1, g11_0, g11_1]
      linear_combination hcr
    have hc0 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) hPs
    simp only [Ps, F0p, F1p, G10p, G01p, G11p, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero, sub_zero] at hc0
    exact mul_ne_zero (mul_ne_zero haF0 haG10) haA10_2 hc0
  have ha10_w03 : evalZeroVar w03SubB a10 = 0 := by
    rcases hU3_L2_e12_kill b01 b11 a10 a01 a11 hb01_deg hb11_deg ha10_deg ha01_deg ha11_deg
      hb01_y0 hb01_y1 hb01_y2 hb11_y0 hb11_y1 hb11_y2 ha10_y0 ha10_y1 ha10_y2 ha01_y0 ha01_y1 ha01_y2
      ha11_y0 ha11_y1 ha11_y2 hU3_L2_ev with hb01_w03 | ha10_w03
    · have hb11_w03 : evalZeroVar w03SubB b11 = 0 :=
        evalZeroVar_eq_zero_of_pairWronskian_zero (hb11_deg w03SubB) (hb01_deg w03SubB) hW_b11_b01 hb01_ne hb01_w03
      set b01' := pderiv w03SubB b01; set b11' := pderiv w03SubB b11
      have hb01_fac : b01 = X w03SubB * b01' := by
        have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb01_deg w03SubB); rwa [hb01_w03, add_zero] at h1
      have hb11_fac : b11 = X w03SubB * b11' := by
        have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb11_deg w03SubB); rwa [hb11_w03, add_zero] at h1
      have hb01'_ne : b01' ≠ 0 := fun h0 ↦ hb01_ne (by show b01 = 0; rw [hb01_fac, h0, mul_zero])
      have hrel' : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
          eval (upperProf P a 3) b01' * eval (upperProf P a 3) a10 * eval (a ∘ lowerInitSub 2) A₁ =
            eval (a ∘ lowerInitSub 2) B₁ *
                (eval (upperProf P a 3) b01' * eval (upperProf P a 3) a11 -
                  eval (upperProf P a 3) b11' * eval (upperProf P a 3) a01) +
              eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) b11' * eval (upperProf P a 3) a10 := by
        have hpoly : clearedUpperEval P 3 b01' * clearedUpperEval P 3 a10 * rename (lowerInitSub 2) A₁ -
            (rename (lowerInitSub 2) B₁ *
                (clearedUpperEval P 3 b01' * clearedUpperEval P 3 a11 -
                  clearedUpperEval P 3 b11' * clearedUpperEval P 3 a01) +
              rename (lowerInitSub 2) A₀ * clearedUpperEval P 3 b11' * clearedUpperEval P 3 a10) = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := X e12 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
            (mul_ne_zero (MvPolynomial.X_ne_zero e12) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
          rw [map_mul, eval_X, map_prod] at ha
          have hae12 := left_ne_zero_of_mul ha
          have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
            fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
          have hcr := hU3_L2_ev a haA
          have hU3w : upperProf P a 3 w03SubB = a e12 := by
            rw [upperProf_eq_of_upperInitSub a 3 w03SubB hw03_U3.1 hw03_U3.2]
          rw [hb01_fac, hb11_fac] at hcr; simp only [map_mul, eval_X, hU3w] at hcr
          have hfac : a e12 * (eval (upperProf P a 3) b01' * eval (upperProf P a 3) a10 * eval (a ∘ lowerInitSub 2) A₁ -
              (eval (a ∘ lowerInitSub 2) B₁ *
                  (eval (upperProf P a 3) b01' * eval (upperProf P a 3) a11 -
                    eval (upperProf P a 3) b11' * eval (upperProf P a 3) a01) +
                eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) b11' * eval (upperProf P a 3) a10)) = 0 := by
            linear_combination hcr
          have hinner := (mul_eq_zero.mp hfac).resolve_left hae12
          have hb01'_deg : ∀ v, b01'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01_deg v)
          have hb11'_deg : ∀ v, b11'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11_deg v)
          simp only [map_sub, map_add, map_mul, eval_rename,
            eval_clearedUpperEval 3 hb01'_deg a (fun k _ ↦ haA k),
            eval_clearedUpperEval 3 hb11'_deg a (fun k _ ↦ haA k),
            eval_clearedUpperEval 3 ha10_deg a (fun k _ ↦ haA k),
            eval_clearedUpperEval 3 ha01_deg a (fun k _ ↦ haA k),
            eval_clearedUpperEval 3 ha11_deg a (fun k _ ↦ haA k)]
          linear_combination ((∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) ^ 2) * hinner
        intro a haA
        have h1 := congrArg (MvPolynomial.eval a) hpoly
        have hb01'_deg : ∀ v, b01'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01_deg v)
        have hb11'_deg : ∀ v, b11'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11_deg v)
        simp only [map_zero, map_sub, map_add, map_mul, eval_rename,
          eval_clearedUpperEval 3 hb01'_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 hb11'_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 ha10_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 ha01_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 ha11_deg a (fun k _ ↦ haA k)] at h1
        have hfac : ((∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) ^ 2) *
            (eval (upperProf P a 3) b01' * eval (upperProf P a 3) a10 * eval (a ∘ lowerInitSub 2) A₁ -
              (eval (a ∘ lowerInitSub 2) B₁ *
                  (eval (upperProf P a 3) b01' * eval (upperProf P a 3) a11 -
                    eval (upperProf P a 3) b11' * eval (upperProf P a 3) a01) +
                eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) b11' * eval (upperProf P a 3) a10)) = 0 := by
          linear_combination h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)))
      rcases hU3_L2_e12_kill b01' b11' a10 a01 a11
        (fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01_deg v))
        (fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11_deg v))
        ha10_deg ha01_deg ha11_deg
        (notMem_vars_pd_of_notMem _ _ _ hb01_y0) (notMem_vars_pd_of_notMem _ _ _ hb01_y1) (notMem_vars_pd_of_notMem _ _ _ hb01_y2)
        (notMem_vars_pd_of_notMem _ _ _ hb11_y0) (notMem_vars_pd_of_notMem _ _ _ hb11_y1) (notMem_vars_pd_of_notMem _ _ _ hb11_y2)
        ha10_y0 ha10_y1 ha10_y2 ha01_y0 ha01_y1 ha01_y2 ha11_y0 ha11_y1 ha11_y2 hrel' with h0 | h0
      · exfalso; exact hb01'_ne (by
          rwa [evalZeroVar_eq_self_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hb01_deg w03SubB))] at h0)
      · exact h0
    · exact ha10_w03
  -- **Step 5:** Show `w03 ∤ a1`, hence `u3 ∣ b01` and `u3 ∤ b11`!
  have ha1_w03_ne : evalZeroVar w03SubB a1 ≠ 0 := by
    intro ha1_w03
    have ha01_w03 : evalZeroVar w03SubB a01 = 0 := by
      have h1 := congrArg (evalZeroVar w13SubB) ha1_w03
      rw [evalZeroVar_comm, map_zero] at h1; exact h1
    have ha11_w03 : evalZeroVar w03SubB a11 = 0 := by
      have h1 := congrArg (pderiv w13SubB) ha1_w03
      rw [pderiv_evalZeroVar_of_ne (by decide : w13SubB ≠ w03SubB), map_zero] at h1; exact h1
    set a10' := pderiv w03SubB a10; set a01' := pderiv w03SubB a01; set a11' := pderiv w03SubB a11
    have ha10_fac : a10 = X w03SubB * a10' := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha10_deg w03SubB); rwa [ha10_w03, add_zero] at h1
    have ha01_fac : a01 = X w03SubB * a01' := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha01_deg w03SubB); rwa [ha01_w03, add_zero] at h1
    have ha11_fac : a11 = X w03SubB * a11' := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha11_deg w03SubB); rwa [ha11_w03, add_zero] at h1
    have ha10'_ne : a10' ≠ 0 := fun h0 ↦ ha10_ne (by rw [ha10_fac, h0, mul_zero])
    -- Cancel `e12 = U₃.w03` from `a10, a01, a11` in `hU3_L2_ev`, then apply `hU3_L2_e12_kill`!
    have hrel_a : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (upperProf P a 3) b01 * eval (upperProf P a 3) a10' * eval (a ∘ lowerInitSub 2) A₁ =
          eval (a ∘ lowerInitSub 2) B₁ *
              (eval (upperProf P a 3) b01 * eval (upperProf P a 3) a11' -
                eval (upperProf P a 3) b11 * eval (upperProf P a 3) a01') +
            eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) b11 * eval (upperProf P a 3) a10' := by
      have hpoly : clearedUpperEval P 3 b01 * clearedUpperEval P 3 a10' * rename (lowerInitSub 2) A₁ -
          (rename (lowerInitSub 2) B₁ *
              (clearedUpperEval P 3 b01 * clearedUpperEval P 3 a11' -
                clearedUpperEval P 3 b11 * clearedUpperEval P 3 a01') +
            rename (lowerInitSub 2) A₀ * clearedUpperEval P 3 b11 * clearedUpperEval P 3 a10') = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := X e12 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
          (mul_ne_zero (MvPolynomial.X_ne_zero e12) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
        rw [map_mul, eval_X, map_prod] at ha
        have hae12 := left_ne_zero_of_mul ha
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have hcr := hU3_L2_ev a haA
        have hU3w : upperProf P a 3 w03SubB = a e12 := by
          rw [upperProf_eq_of_upperInitSub a 3 w03SubB hw03_U3.1 hw03_U3.2]
        rw [ha10_fac, ha01_fac, ha11_fac] at hcr; simp only [map_mul, eval_X, hU3w] at hcr
        have hfac : a e12 * (eval (upperProf P a 3) b01 * eval (upperProf P a 3) a10' * eval (a ∘ lowerInitSub 2) A₁ -
            (eval (a ∘ lowerInitSub 2) B₁ *
                (eval (upperProf P a 3) b01 * eval (upperProf P a 3) a11' -
                  eval (upperProf P a 3) b11 * eval (upperProf P a 3) a01') +
              eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) b11 * eval (upperProf P a 3) a10')) = 0 := by
          linear_combination hcr
        have hinner := (mul_eq_zero.mp hfac).resolve_left hae12
        have ha10'_deg : ∀ v, a10'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)
        have ha01'_deg : ∀ v, a01'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha01_deg v)
        have ha11'_deg : ∀ v, a11'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha11_deg v)
        simp only [map_sub, map_add, map_mul, eval_rename,
          eval_clearedUpperEval 3 hb01_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 hb11_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 ha10'_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 ha01'_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 ha11'_deg a (fun k _ ↦ haA k)]
        linear_combination ((∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) ^ 2) * hinner
      intro a haA
      have h1 := congrArg (MvPolynomial.eval a) hpoly
      have ha10'_deg : ∀ v, a10'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)
      have ha01'_deg : ∀ v, a01'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha01_deg v)
      have ha11'_deg : ∀ v, a11'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha11_deg v)
      simp only [map_zero, map_sub, map_add, map_mul, eval_rename,
        eval_clearedUpperEval 3 hb01_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 hb11_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 ha10'_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 ha01'_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 ha11'_deg a (fun k _ ↦ haA k)] at h1
      have hfac : ((∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) ^ 2) *
          (eval (upperProf P a 3) b01 * eval (upperProf P a 3) a10' * eval (a ∘ lowerInitSub 2) A₁ -
            (eval (a ∘ lowerInitSub 2) B₁ *
                (eval (upperProf P a 3) b01 * eval (upperProf P a 3) a11' -
                  eval (upperProf P a 3) b11 * eval (upperProf P a 3) a01') +
              eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) b11 * eval (upperProf P a 3) a10')) = 0 := by
        linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)))
    have hb01_w03 : evalZeroVar w03SubB b01 = 0 := by
      rcases hU3_L2_e12_kill b01 b11 a10' a01' a11' hb01_deg hb11_deg
        (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v))
        (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha01_deg v))
        (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha11_deg v))
        hb01_y0 hb01_y1 hb01_y2 hb11_y0 hb11_y1 hb11_y2
        (notMem_vars_pd_of_notMem _ _ _ ha10_y0) (notMem_vars_pd_of_notMem _ _ _ ha10_y1) (notMem_vars_pd_of_notMem _ _ _ ha10_y2)
        (notMem_vars_pd_of_notMem _ _ _ ha01_y0) (notMem_vars_pd_of_notMem _ _ _ ha01_y1) (notMem_vars_pd_of_notMem _ _ _ ha01_y2)
        (notMem_vars_pd_of_notMem _ _ _ ha11_y0) (notMem_vars_pd_of_notMem _ _ _ ha11_y1) (notMem_vars_pd_of_notMem _ _ _ ha11_y2)
        hrel_a with h0 | h0
      · exact h0
      · exfalso; exact ha10'_ne (by
          rwa [evalZeroVar_eq_self_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (ha10_deg w03SubB))] at h0)
    have hb11_w03 : evalZeroVar w03SubB b11 = 0 :=
      evalZeroVar_eq_zero_of_pairWronskian_zero (hb11_deg w03SubB) (hb01_deg w03SubB) hW_b11_b01 hb01_ne hb01_w03
    set b01' := pderiv w03SubB b01; set b11' := pderiv w03SubB b11
    have hb01_fac : b01 = X w03SubB * b01' := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb01_deg w03SubB); rwa [hb01_w03, add_zero] at h1
    have hb11_fac : b11 = X w03SubB * b11' := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb11_deg w03SubB); rwa [hb11_w03, add_zero] at h1
    have hb01'_ne : b01' ≠ 0 := fun h0 ↦ hb01_ne (by show b01 = 0; rw [hb01_fac, h0, mul_zero])
    have hrel_ab : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (upperProf P a 3) b01' * eval (upperProf P a 3) a10' * eval (a ∘ lowerInitSub 2) A₁ =
          eval (a ∘ lowerInitSub 2) B₁ *
              (eval (upperProf P a 3) b01' * eval (upperProf P a 3) a11' -
                eval (upperProf P a 3) b11' * eval (upperProf P a 3) a01') +
            eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) b11' * eval (upperProf P a 3) a10' := by
      have hpoly : clearedUpperEval P 3 b01' * clearedUpperEval P 3 a10' * rename (lowerInitSub 2) A₁ -
          (rename (lowerInitSub 2) B₁ *
              (clearedUpperEval P 3 b01' * clearedUpperEval P 3 a11' -
                clearedUpperEval P 3 b11' * clearedUpperEval P 3 a01') +
            rename (lowerInitSub 2) A₀ * clearedUpperEval P 3 b11' * clearedUpperEval P 3 a10') = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := X e12 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
          (mul_ne_zero (MvPolynomial.X_ne_zero e12) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
        rw [map_mul, eval_X, map_prod] at ha
        have hae12 := left_ne_zero_of_mul ha
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have hcr := hrel_a a haA
        have hU3w : upperProf P a 3 w03SubB = a e12 := by
          rw [upperProf_eq_of_upperInitSub a 3 w03SubB hw03_U3.1 hw03_U3.2]
        rw [hb01_fac, hb11_fac] at hcr; simp only [map_mul, eval_X, hU3w] at hcr
        have hfac : a e12 * (eval (upperProf P a 3) b01' * eval (upperProf P a 3) a10' * eval (a ∘ lowerInitSub 2) A₁ -
            (eval (a ∘ lowerInitSub 2) B₁ *
                (eval (upperProf P a 3) b01' * eval (upperProf P a 3) a11' -
                  eval (upperProf P a 3) b11' * eval (upperProf P a 3) a01') +
              eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) b11' * eval (upperProf P a 3) a10')) = 0 := by
          linear_combination hcr
        have hinner := (mul_eq_zero.mp hfac).resolve_left hae12
        have hb01'_deg : ∀ v, b01'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01_deg v)
        have hb11'_deg : ∀ v, b11'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11_deg v)
        have ha10'_deg : ∀ v, a10'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)
        have ha01'_deg : ∀ v, a01'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha01_deg v)
        have ha11'_deg : ∀ v, a11'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha11_deg v)
        simp only [map_sub, map_add, map_mul, eval_rename,
          eval_clearedUpperEval 3 hb01'_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 hb11'_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 ha10'_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 ha01'_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 3 ha11'_deg a (fun k _ ↦ haA k)]
        linear_combination ((∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) ^ 2) * hinner
      intro a haA
      have h1 := congrArg (MvPolynomial.eval a) hpoly
      have hb01'_deg : ∀ v, b01'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01_deg v)
      have hb11'_deg : ∀ v, b11'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11_deg v)
      have ha10'_deg : ∀ v, a10'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)
      have ha01'_deg : ∀ v, a01'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha01_deg v)
      have ha11'_deg : ∀ v, a11'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha11_deg v)
      simp only [map_zero, map_sub, map_add, map_mul, eval_rename,
        eval_clearedUpperEval 3 hb01'_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 hb11'_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 ha10'_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 ha01'_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 ha11'_deg a (fun k _ ↦ haA k)] at h1
      have hfac : ((∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) ^ 2) *
          (eval (upperProf P a 3) b01' * eval (upperProf P a 3) a10' * eval (a ∘ lowerInitSub 2) A₁ -
            (eval (a ∘ lowerInitSub 2) B₁ *
                (eval (upperProf P a 3) b01' * eval (upperProf P a 3) a11' -
                  eval (upperProf P a 3) b11' * eval (upperProf P a 3) a01') +
              eval (a ∘ lowerInitSub 2) A₀ * eval (upperProf P a 3) b11' * eval (upperProf P a 3) a10')) = 0 := by
        linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)))
    rcases hU3_L2_e12_kill b01' b11' a10' a01' a11'
      (fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01_deg v))
      (fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11_deg v))
      (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v))
      (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha01_deg v))
      (fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha11_deg v))
      (notMem_vars_pd_of_notMem _ _ _ hb01_y0) (notMem_vars_pd_of_notMem _ _ _ hb01_y1) (notMem_vars_pd_of_notMem _ _ _ hb01_y2)
      (notMem_vars_pd_of_notMem _ _ _ hb11_y0) (notMem_vars_pd_of_notMem _ _ _ hb11_y1) (notMem_vars_pd_of_notMem _ _ _ hb11_y2)
      (notMem_vars_pd_of_notMem _ _ _ ha10_y0) (notMem_vars_pd_of_notMem _ _ _ ha10_y1) (notMem_vars_pd_of_notMem _ _ _ ha10_y2)
      (notMem_vars_pd_of_notMem _ _ _ ha01_y0) (notMem_vars_pd_of_notMem _ _ _ ha01_y1) (notMem_vars_pd_of_notMem _ _ _ ha01_y2)
      (notMem_vars_pd_of_notMem _ _ _ ha11_y0) (notMem_vars_pd_of_notMem _ _ _ ha11_y1) (notMem_vars_pd_of_notMem _ _ _ ha11_y2)
      hrel_ab with h0 | h0
    · exact hb01'_ne (by rwa [evalZeroVar_eq_self_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hb01_deg w03SubB))] at h0)
    · exact ha10'_ne (by rwa [evalZeroVar_eq_self_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (ha10_deg w03SubB))] at h0)
  -- Send `v5 = (1,0,0,0,1) = L₁.w03 = U₀.u3 → 0` in `hE1_b11_b01_ev` to prove `u3 ∣ b01` and `u3 ∤ b11`!
  let v5 : InitialVertex 4 := lowerInitSub 1 w03SubB
  have hv5_L1 : v5 = lowerInitSub 1 w03SubB := rfl
  have hu3_U0 : Cube.weight (Fin.insertNth 0 true u3SubB.1) < 4 ∧ upperInitSub 0 u3SubB = v5 := by decide
  have hU0_v5_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
      (hQy2 : w3Sub 2 ∉ Q.vars) (hQu : u3SubB ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a v5 s) 0) Q = eval (upperProf P a 0) Q := by
    refine eval_upperProf_update_indep hMA 0 v5 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · exact hQu (by
        have h2 : u = u3SubB := eq_of_insertNth_eq_upperInitSub 0 u u3SubB _ hu3_U0.1 heq hu3_U0.2
        rwa [← h2])
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hm rfl)
      · exact False.elim (hQy0 (by rwa [show upSlot 0 1 = w3Sub 0 by decide] at hmem))
      · exact False.elim (hQy1 (by rwa [show upSlot 0 2 = w3Sub 1 by decide] at hmem))
      · exact False.elim (hQy2 (by rwa [show upSlot 0 3 = w3Sub 2 by decide] at hmem))
      · exact by decide
  have ha0_w03 : evalZeroVar w03SubB a0 = 0 := by rw [ha0_fac, map_mul, ha10_w03, mul_zero]
  have hv5_kill : ∀ (F1 F0 : MvPolynomial NonTop4 K),
      (∀ v, F1.degreeOf v ≤ 1) → (∀ v, F0.degreeOf v ≤ 1) →
      w3Sub 0 ∉ F1.vars → w3Sub 1 ∉ F1.vars → w3Sub 2 ∉ F1.vars →
      w3Sub 0 ∉ F0.vars → w3Sub 1 ∉ F0.vars → w3Sub 2 ∉ F0.vars →
      (∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (upperProf P a 0) F1 * eval (a ∘ lowerInitSub 1) a0 =
          eval (upperProf P a 0) F0 * eval (a ∘ lowerInitSub 1) a1) →
      evalZeroVar u3SubB F0 = 0 := by
    intro F1 F0 hF1d hF0d hF1y0 hF1y1 hF1y2 hF0y0 hF0y1 hF0y2 hrel
    by_contra hF0_ne
    let G5 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 1) (evalZeroVar w03SubB a1) * clearedUpperEval P 0 (evalZeroVar u3SubB F0) *
      (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG5 : G5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 1 ha1_w03_ne)
        (clearedUpperEval_ne_zero h 0 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hF0d v)) hF0_ne))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG5
    simp only [G5, map_mul, map_prod, eval_rename] at ha
    have haa1 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haF0 : eval (upperProf P a 0) (evalZeroVar u3SubB F0) ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 0 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hF0d v)) a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = v5 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a v5 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = v5 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a v5)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    let Ps : Polynomial K :=
      (Polynomial.C (eval (upperProf P a 0) (evalZeroVar u3SubB F1)) + Polynomial.X * Polynomial.C (eval (upperProf P a 0) (pderiv u3SubB F1))) *
          (Polynomial.X * Polynomial.C (eval (a ∘ lowerInitSub 1) (pderiv w03SubB a0))) -
        (Polynomial.C (eval (upperProf P a 0) (evalZeroVar u3SubB F0)) + Polynomial.X * Polynomial.C (eval (upperProf P a 0) (pderiv u3SubB F0))) *
          (Polynomial.C (eval (a ∘ lowerInitSub 1) (evalZeroVar w03SubB a1)) + Polynomial.X * Polynomial.C (eval (a ∘ lowerInitSub 1) (pderiv w03SubB a1)))
    have hPs : Ps = 0 := poly_eq_zero_of_eval_zero_outside Ps badP hbadP_ne fun s hs ↦ by
      rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
      have hsA : ∀ m : Fin 5, eval (update a v5 s) (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
      have hcr := hrel (update a v5 s) hsA
      have hU0u : upperProf P (update a v5 s) 0 u3SubB = s := by
        rw [upperProf_eq_of_upperInitSub _ 0 u3SubB hu3_U0.1 hu3_U0.2, update_self]
      have hlinU (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
          (hy0 : w3Sub 0 ∉ Q.vars) (hy1 : w3Sub 1 ∉ Q.vars) (hy2 : w3Sub 2 ∉ Q.vars) :
          eval (upperProf P (update a v5 s) 0) Q =
            eval (upperProf P a 0) (evalZeroVar u3SubB Q) + s * eval (upperProf P a 0) (pderiv u3SubB Q) := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd u3SubB)]
        rw [map_add, map_mul, eval_X, hU0u,
          hU0_v5_ind (pderiv u3SubB Q) (notMem_vars_pd_of_notMem _ _ _ hy0) (notMem_vars_pd_of_notMem _ _ _ hy1)
            (notMem_vars_pd_of_notMem _ _ _ hy2) (notMem_vars_pderiv_of_degreeOf_le_one (hQd u3SubB)) a s,
          hU0_v5_ind (evalZeroVar u3SubB Q) (notMem_vars_ez_of_notMem _ _ _ hy0) (notMem_vars_ez_of_notMem _ _ _ hy1)
            (notMem_vars_ez_of_notMem _ _ _ hy2) (notMem_vars_evalZeroVar u3SubB Q) a s]; ring
      rw [hlinU F1 hF1d hF1y0 hF1y1 hF1y2, hlinU F0 hF0d hF0y0 hF0y1 hF0y2,
        comp_update_lowerInitSub_eq 1 v5 w03SubB hv5_L1 a s,
        eval_update_linear (ha0_deg w03SubB), ha0_w03, map_zero, zero_add,
        eval_update_linear (ha1_deg w03SubB)] at hcr
      simp only [Ps, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination hcr
    have hc0 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) hPs
    simp only [Ps, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, zero_mul, mul_zero, add_zero, zero_sub, neg_eq_zero] at hc0
    exact mul_ne_zero haF0 haa1 hc0
  have hb01_u3 : evalZeroVar u3SubB b01 = 0 :=
    hv5_kill b11 b01 hb11_deg hb01_deg hb11_y0 hb11_y1 hb11_y2 hb01_y0 hb01_y1 hb01_y2 hE1_b11_b01_ev
  have hb11_u3_ne : evalZeroVar u3SubB b11 ≠ 0 := by
    intro hb11_u3
    set b01'' := pderiv u3SubB b01; set b11'' := pderiv u3SubB b11
    have hb01_fac : b01 = X u3SubB * b01'' := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb01_deg u3SubB); rwa [hb01_u3, add_zero] at h1
    have hb11_fac : b11 = X u3SubB * b11'' := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb11_deg u3SubB); rwa [hb11_u3, add_zero] at h1
    have hb01''_ne : b01'' ≠ 0 := fun h0 ↦ hb01_ne (by rw [hb01_fac, h0, mul_zero])
    have hrel'' : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (upperProf P a 0) b11'' * eval (a ∘ lowerInitSub 1) a0 =
          eval (upperProf P a 0) b01'' * eval (a ∘ lowerInitSub 1) a1 := by
      have hpoly : clearedUpperEval P 0 b11'' * rename (lowerInitSub 1) a0 -
          clearedUpperEval P 0 b01'' * rename (lowerInitSub 1) a1 = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := X v5 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
          (mul_ne_zero (MvPolynomial.X_ne_zero v5) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
        rw [map_mul, eval_X, map_prod] at ha
        have hav5 := left_ne_zero_of_mul ha
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have hcr := hE1_b11_b01_ev a haA
        have hU0u : upperProf P a 0 u3SubB = a v5 := by rw [upperProf_eq_of_upperInitSub a 0 u3SubB hu3_U0.1 hu3_U0.2]
        rw [hb01_fac, hb11_fac] at hcr; simp only [map_mul, eval_X, hU0u] at hcr
        have hfac : a v5 * (eval (upperProf P a 0) b11'' * eval (a ∘ lowerInitSub 1) a0 -
            eval (upperProf P a 0) b01'' * eval (a ∘ lowerInitSub 1) a1) = 0 := by linear_combination hcr
        have hinner := (mul_eq_zero.mp hfac).resolve_left hav5
        have hb11''_deg : ∀ v, b11''.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11_deg v)
        have hb01''_deg : ∀ v, b01''.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01_deg v)
        simp only [map_sub, map_mul, eval_rename,
          eval_clearedUpperEval 0 hb11''_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 0 hb01''_deg a (fun k _ ↦ haA k)]
        linear_combination (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) * hinner
      intro a haA
      have h1 := congrArg (MvPolynomial.eval a) hpoly
      have hb11''_deg : ∀ v, b11''.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11_deg v)
      have hb01''_deg : ∀ v, b01''.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01_deg v)
      simp only [map_zero, map_sub, map_mul, eval_rename,
        eval_clearedUpperEval 0 hb11''_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 0 hb01''_deg a (fun k _ ↦ haA k)] at h1
      have hfac : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
          (eval (upperProf P a 0) b11'' * eval (a ∘ lowerInitSub 1) a0 -
            eval (upperProf P a 0) b01'' * eval (a ∘ lowerInitSub 1) a1) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k))
    have h0 := hv5_kill b11'' b01''
      (fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11_deg v))
      (fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01_deg v))
      (notMem_vars_pd_of_notMem _ _ _ hb11_y0) (notMem_vars_pd_of_notMem _ _ _ hb11_y1) (notMem_vars_pd_of_notMem _ _ _ hb11_y2)
      (notMem_vars_pd_of_notMem _ _ _ hb01_y0) (notMem_vars_pd_of_notMem _ _ _ hb01_y1) (notMem_vars_pd_of_notMem _ _ _ hb01_y2)
      hrel''
    exact hb01''_ne (by rwa [evalZeroVar_eq_self_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hb01_deg u3SubB))] at h0)
  -- **Step 6 (Final Kill):** Send `e23 = (1,1,0,0,1) = L₂.y₂ → 0` in `hU3_L2_ev` (kills `B₁(L₂)`!),
  -- cancel `a10(U₃)`, then send `w0v = (0,0,0,1,1) = L₂.w23 = U₃.u3 → 0`!
  have he23_L2 : e23 = lowerInitSub 2 (w3Sub 2) := by decide
  have hU3_e23_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
      (hQy2 : w3Sub 2 ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a e23 s) 3) Q = eval (upperProf P a 3) Q := by
    refine eval_upperProf_update_indep hMA 3 e23 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 3) heq
      simp only [Fin.insertNth_apply_same] at h1
      exact Bool.noConfusion (h1.trans (by decide : e23.1 3 = false))
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact by decide
      · exact by decide
      · exact False.elim (hQy2 (by rwa [show upSlot 3 2 = w3Sub 2 by decide] at hmem))
      · exact False.elim (hm rfl)
      · exact by decide
  have hL2_y2_rel : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (upperProf P a 3) b01 * eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 2) A₁) =
        eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 2) A₀) * eval (upperProf P a 3) b11 := by
    have hpoly : clearedUpperEval P 3 b01 * rename (lowerInitSub 2) (evalZeroVar (w3Sub 2) A₁) -
        rename (lowerInitSub 2) (evalZeroVar (w3Sub 2) A₀) * clearedUpperEval P 3 b11 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := clearedUpperEval P 3 a10 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
        (mul_ne_zero (clearedUpperEval_ne_zero h 3 ha10_deg ha10_ne) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
      rw [map_mul, map_prod] at ha
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have haa10_3 : eval (upperProf P a 3) a10 ≠ 0 := by
        have hcl := left_ne_zero_of_mul ha
        rw [eval_clearedUpperEval 3 ha10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e23 then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (s : K) : badP.eval s = eval (update a e23 s) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e23 <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e23)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
      have hlin := lin_coeffs_eq_zero_outside
        (eval (upperProf P a 3) b01 * eval (upperProf P a 3) a10 * eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 2) A₁) -
          eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 2) A₀) * eval (upperProf P a 3) b11 * eval (upperProf P a 3) a10)
        (eval (upperProf P a 3) b01 * eval (upperProf P a 3) a10 * eval (a ∘ lowerInitSub 2) (pderiv (w3Sub 2) A₁) -
          (eval (a ∘ lowerInitSub 2) (pderiv (w3Sub 2) B₁) *
              (eval (upperProf P a 3) b01 * eval (upperProf P a 3) a11 -
                eval (upperProf P a 3) b11 * eval (upperProf P a 3) a01) +
            eval (a ∘ lowerInitSub 2) (pderiv (w3Sub 2) A₀) * eval (upperProf P a 3) b11 * eval (upperProf P a 3) a10))
        badP hbadP_ne fun s hs ↦ by
          rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
          have hsA : ∀ m : Fin 5, eval (update a e23 s) (lowerA4 (polyFn P) m) ≠ 0 :=
            fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
          have hcr := hU3_L2_ev (update a e23 s) hsA
          rw [hU3_e23_ind b01 hb01_y0 hb01_y1 hb01_y2 a s, hU3_e23_ind b11 hb11_y0 hb11_y1 hb11_y2 a s,
            hU3_e23_ind a10 ha10_y0 ha10_y1 ha10_y2 a s, hU3_e23_ind a01 ha01_y0 ha01_y1 ha01_y2 a s,
            hU3_e23_ind a11 ha11_y0 ha11_y1 ha11_y2 a s,
            comp_update_lowerInitSub_eq 2 e23 (w3Sub 2) he23_L2 a s,
            eval_update_linear (hA₁_deg (w3Sub 2)), eval_update_linear (hB₁_deg (w3Sub 2)),
            hB1_y2, map_zero, zero_add, eval_update_linear (hA₀_deg (w3Sub 2))] at hcr
          linear_combination hcr
      have hfac : eval (upperProf P a 3) a10 *
          (eval (upperProf P a 3) b01 * eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 2) A₁) -
            eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 2) A₀) * eval (upperProf P a 3) b11) = 0 := by
        linear_combination hlin.1
      have hinner := (mul_eq_zero.mp hfac).resolve_left haa10_3
      simp only [map_sub, map_mul, eval_rename,
        eval_clearedUpperEval 3 hb01_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 3 hb11_deg a (fun k _ ↦ haA k)]
      linear_combination (∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) * hinner
    intro a haA
    have h1 := congrArg (MvPolynomial.eval a) hpoly
    simp only [map_zero, map_sub, map_mul, eval_rename,
      eval_clearedUpperEval 3 hb01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 3 hb11_deg a (fun k _ ↦ haA k)] at h1
    have hfac : (∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (eval (upperProf P a 3) b01 * eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 2) A₁) -
          eval (a ∘ lowerInitSub 2) (evalZeroVar (w3Sub 2) A₀) * eval (upperProf P a 3) b11) = 0 := by
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k))
  -- Finally send `w0v = (0,0,0,1,1) = L₂.w23 = U₃.u3 → 0` in `hL2_y2_rel`!
  let w0v : InitialVertex 4 := lowerInitSub 2 w23SubB
  have hw0v_L2 : w0v = lowerInitSub 2 w23SubB := rfl
  have hu3_U3 : Cube.weight (Fin.insertNth 3 true u3SubB.1) < 4 ∧ upperInitSub 3 u3SubB = w0v := by decide
  have hU3_w0v_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
      (hQy2 : w3Sub 2 ∉ Q.vars) (hQu : u3SubB ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a w0v s) 3) Q = eval (upperProf P a 3) Q := by
    refine eval_upperProf_update_indep hMA 3 w0v Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · exact hQu (by
        have h2 : u = u3SubB := eq_of_insertNth_eq_upperInitSub 3 u u3SubB _ hu3_U3.1 heq hu3_U3.2
        rwa [← h2])
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hQy0 (by rwa [show upSlot 3 0 = w3Sub 0 by decide] at hmem))
      · exact False.elim (hQy1 (by rwa [show upSlot 3 1 = w3Sub 1 by decide] at hmem))
      · exact False.elim (hQy2 (by rwa [show upSlot 3 2 = w3Sub 2 by decide] at hmem))
      · exact False.elim (hm rfl)
      · exact by decide
  have hA0_y2_w23_ne : evalZeroVar w23SubB (evalZeroVar (w3Sub 2) A₀) ≠ 0 := by
    rw [hA₀_eq, map_mul, evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
      map_mul, evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w23SubB), evalZeroVar_comm]
    exact mul_ne_zero (MvPolynomial.X_ne_zero (w3Sub 1)) hA001_y2_ne
  let G6 : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 2) (evalZeroVar w23SubB (evalZeroVar (w3Sub 2) A₀)) *
    clearedUpperEval P 3 (evalZeroVar u3SubB b11) * (∏ m : Fin 5, lowerA4 (polyFn P) m)
  have hG6 : G6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 2 hA0_y2_w23_ne)
      (clearedUpperEval_ne_zero h 3 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb11_deg v)) hb11_u3_ne))
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG6
  simp only [G6, map_mul, map_prod, eval_rename] at ha
  have haA0 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
    fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
  have hab11_u3 : eval (upperProf P a 3) (evalZeroVar u3SubB b11) ≠ 0 := by
    have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
    rw [eval_clearedUpperEval 3 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb11_deg v)) a (fun k _ ↦ haA k)] at hcl
    exact right_ne_zero_of_mul hcl
  let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
  let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = w0v then Polynomial.X else Polynomial.C (a x)) Gbad
  have hbadP_ev (s : K) : badP.eval s = eval (update a w0v s) Gbad := by
    dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp [hf, hg]
    | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = w0v <;> simp [hx]
  have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a w0v)) h0
    rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
    dsimp only [Gbad] at hev; rw [map_prod] at hev
    exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
  let Ps : Polynomial K :=
    (Polynomial.X * Polynomial.C (eval (upperProf P a 3) (pderiv u3SubB b01))) *
        (Polynomial.C (eval (a ∘ lowerInitSub 2) (evalZeroVar w23SubB (evalZeroVar (w3Sub 2) A₁))) +
          Polynomial.X * Polynomial.C (eval (a ∘ lowerInitSub 2) (pderiv w23SubB (evalZeroVar (w3Sub 2) A₁)))) -
      (Polynomial.C (eval (a ∘ lowerInitSub 2) (evalZeroVar w23SubB (evalZeroVar (w3Sub 2) A₀))) +
          Polynomial.X * Polynomial.C (eval (a ∘ lowerInitSub 2) (pderiv w23SubB (evalZeroVar (w3Sub 2) A₀)))) *
        (Polynomial.C (eval (upperProf P a 3) (evalZeroVar u3SubB b11)) +
          Polynomial.X * Polynomial.C (eval (upperProf P a 3) (pderiv u3SubB b11)))
  have hPs : Ps = 0 := poly_eq_zero_of_eval_zero_outside Ps badP hbadP_ne fun s hs ↦ by
    rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
    have hsA : ∀ m : Fin 5, eval (update a w0v s) (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
    have hcr := hL2_y2_rel (update a w0v s) hsA
    have hU3u : upperProf P (update a w0v s) 3 u3SubB = s := by
      rw [upperProf_eq_of_upperInitSub _ 3 u3SubB hu3_U3.1 hu3_U3.2, update_self]
    have hb01_ev : eval (upperProf P (update a w0v s) 3) b01 = s * eval (upperProf P a 3) (pderiv u3SubB b01) := by
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hb01_deg u3SubB)]
      rw [hb01_u3, add_zero, map_mul, eval_X, hU3u,
        hU3_w0v_ind (pderiv u3SubB b01) (notMem_vars_pd_of_notMem _ _ _ hb01_y0) (notMem_vars_pd_of_notMem _ _ _ hb01_y1)
          (notMem_vars_pd_of_notMem _ _ _ hb01_y2) (notMem_vars_pderiv_of_degreeOf_le_one (hb01_deg u3SubB)) a s]
    have hb11_ev : eval (upperProf P (update a w0v s) 3) b11 =
        eval (upperProf P a 3) (evalZeroVar u3SubB b11) + s * eval (upperProf P a 3) (pderiv u3SubB b11) := by
      conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hb11_deg u3SubB)]
      rw [map_add, map_mul, eval_X, hU3u,
        hU3_w0v_ind (pderiv u3SubB b11) (notMem_vars_pd_of_notMem _ _ _ hb11_y0) (notMem_vars_pd_of_notMem _ _ _ hb11_y1)
          (notMem_vars_pd_of_notMem _ _ _ hb11_y2) (notMem_vars_pderiv_of_degreeOf_le_one (hb11_deg u3SubB)) a s,
        hU3_w0v_ind (evalZeroVar u3SubB b11) (notMem_vars_ez_of_notMem _ _ _ hb11_y0) (notMem_vars_ez_of_notMem _ _ _ hb11_y1)
          (notMem_vars_ez_of_notMem _ _ _ hb11_y2) (notMem_vars_evalZeroVar u3SubB b11) a s]; ring
    rw [hb01_ev, hb11_ev, comp_update_lowerInitSub_eq 2 w0v w23SubB hw0v_L2 a s,
      eval_update_linear ((degreeOf_evalZeroVar_le _ _ _).trans (hA₁_deg w23SubB)),
      eval_update_linear ((degreeOf_evalZeroVar_le _ _ _).trans (hA₀_deg w23SubB))] at hcr
    simp only [Ps, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hcr
  have hc0 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) hPs
  simp only [Ps, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero, zero_sub, neg_eq_zero] at hc0
  exact mul_ne_zero haA0 hab11_u3 hc0


end LeafBetaH2ClassAconstBranchIIbPart1Internal

end BranchIIbKill

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
