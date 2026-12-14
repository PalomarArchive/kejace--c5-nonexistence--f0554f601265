module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub5

/-!
# Corner A at y₃: elimination

Part 6 of the Branch `(II'b)` elimination.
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
/-- Step 3.5b-3b (`branchIIb_y1_dvd_A0_kill_cornerA_y3`): Kills Corner A at `y₃ = w3Sub 3`
(`y₃ ∣ B₂0`, `y₃ ∤ A₀01`, `w12 ∣ evalZeroVar y₃ A₀01`) given `pairWronskian B₂0 A₀01 (w3Sub 2) = 0`. -/
theorem branchIIb_y1_dvd_A0_kill_cornerA_y3 [Infinite K] {P : MvPolynomial (Vertex 4) K}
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
    False := by
  have hMA := h.multiAffine
  set A₀ := evalZeroVar (w3Sub 0) (topASub P)
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set B₂ := pderiv (w3Sub 1) B₁
  set A₀' := pderiv (w3Sub 1) A₀
  set B₂0 := evalZeroVar w23SubB B₂
  set A₀01 := evalZeroVar w23SubB A₀'
  set A₁_y10 := evalZeroVar (w3Sub 1) A₁
  set A₁_y11 := pderiv (w3Sub 1) A₁
  set A₁00 := evalZeroVar w23SubB A₁_y10
  set b1 := pderiv (w3Sub 3) B₂0
  set a0 := evalZeroVar (w3Sub 3) A₀01
  set a1 := pderiv (w3Sub 3) A₀01
  set b01 := evalZeroVar w12SubB b1
  set b11 := pderiv w12SubB b1
  set a10 := pderiv w12SubB a0
  set a01 := evalZeroVar w12SubB a1
  set a11 := pderiv w12SubB a1
  set a10p := pderiv w02SubB a10
  set a11_0 := evalZeroVar w02SubB a11
  set b1' := pderiv w02SubB b1
  set b01' := pderiv w02SubB b01
  set b11' := pderiv w02SubB b11
  set c1p := pderiv w02SubB (pderiv (w3Sub 3) A₁00)
  obtain ⟨⟨hB20_ne, hA001_ne⟩, hE1, hE2⟩ := branchIIb_y1_dvd_A0_E1_E2 h hB0 hA000 hA010 hB1_y1 hA100_ne
  obtain ⟨hb01_ne, hb1_w02, ha10_w02, ha01_w02, ha11_w02_ne, hB₂_y3, hB₂_w02, hA1_y10_y3, hA1_y10_w02,
    hE1_b11_b01_ev, hcoeff1_ev⟩ :=
    branchIIb_y1_dvd_A0_cornerA_y3_setup h hB0 hA000 hA010 hB1_y1 hA100_ne hWy2 hB20_y3 hA001_y3_ne ha0_w12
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
  have hA₁_y10_deg : ∀ v, A₁_y10.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v)
  have hA₁00_deg : ∀ v, A₁00.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₁_y10_deg v)
  have hb1_deg : ∀ v, b1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₂0_deg v)
  have ha0_deg : ∀ v, a0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₀01_deg v)
  have ha1_deg : ∀ v, a1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₀01_deg v)
  have hb01_deg : ∀ v, b01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb1_deg v)
  have hb11_deg : ∀ v, b11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb1_deg v)
  have ha10_deg : ∀ v, a10.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha0_deg v)
  have ha01_deg : ∀ v, a01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (ha1_deg v)
  have ha11_deg : ∀ v, a11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha1_deg v)
  have ha10p_deg : ∀ v, a10p.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10_deg v)
  have ha11_0_deg : ∀ v, a11_0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (ha11_deg v)
  have hb1'_deg : ∀ v, b1'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb1_deg v)
  have hb01'_deg : ∀ v, b01'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01_deg v)
  have hb11'_deg : ∀ v, b11'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11_deg v)
  have hc1p_deg : ∀ v, c1p.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA₁00_deg v))
  have hB1_eq : B₁ = X (w3Sub 1) * B₂ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1)); rwa [hB1_y1, add_zero] at h1
  have hA₀_eq : A₀ = X (w3Sub 1) * A₀' := by
    have h1 := decomp_w23_y1 A₀ hA₀_deg; rw [hA000, hA010, mul_zero, zero_add, zero_add] at h1
    have h2 := eq_X_mul_pderiv_add_evalZeroVar (hA₀'_deg w23SubB); linear_combination h1 - X (w3Sub 1) * h2
  have hA₁_y1_sp : A₁ = A₁_y10 + X (w3Sub 1) * A₁_y11 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 1)); linear_combination h1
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
  have ha10_fac : a10 = X w02SubB * a10p := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha10_deg w02SubB); rwa [ha10_w02, add_zero] at h1
  have hb1_fac : b1 = X w02SubB * b1' := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb1_deg w02SubB); rwa [hb1_w02, add_zero] at h1
  have hb01_w02 : evalZeroVar w02SubB b01 = 0 := by
    have h1 := congrArg (evalZeroVar w12SubB) hb1_w02; rw [evalZeroVar_comm, map_zero] at h1; exact h1
  have hb11_w02 : evalZeroVar w02SubB b11 = 0 := by
    have h1 := congrArg (pderiv w12SubB) hb1_w02; rw [pderiv_evalZeroVar_of_ne (by decide : w12SubB ≠ w02SubB), map_zero] at h1; exact h1
  have hb01_fac : b01 = X w02SubB * b01' := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb01_deg w02SubB); rwa [hb01_w02, add_zero] at h1
  have hb11_fac : b11 = X w02SubB * b11' := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb11_deg w02SubB); rwa [hb11_w02, add_zero] at h1
  have hb1'_sp : b1' = b01' + X w12SubB * b11' := by
    show pderiv w02SubB b1 = _; rw [hb1_sp, map_add, Derivation.leibniz, pderiv_X_of_ne (by decide : w12SubB ≠ w02SubB)]; simp [b01', b11']
  have hA100_y3 : evalZeroVar (w3Sub 3) A₁00 = 0 := by
    show evalZeroVar (w3Sub 3) (evalZeroVar w23SubB A₁_y10) = 0; rw [evalZeroVar_comm, hA1_y10_y3, map_zero]
  have hA100_w02 : evalZeroVar w02SubB A₁00 = 0 := by
    show evalZeroVar w02SubB (evalZeroVar w23SubB A₁_y10) = 0; rw [evalZeroVar_comm, hA1_y10_w02, map_zero]
  have hA100_fac : A₁00 = X (w3Sub 3) * (X w02SubB * c1p) := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA₁00_deg (w3Sub 3)); rw [hA100_y3, add_zero] at h1
    have h2 : evalZeroVar w02SubB (pderiv (w3Sub 3) A₁00) = 0 := by
      rw [← pderiv_evalZeroVar_of_ne (by decide : w3Sub 3 ≠ w02SubB), hA100_w02, map_zero]
    have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 3) w02SubB A₁00).trans (hA₁00_deg w02SubB))
    rw [h2, add_zero] at h3; rw [h1, h3]
  have hb1_ne : b1 ≠ 0 := fun h0 ↦ hB20_ne (by show B₂0 = 0; rw [hB20_fac, h0, mul_zero])
  have ha10_ne : a10 ≠ 0 := fun h0 ↦ hA001_y3_ne (by show a0 = 0; rw [ha0_fac, h0, mul_zero])
  have ha10p_ne : a10p ≠ 0 := fun h0 ↦ ha10_ne (by rw [ha10_fac, h0, mul_zero])
  have hb01'_ne : b01' ≠ 0 := fun h0 ↦ hb01_ne (by show b01 = 0; rw [hb01_fac, h0, mul_zero])
  have hb1'_ne : b1' ≠ 0 := fun h0 ↦ hb1_ne (by rw [hb1_fac, h0, mul_zero])
  have hc1p_ne : c1p ≠ 0 := fun h0 ↦ hA100_ne (by rw [hA100_fac, h0, mul_zero, mul_zero])
  have hA₁_y10_ne : A₁_y10 ≠ 0 := fun h0 ↦ hA100_ne (by show evalZeroVar w23SubB A₁_y10 = 0; rw [h0, map_zero])
  have hB₂_ne : B₂ ≠ 0 := fun h0 ↦ hB20_ne (by show evalZeroVar w23SubB B₂ = 0; rw [h0, map_zero])
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg h)
  -- Non-occurrence facts.
  have hB₂_y0 : w3Sub 0 ∉ B₂.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0)))
  have hB₂_y1 : w3Sub 1 ∉ B₂.vars := notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1))
  have hA₀'_y0 : w3Sub 0 ∉ A₀'.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 0) (topASub P))
  have hA₀'_y1 : w3Sub 1 ∉ A₀'.vars := notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1))
  have hA₁_y10_y0 : w3Sub 0 ∉ A₁_y10.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))
  have hA₁_y10_y1 : w3Sub 1 ∉ A₁_y10.vars := notMem_vars_evalZeroVar (w3Sub 1) A₁
  have hA₁_y11_y0 : w3Sub 0 ∉ A₁_y11.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))
  have hA₁_y11_y1 : w3Sub 1 ∉ A₁_y11.vars := notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1))
  have hB₂0_y0 : w3Sub 0 ∉ B₂0.vars := notMem_vars_ez_of_notMem _ _ _ hB₂_y0
  have hB₂0_y1 : w3Sub 1 ∉ B₂0.vars := notMem_vars_ez_of_notMem _ _ _ hB₂_y1
  have hA₀01_y0 : w3Sub 0 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ hA₀'_y0
  have hA₀01_y1 : w3Sub 1 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ hA₀'_y1
  have hA₁00_y0 : w3Sub 0 ∉ A₁00.vars := notMem_vars_ez_of_notMem _ _ _ hA₁_y10_y0
  have hA₁00_y1 : w3Sub 1 ∉ A₁00.vars := notMem_vars_ez_of_notMem _ _ _ hA₁_y10_y1
  have ha10p_not_y0 : w3Sub 0 ∉ a10p.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
  have ha10p_not_y1 : w3Sub 1 ∉ a10p.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y1))
  have ha10p_not_y3 : w3Sub 3 ∉ a10p.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01))
  have ha10p_not_w23 : w23SubB ∉ a10p.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar w23SubB A₀')))
  have ha10p_not_w12 : w12SubB ∉ a10p.vars := notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w12SubB))
  have ha10p_not_w02 : w02SubB ∉ a10p.vars := notMem_vars_pderiv_of_degreeOf_le_one (ha10_deg w02SubB)
  have ha11_0_not_y0 : w3Sub 0 ∉ a11_0.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0))
  have ha11_0_not_y1 : w3Sub 1 ∉ a11_0.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1))
  have ha11_0_not_y3 : w3Sub 3 ∉ a11_0.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3))))
  have ha11_0_not_w23 : w23SubB ∉ a11_0.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar w23SubB A₀')))
  have ha11_0_not_w12 : w12SubB ∉ a11_0.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (ha1_deg w12SubB))
  have ha11_0_not_w02 : w02SubB ∉ a11_0.vars := notMem_vars_evalZeroVar w02SubB a11
  -- **Step 6a:** From `hWy2`, deduce `pairWronskian a10p a11_0 (w3Sub 2) = 0`.
  have hW_a10p_a11_y2 : pairWronskian a10p a11_0 (w3Sub 2) = 0 := by
    have h1 : pderiv (w3Sub 2) B₂0 = X (w3Sub 3) * (X w02SubB * pderiv (w3Sub 2) b1') := by
      rw [hB20_fac, hb1_fac, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 3 ≠ w3Sub 2), Derivation.leibniz, pderiv_X_of_ne (by decide : w02SubB ≠ w3Sub 2)]; simp
    have hW := hWy2; rw [pairWronskian, h1, hB20_fac, hb1_fac] at hW
    have hW1 : (X (w3Sub 3) * X w02SubB) * (pderiv (w3Sub 2) b1' * A₀01 - b1' * pderiv (w3Sub 2) A₀01) = 0 := by
      linear_combination hW
    have hW2 := mul_left_cancel₀ (mul_ne_zero (MvPolynomial.X_ne_zero (w3Sub 3)) (MvPolynomial.X_ne_zero w02SubB))
      (hW1.trans (mul_zero _).symm)
    have hA_y3 : pderiv (w3Sub 2) A₀01 = pderiv (w3Sub 2) a0 + X (w3Sub 3) * pderiv (w3Sub 2) a1 := by
      rw [hA001_sp, map_add, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 3 ≠ w3Sub 2)]; simp
    -- `y₃ = 0` gives `pairWronskian b1' a10p (w3Sub 2) = 0`!
    have hW_b1'_a10p : pairWronskian b1' a10p (w3Sub 2) = 0 := by
      have h3 := congrArg (evalZeroVar (w3Sub 3)) hW2
      rw [hA_y3, hA001_sp] at h3
      simp only [map_sub, map_add, map_mul, evalZeroVar_X_self, zero_mul, add_zero, map_zero, show evalZeroVar (w3Sub 3) (pderiv (w3Sub 2) b1') = pderiv (w3Sub 2) b1' from
          evalZeroVar_eq_self_of_notMem (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))),
        show evalZeroVar (w3Sub 3) b1' = b1' from
          evalZeroVar_eq_self_of_notMem (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))), show evalZeroVar (w3Sub 3) a0 = a0 from
          evalZeroVar_eq_self_of_notMem (notMem_vars_evalZeroVar (w3Sub 3) A₀01), show evalZeroVar (w3Sub 3) (pderiv (w3Sub 2) a0) = pderiv (w3Sub 2) a0 from
          evalZeroVar_eq_self_of_notMem (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01))] at h3
      have hpa0 : pderiv (w3Sub 2) a0 = X w12SubB * (X w02SubB * pderiv (w3Sub 2) a10p) := by
        rw [ha0_fac, ha10_fac, Derivation.leibniz, pderiv_X_of_ne (by decide : w12SubB ≠ w3Sub 2), Derivation.leibniz, pderiv_X_of_ne (by decide : w02SubB ≠ w3Sub 2)]; simp
      rw [hpa0, ha0_fac, ha10_fac] at h3
      have h4 : (X w12SubB * X w02SubB) * pairWronskian b1' a10p (w3Sub 2) = 0 := by
        rw [pairWronskian]; linear_combination h3
      exact mul_left_cancel₀ (mul_ne_zero (MvPolynomial.X_ne_zero w12SubB) (MvPolynomial.X_ne_zero w02SubB))
        (h4.trans (mul_zero _).symm)
    -- `w02 = 0` on `hW2` gives `pairWronskian b1' a11_0 (w3Sub 2) = 0`!
    have hW_b1'_a11 : pairWronskian b1' a11_0 (w3Sub 2) = 0 := by
      have h3 := congrArg (evalZeroVar w02SubB) hW2
      have hA_w02 : evalZeroVar w02SubB A₀01 = X (w3Sub 3) * (X w12SubB * a11_0) := by
        rw [hA001_sp, ha0_fac, ha10_fac, ha1_sp]
        simp only [map_add, map_mul, evalZeroVar_X_self, evalZeroVar_X_of_ne (by decide : w3Sub 3 ≠ w02SubB),
          evalZeroVar_X_of_ne (by decide : w12SubB ≠ w02SubB), show evalZeroVar w02SubB a01 = 0 from ha01_w02, zero_mul, mul_zero, zero_add]
        rfl
      have h4 : evalZeroVar w02SubB (pderiv (w3Sub 2) A₀01) = X (w3Sub 3) * (X w12SubB * pderiv (w3Sub 2) a11_0) := by
        rw [← pderiv_evalZeroVar_of_ne (by decide : w3Sub 2 ≠ w02SubB), hA_w02, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 3 ≠ w3Sub 2),
          Derivation.leibniz, pderiv_X_of_ne (by decide : w12SubB ≠ w3Sub 2)]; simp
      simp only [map_sub, map_mul, map_zero, show evalZeroVar w02SubB (pderiv (w3Sub 2) b1') = pderiv (w3Sub 2) b1' from
          evalZeroVar_eq_self_of_notMem (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w02SubB))), show evalZeroVar w02SubB b1' = b1' from
          evalZeroVar_eq_self_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w02SubB)), hA_w02, h4] at h3
      have h5 : (X (w3Sub 3) * X w12SubB) * pairWronskian b1' a11_0 (w3Sub 2) = 0 := by
        rw [pairWronskian]; linear_combination h3
      exact mul_left_cancel₀ (mul_ne_zero (MvPolynomial.X_ne_zero (w3Sub 3)) (MvPolynomial.X_ne_zero w12SubB))
        (h5.trans (mul_zero _).symm)
    rw [pairWronskian] at hW_b1'_a10p hW_b1'_a11 ⊢
    have hcomb : b1' * (pderiv (w3Sub 2) a10p * a11_0 - a10p * pderiv (w3Sub 2) a11_0) = 0 := by
      linear_combination a10p * hW_b1'_a11 - a11_0 * hW_b1'_a10p
    exact (mul_eq_zero.mp hcomb).resolve_left hb1'_ne
  -- **Step 6b:** From `hcoeff1_ev`, kill `w13, w03, u3` in `a10p/a11_0` and `w12, u2, w01, u0, u1, b` in `B₂/A₁_y10`,
  -- deduce `pairWronskian b1' c1p w12SubB = 0`, and apply `swap34` to get `A₁_y10(L₄) * a10p(U₃) = B₂(L₄) * a11_0(U₃)`!
  obtain ⟨Fu0, Gu0, hFu0d, hGu0d, hGu0_ne, hFu0_sub, hGu0_sub, hFu0_y2, hrel_u0⟩ :=
    exists_reduced_ratio_of_dead_vars ha10p_deg ha11_0_deg ha11_w02_ne [w3Sub 2]
      (fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact hW_a10p_a11_y2)
  have hFu0_ne : Fu0 ≠ 0 := fun h0 ↦ mul_ne_zero ha10p_ne hGu0_ne (by rw [hrel_u0, h0, mul_zero])
  have hFu0_not_y : ∀ j : Fin 4, w3Sub j ∉ Fu0.vars ∧ w3Sub j ∉ Gu0.vars := fun j ↦ by
    fin_cases j
    · exact ⟨fun hm ↦ ha10p_not_y0 (hFu0_sub hm), fun hm ↦ ha11_0_not_y0 (hGu0_sub hm)⟩
    · exact ⟨fun hm ↦ ha10p_not_y1 (hFu0_sub hm), fun hm ↦ ha11_0_not_y1 (hGu0_sub hm)⟩
    · exact hFu0_y2 (w3Sub 2) List.mem_cons_self
    · exact ⟨fun hm ↦ ha10p_not_y3 (hFu0_sub hm), fun hm ↦ ha11_0_not_y3 (hGu0_sub hm)⟩
  have hU_direct (r : Fin 5) (Q : MvPolynomial NonTop4 K) (hQ : ∀ j : Fin 4, w3Sub j ∉ Q.vars)
      (a : InitialData 4 K) : eval (upperProf P a r) Q = eval (a ∘ upperInitSub r) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    have hnot : ∀ m : Fin 5, ∀ hm : m ≠ r, u ≠ upSlot r m := fun m hm heq ↦ by
      have : ∃ j : Fin 4, upSlot r m = w3Sub j := ⟨⟨(dIdx r m).1, (dIdx r m).2⟩, rfl⟩
      obtain ⟨j, hj⟩ := this; exact hQ j (by rwa [← hj, ← heq])
    exact upperProf_of_not_upSlot P a r u hnot
  have hcoeff_poly : rename (lowerInitSub 3) A₁_y10 * rename (upperInitSub 4) Fu0 = rename (lowerInitSub 3) B₂ * rename (upperInitSub 4) Gu0 := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := clearedUpperEval P 4 a11_0 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
      (mul_ne_zero (clearedUpperEval_ne_zero h 4 ha11_0_deg ha11_w02_ne) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m))
      fun a ha ↦ ?_)
    rw [map_mul, map_prod] at ha
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have ha11_4 : eval (upperProf P a 4) a11_0 ≠ 0 := by
      have hcl := left_ne_zero_of_mul ha
      rw [eval_clearedUpperEval 4 ha11_0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have h1 := hcoeff1_ev a haA
    have h2 := congrArg (MvPolynomial.eval (upperProf P a 4)) hrel_u0
    simp only [map_mul] at h2
    have hfac : eval (upperProf P a 4) a11_0 * (eval (a ∘ lowerInitSub 3) A₁_y10 * eval (upperProf P a 4) Fu0 -
          eval (a ∘ lowerInitSub 3) B₂ * eval (upperProf P a 4) Gu0) = 0 := by
      linear_combination eval (upperProf P a 4) Gu0 * h1 - eval (a ∘ lowerInitSub 3) A₁_y10 * h2
    have h3 := (mul_eq_zero.mp hfac).resolve_left ha11_4
    simp only [map_sub, map_mul, eval_rename, ← hU_direct 4 Fu0 (fun j ↦ (hFu0_not_y j).1), ← hU_direct 4 Gu0 (fun j ↦ (hFu0_not_y j).2)]
    exact h3
  -- From `hcoeff_poly`, any variable `u` with `(upperInitSub 4 u).1 3 = true` is dead in `(Fu0, Gu0)`,
  -- and any variable `v` with `(lowerInitSub 3 v).1 4 = false` is dead in `(B₂, A₁_y10)`!
  have hkill_u (u : NonTop4) (hbit : (upperInitSub 4 u).1 3 = true) : pairWronskian Fu0 Gu0 u = 0 := by
    by_cases hu3 : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3
    · rw [pairWronskian]
      rcases hu3 with rfl | rfl | rfl | rfl <;>
        simp [pderiv_eq_zero_of_notMem_vars (hFu0_not_y _).1, pderiv_eq_zero_of_notMem_vars (hFu0_not_y _).2]
    have hU4_ne_L3 : ∀ w : NonTop4, lowerInitSub 3 w ≠ upperInitSub 4 u := fun w heq ↦ by
      have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq
      simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at h1
      exact Bool.noConfusion (h1.trans hbit)
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun f _ ↦ ?_
    exact (by
      have h0 : rename (upperInitSub 4) (pairWronskian Fu0 Gu0 u) = 0 := by
        let e : InitialVertex 4 := upperInitSub 4 u
        have hnotL3 : e ∉ (rename (lowerInitSub 3) A₁_y10).vars ∧ e ∉ (rename (lowerInitSub 3) B₂).vars := by
          constructor <;> intro hm <;>
            · obtain ⟨w, _, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
              exact hU4_ne_L3 w hwe
        have hpd := congrArg (pderiv e) hcoeff_poly
        simp only [Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars hnotL3.1, pderiv_eq_zero_of_notMem_vars hnotL3.2, mul_zero, add_zero] at hpd
        have hu_lt : Cube.weight (Fin.insertNth (4 : Fin 5) true u.1) < 4 := by
          push Not at hu3
          exact weight_insertNth_lt_four_of_ne_w3 4 u hu3.1 hu3.2.1 hu3.2.2.1 hu3.2.2.2
        rw [pderiv_rename_upperInitSub 4 u hu_lt (hFu0_not_y 0).1 (hFu0_not_y 1).1 (hFu0_not_y 2).1 (hFu0_not_y 3).1,
          pderiv_rename_upperInitSub 4 u hu_lt (hFu0_not_y 0).2 (hFu0_not_y 1).2 (hFu0_not_y 2).2 (hFu0_not_y 3).2] at hpd
        have hfac : rename (lowerInitSub 3) A₁_y10 * rename (upperInitSub 4) (pairWronskian Fu0 Gu0 u) = 0 := by
          rw [pairWronskian, map_sub, map_mul, map_mul]
          linear_combination rename (upperInitSub 4) Gu0 * hpd - rename (upperInitSub 4) (pderiv u Gu0) * hcoeff_poly
        exact (mul_eq_zero.mp hfac).resolve_left (rename_lowerInitSub_ne_zero 3 hA₁_y10_ne)
      have hWnot (j : Fin 4) : w3Sub j ∉ (pairWronskian Fu0 Gu0 u).vars := by
        dsimp only [pairWronskian]
        exact notMem_vars_sub_of_notMem
          (notMem_vars_mul_of_notMem (notMem_vars_pd_of_notMem _ _ _ (hFu0_not_y j).1) (hFu0_not_y j).2)
          (notMem_vars_mul_of_notMem (hFu0_not_y j).1 (notMem_vars_pd_of_notMem _ _ _ (hFu0_not_y j).2))
      have hW0 : pairWronskian Fu0 Gu0 u = 0 := (rename_upperInitSub_eq_zero_iff 4 (hWnot 0) (hWnot 1) (hWnot 2) (hWnot 3)).mp h0
      rw [hW0, map_zero])
  have hkill_l (v : NonTop4) (hbit : (lowerInitSub 3 v).1 4 = false) : pairWronskian B₂ A₁_y10 v = 0 := by
    let e : InitialVertex 4 := lowerInitSub 3 v
    have hnotU4 : e ∉ (rename (upperInitSub 4) Fu0).vars ∧ e ∉ (rename (upperInitSub 4) Gu0).vars :=
      ⟨notMem_vars_rename_upperInitSub_of_bit_false 4 e hbit (hFu0_not_y 0).1 (hFu0_not_y 1).1 (hFu0_not_y 2).1 (hFu0_not_y 3).1,
       notMem_vars_rename_upperInitSub_of_bit_false 4 e hbit (hFu0_not_y 0).2 (hFu0_not_y 1).2 (hFu0_not_y 2).2 (hFu0_not_y 3).2⟩
    have hpd := congrArg (pderiv e) hcoeff_poly
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars hnotU4.1, pderiv_eq_zero_of_notMem_vars hnotU4.2, mul_zero, zero_add] at hpd
    have hpd_ren (Q : MvPolynomial NonTop4 K) :
        pderiv e (rename (lowerInitSub 3) Q) = rename (lowerInitSub 3) (pderiv v Q) := by
      induction Q using MvPolynomial.induction_on with
      | C k => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p w ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, ih]
        by_cases hwv : w = v
        · subst hwv; simp [e]
        · have hne : lowerInitSub 3 w ≠ e := fun heq ↦ hwv (lowerInitSub_injective 3 heq)
          simp [pderiv_X_of_ne hwv, pderiv_X_of_ne hne]
    rw [hpd_ren, hpd_ren] at hpd
    have hfac : rename (upperInitSub 4) Gu0 * rename (lowerInitSub 3) (pairWronskian B₂ A₁_y10 v) = 0 := by
      rw [pairWronskian, map_sub, map_mul, map_mul]
      linear_combination rename (lowerInitSub 3) A₁_y10 * hpd.symm - rename (lowerInitSub 3) (pderiv v A₁_y10) * hcoeff_poly.symm
    have hren0 := (mul_eq_zero.mp hfac).resolve_left
      (rename_upperInitSub_ne_zero 4 (hFu0_not_y 0).2 (hFu0_not_y 1).2 (hFu0_not_y 2).2 (hFu0_not_y 3).2 hGu0_ne)
    exact MvPolynomial.rename_injective _ (lowerInitSub_injective 3) (hren0.trans (map_zero _).symm)
  -- Deduce `pairWronskian b1' c1p w12SubB = 0` from `hkill_l w12SubB`!
  have hW_b1p_c1p_w12 : pairWronskian b1' c1p w12SubB = 0 := by
    have h1 := congrArg (evalZeroVar w23SubB) (hkill_l w12SubB (by decide))
    rw [pairWronskian, map_sub, map_mul, map_mul, ← pderiv_evalZeroVar_of_ne (by decide : w12SubB ≠ w23SubB),
      ← pderiv_evalZeroVar_of_ne (by decide : w12SubB ≠ w23SubB), map_zero] at h1
    change pderiv w12SubB B₂0 * A₁00 - B₂0 * pderiv w12SubB A₁00 = 0 at h1
    have hp1 : pderiv w12SubB B₂0 = X (w3Sub 3) * (X w02SubB * pderiv w12SubB b1') := by
      rw [hB20_fac, hb1_fac, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 3 ≠ w12SubB), Derivation.leibniz, pderiv_X_of_ne (by decide : w02SubB ≠ w12SubB)]; simp
    have hp2 : pderiv w12SubB A₁00 = X (w3Sub 3) * (X w02SubB * pderiv w12SubB c1p) := by
      rw [hA100_fac, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 3 ≠ w12SubB), Derivation.leibniz, pderiv_X_of_ne (by decide : w02SubB ≠ w12SubB)]; simp
    rw [hp1, hp2, hB20_fac, hb1_fac, hA100_fac] at h1
    have hfac : ((X (w3Sub 3) * X w02SubB) ^ 2) * pairWronskian b1' c1p w12SubB = 0 := by
      rw [pairWronskian]; linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (MvPolynomial.X_ne_zero (w3Sub 3)) (MvPolynomial.X_ne_zero w02SubB)))
      (hfac.trans (mul_zero _).symm)
  -- Strip dead vars `{w13SubB, w03SubB, u3SubB}` from `(Fu0, Gu0)` and `{w12SubB, u2SubB, w01SubB, u0SubB, u1SubB, bSubB, w3Sub 3, w02SubB}`
  -- from `(B₂, A₁_y10)`, then apply `swap34` to get `hcoeff1_swap : A₁_y10(L₄) * a10p(U₃) = B₂(L₄) * a11_0(U₃)`!
  obtain ⟨Fu, Gu, hFud, hGud, hGu_ne, hFu_sub, hGu_sub, hFu_dead, hrel_u⟩ :=
    exists_reduced_ratio_of_dead_vars hFu0d hGu0d hGu0_ne [w13SubB, w03SubB, u3SubB] (fun v hv ↦ by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hkill_u w13SubB (by decide)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact hkill_u w03SubB (by decide)
        · rw [List.mem_singleton.mp hv]; exact hkill_u u3SubB (by decide))
  have hFu_live : ∀ v ∈ Fu.vars ∪ Gu.vars, v = w01SubB ∨ v = u0SubB ∨ v = u1SubB ∨ v = u2SubB ∨ v = bSubB := by
    intro v hv
    have hnot : v ∉ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3, w23SubB, w12SubB, w02SubB, w13SubB, w03SubB, u3SubB} : Finset NonTop4) := by
      intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases Finset.mem_union.mp hv with hF | hG
      · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hFu0_not_y 0).1 (hFu_sub hF)
        · exact (hFu0_not_y 1).1 (hFu_sub hF)
        · exact (hFu0_not_y 2).1 (hFu_sub hF)
        · exact (hFu0_not_y 3).1 (hFu_sub hF)
        · exact ha10p_not_w23 (hFu0_sub (hFu_sub hF))
        · exact ha10p_not_w12 (hFu0_sub (hFu_sub hF))
        · exact ha10p_not_w02 (hFu0_sub (hFu_sub hF))
        · exact (hFu_dead w13SubB (by simp)).1 hF
        · exact (hFu_dead w03SubB (by simp)).1 hF
        · exact (hFu_dead u3SubB (by simp)).1 hF
      · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hFu0_not_y 0).2 (hGu_sub hG)
        · exact (hFu0_not_y 1).2 (hGu_sub hG)
        · exact (hFu0_not_y 2).2 (hGu_sub hG)
        · exact (hFu0_not_y 3).2 (hGu_sub hG)
        · exact ha11_0_not_w23 (hGu0_sub (hGu_sub hG))
        · exact ha11_0_not_w12 (hGu0_sub (hGu_sub hG))
        · exact ha11_0_not_w02 (hGu0_sub (hGu_sub hG))
        · exact (hFu_dead w13SubB (by simp)).2 hG
        · exact (hFu_dead w03SubB (by simp)).2 hG
        · exact (hFu_dead u3SubB (by simp)).2 hG
    exact (by decide : ∀ x : NonTop4, x ∉ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3, w23SubB, w12SubB, w02SubB, w13SubB, w03SubB, u3SubB} : Finset NonTop4) →
      x = w01SubB ∨ x = u0SubB ∨ x = u1SubB ∨ x = u2SubB ∨ x = bSubB) v hnot
  obtain ⟨Fl, Gl, hFld, hGld, hGl_ne, hFl_sub, hGl_sub, hFl_dead, hrel_l⟩ :=
    exists_reduced_ratio_of_dead_vars hB₂_deg hA₁_y10_deg hA₁_y10_ne
      [w3Sub 3, w02SubB, w12SubB, u2SubB, w01SubB, u0SubB, u1SubB, bSubB] (fun v hv ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hkill_l (w3Sub 3) (by decide)
        · exact hkill_l w02SubB (by decide)
        · exact hkill_l w12SubB (by decide)
        · exact hkill_l u2SubB (by decide)
        · exact hkill_l w01SubB (by decide)
        · exact hkill_l u0SubB (by decide)
        · exact hkill_l u1SubB (by decide)
        · exact hkill_l bSubB (by decide))
  have hFl_live : ∀ v ∈ Fl.vars ∪ Gl.vars, v = w3Sub 2 ∨ v = w23SubB ∨ v = w13SubB ∨ v = w03SubB ∨ v = u3SubB := by
    intro v hv
    have hnot : v ∉ ({w3Sub 0, w3Sub 1, w3Sub 3, w02SubB, w12SubB, u2SubB, w01SubB, u0SubB, u1SubB, bSubB} : Finset NonTop4) := by
      intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases Finset.mem_union.mp hv with hF | hG
      · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hB₂_y0 (hFl_sub hF)
        · exact hB₂_y1 (hFl_sub hF)
        · exact (hFl_dead (w3Sub 3) (by simp)).1 hF
        · exact (hFl_dead w02SubB (by simp)).1 hF
        · exact (hFl_dead w12SubB (by simp)).1 hF
        · exact (hFl_dead u2SubB (by simp)).1 hF
        · exact (hFl_dead w01SubB (by simp)).1 hF
        · exact (hFl_dead u0SubB (by simp)).1 hF
        · exact (hFl_dead u1SubB (by simp)).1 hF
        · exact (hFl_dead bSubB (by simp)).1 hF
      · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hA₁_y10_y0 (hGl_sub hG)
        · exact hA₁_y10_y1 (hGl_sub hG)
        · exact (hFl_dead (w3Sub 3) (by simp)).2 hG
        · exact (hFl_dead w02SubB (by simp)).2 hG
        · exact (hFl_dead w12SubB (by simp)).2 hG
        · exact (hFl_dead u2SubB (by simp)).2 hG
        · exact (hFl_dead w01SubB (by simp)).2 hG
        · exact (hFl_dead u0SubB (by simp)).2 hG
        · exact (hFl_dead u1SubB (by simp)).2 hG
        · exact (hFl_dead bSubB (by simp)).2 hG
    exact (by decide : ∀ x : NonTop4, x ∉ ({w3Sub 0, w3Sub 1, w3Sub 3, w02SubB, w12SubB, u2SubB, w01SubB, u0SubB, u1SubB, bSubB} : Finset NonTop4) →
      x = w3Sub 2 ∨ x = w23SubB ∨ x = w13SubB ∨ x = w03SubB ∨ x = u3SubB) v hnot
  -- Pure polynomial identity `Gl(L₃) * Fu(U₄) = Fl(L₃) * Gu(U₄)` ⇒ apply `swap34` ⇒ `Gl(L₄) * Fu(U₃) = Fl(L₄) * Gu(U₃)`!
  have hred_L3_U4 : rename (lowerInitSub 3) Gl * rename (upperInitSub 4) Fu = rename (lowerInitSub 3) Fl * rename (upperInitSub 4) Gu := by
    have h1 : (rename (lowerInitSub 3) A₁_y10 * rename (upperInitSub 4) Gu0) * (rename (lowerInitSub 3) Gl * rename (upperInitSub 4) Fu -
          rename (lowerInitSub 3) Fl * rename (upperInitSub 4) Gu) = 0 := by
      have hu := congrArg (rename (upperInitSub 4)) hrel_u
      have hl := congrArg (rename (lowerInitSub 3)) hrel_l
      simp only [map_mul] at hu hl
      linear_combination rename (lowerInitSub 3) Gl * rename (upperInitSub 4) Gu * hcoeff_poly -
        rename (lowerInitSub 3) A₁_y10 * rename (lowerInitSub 3) Gl * hu + rename (upperInitSub 4) Gu0 * rename (upperInitSub 4) Gu * hl
    have hne : rename (lowerInitSub 3) A₁_y10 * rename (upperInitSub 4) Gu0 ≠ 0 := mul_ne_zero (rename_lowerInitSub_ne_zero 3 hA₁_y10_ne)
        (rename_upperInitSub_ne_zero 4 (hFu0_not_y 0).2 (hFu0_not_y 1).2 (hFu0_not_y 2).2 (hFu0_not_y 3).2 hGu0_ne)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hne)
  let swap34 : InitialVertex 4 → InitialVertex 4 := fun x ↦
    ⟨fun i ↦ x.1 (Equiv.swap (3 : Fin 5) 4 i), by
      have hsw_wt : ∀ v : Vertex 5, Cube.weight (fun i ↦ v (Equiv.swap (3 : Fin 5) 4 i)) = Cube.weight v := by decide
      rw [hsw_wt]; exact x.2⟩
  have hred_L4_U3 : rename (lowerInitSub 4) Gl * rename (upperInitSub 3) Fu = rename (lowerInitSub 4) Fl * rename (upperInitSub 3) Gu := by
    have hsw := congrArg (rename swap34) hred_L3_U4
    simp only [map_mul, rename_rename] at hsw
    have hL : ∀ Q : MvPolynomial NonTop4 K, (∀ v ∈ Q.vars, v = w3Sub 2 ∨ v = w23SubB ∨ v = w13SubB ∨ v = w03SubB ∨ v = u3SubB) →
        rename (swap34 ∘ lowerInitSub 3) Q = rename (lowerInitSub 4) Q := by
      intro Q hQ
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (InitialVertex 4) K))
        one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_rename, eval_rename, sub_eq_zero]
      refine eval_congr_vars fun v hv ↦ congrArg a ?_
      rcases hQ v hv with rfl | rfl | rfl | rfl | rfl <;> decide
    have hU : ∀ Q : MvPolynomial NonTop4 K, (∀ v ∈ Q.vars, v = w01SubB ∨ v = u0SubB ∨ v = u1SubB ∨ v = u2SubB ∨ v = bSubB) →
        rename (swap34 ∘ upperInitSub 4) Q = rename (upperInitSub 3) Q := by
      intro Q hQ
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (InitialVertex 4) K))
        one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_rename, eval_rename, sub_eq_zero]
      refine eval_congr_vars fun v hv ↦ congrArg a ?_
      rcases hQ v hv with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hL Gl (fun v hv ↦ hFl_live v (Finset.mem_union_right _ hv)), hL Fl (fun v hv ↦ hFl_live v (Finset.mem_union_left _ hv)),
      hU Fu (fun v hv ↦ hFu_live v (Finset.mem_union_left _ hv)), hU Gu (fun v hv ↦ hFu_live v (Finset.mem_union_right _ hv))] at hsw
    exact hsw
  have hcoeff1_swap : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → eval (a ∘ lowerInitSub 4) A₁_y10 * eval (upperProf P a 3) a10p =
        eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 3) a11_0 := by
    have hpoly : rename (lowerInitSub 4) A₁_y10 * clearedUpperEval P 3 a10p -
        rename (lowerInitSub 4) B₂ * clearedUpperEval P 3 a11_0 = 0 := by
      let Gsw : MvPolynomial (InitialVertex 4) K := rename (lowerInitSub 4) Gl * rename (upperInitSub 3) Gu * clearedUpperEval P 3 Gu0 * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have hGsw : Gsw ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 4 hGl_ne)
          (rename_upperInitSub_ne_zero 3 (fun hm ↦ (hFu0_not_y 0).2 (hGu_sub hm)) (fun hm ↦ (hFu0_not_y 1).2 (hGu_sub hm))
            (fun hm ↦ (hFu0_not_y 2).2 (hGu_sub hm)) (fun hm ↦ (hFu0_not_y 3).2 (hGu_sub hm)) hGu_ne))
          (clearedUpperEval_ne_zero h 3 hGu0d hGu0_ne))
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Gsw) hGsw fun a ha ↦ ?_
      simp only [Gsw, map_mul, map_prod, eval_rename] at ha
      have haGl := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have haGu := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have haGu0 : eval (upperProf P a 3) Gu0 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        rw [eval_clearedUpperEval 3 hGu0d a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hFu_not_y : ∀ j : Fin 4, w3Sub j ∉ Fu.vars ∧ w3Sub j ∉ Gu.vars := fun j ↦
        ⟨fun hm ↦ (hFu0_not_y j).1 (hFu_sub hm), fun hm ↦ (hFu0_not_y j).2 (hGu_sub hm)⟩
      have h1 := congrArg (MvPolynomial.eval a) hred_L4_U3
      simp only [map_mul, eval_rename, ← hU_direct 3 Fu (fun j ↦ (hFu_not_y j).1), ← hU_direct 3 Gu (fun j ↦ (hFu_not_y j).2)] at h1
      have h2 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 4)) hrel_l
      have h3 := congrArg (MvPolynomial.eval (upperProf P a 3)) hrel_u
      have h4 := congrArg (MvPolynomial.eval (upperProf P a 3)) hrel_u0
      simp only [map_mul] at h2 h3 h4
      have hGu_up : eval (upperProf P a 3) Gu ≠ 0 := by rwa [hU_direct 3 Gu (fun j ↦ (hFu_not_y j).2)]
      have hfac : (eval (a ∘ lowerInitSub 4) Gl * eval (upperProf P a 3) Gu * eval (upperProf P a 3) Gu0) * (eval (a ∘ lowerInitSub 4) A₁_y10 * eval (upperProf P a 3) a10p -
            eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 3) a11_0) = 0 := by
        linear_combination eval (a ∘ lowerInitSub 4) Gl * eval (upperProf P a 3) Gu * eval (a ∘ lowerInitSub 4) A₁_y10 * h4 +
          eval (a ∘ lowerInitSub 4) Gl * eval (upperProf P a 3) a11_0 * eval (a ∘ lowerInitSub 4) A₁_y10 * h3 +
          eval (upperProf P a 3) a11_0 * eval (upperProf P a 3) Gu0 * eval (a ∘ lowerInitSub 4) A₁_y10 * h1 -
          eval (upperProf P a 3) a11_0 * eval (upperProf P a 3) Gu0 * eval (upperProf P a 3) Gu * h2
      have hinner := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero haGl hGu_up) haGu0)
      simp only [map_sub, map_mul, eval_rename, eval_clearedUpperEval 3 ha10p_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 3 ha11_0_deg a (fun k _ ↦ haA k)]
      linear_combination (∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) * hinner
    intro a haA
    have h1 := congrArg (MvPolynomial.eval a) hpoly
    simp only [map_zero, map_sub, map_mul, eval_rename, eval_clearedUpperEval 3 ha10p_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 3 ha11_0_deg a (fun k _ ↦ haA k)] at h1
    have hfac : (∏ k ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) k)) * (eval (a ∘ lowerInitSub 4) A₁_y10 * eval (upperProf P a 3) a10p -
          eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 3) a11_0) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k))
  -- **Step 6c:** Extract `t^3` of `(E2)` (`r ∈ {2, 3}`) at `t = e14 = L₁.y₃ = L₄.y₁ = U_r.w02`!
  let e04 : InitialVertex 4 := edgeY5 0 4 (by decide)
  let e14 : InitialVertex 4 := edgeY5 1 4 (by decide)
  have he04_L0 : e04 = lowerInitSub 0 (w3Sub 3) := by decide
  have he04_L4 : e04 = lowerInitSub 4 (w3Sub 0) := by decide
  have he14_L1 : e14 = lowerInitSub 1 (w3Sub 3) := by decide
  have he14_L4 : e14 = lowerInitSub 4 (w3Sub 1) := by decide
  have he14_bit0 : e14.1 0 = true := by decide
  have he04_bit1 : e04.1 1 = true := by decide
  have hw12_U1 : Cube.weight (Fin.insertNth 1 true w12SubB.1) < 4 ∧ upperInitSub 1 w12SubB = e04 := by decide
  have ht3_E2 (r : Fin 5) (hr : r = 2 ∨ r = 3) (a : InitialData 4 K)
      (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
      (hae04 : a e04 ≠ 0) (haB2_4 : eval (a ∘ lowerInitSub 4) B₂ ≠ 0)
      (haA10_4 : eval (a ∘ lowerInitSub 4) A₁_y10 ≠ 0) :
      let s := a e04
      let R4 := eval (a ∘ lowerInitSub 4) B₂ / eval (a ∘ lowerInitSub 4) A₁_y10
      R4 * eval (a ∘ lowerInitSub 1) a0 * eval (a ∘ lowerInitSub 0) b1 * (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) * eval (upperProf P a r) c1p +
        eval (a ∘ lowerInitSub 1) b1 * (eval (a ∘ lowerInitSub 0) a0 + s * eval (a ∘ lowerInitSub 0) a1) *
          (eval (upperProf P a 1) a10 * (eval (upperProf P a r) b01' + s * eval (upperProf P a r) b11') -
            (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) * (eval (upperProf P a r) a10p - R4 * eval (upperProf P a r) a11_0)) = 0 := by
    intro s R4
    have hw02_Ur : Cube.weight (Fin.insertNth r true w02SubB.1) < 4 ∧ upperInitSub r w02SubB = e14 := by rcases hr with rfl | rfl <;> decide
    have hw12_Ur : Cube.weight (Fin.insertNth r true w12SubB.1) < 4 ∧ upperInitSub r w12SubB = e04 := by rcases hr with rfl | rfl <;> decide
    have hup_r4 : upSlot r 4 = w3Sub 3 := by rcases hr with rfl | rfl <;> decide
    have hr4 : (4 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
    have hr234 : r = 2 ∨ r = 3 ∨ r = 4 := by rcases hr with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    have hU1_e14_ind (Q : MvPolynomial NonTop4 K) (hQy3 : w3Sub 3 ∉ Q.vars) (t : K) :
        eval (upperProf P (update a e14 t) 1) Q = eval (upperProf P a 1) Q := by
      refine eval_upperProf_update_indep hMA 1 e14 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
      · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
        simp only [Fin.insertNth_apply_same] at h1
        exact Bool.noConfusion (h1.trans (by decide : e14.1 1 = false))
      · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
        · exact by decide
        · exact False.elim (hm rfl)
        · exact by decide
        · exact by decide
        · exact False.elim (hQy3 (by rwa [show upSlot 1 4 = w3Sub 3 by decide] at hmem))
    have hUr_e14_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (hQy3 : w3Sub 3 ∉ Q.vars)
        (hQw : w02SubB ∉ Q.vars) (t : K) :
        eval (upperProf P (update a e14 t) r) Q = eval (upperProf P a r) Q := by
      refine eval_upperProf_update_indep hMA r e14 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
      · exact hQw (by
          have h2 : u = w02SubB := eq_of_insertNth_eq_upperInitSub r u w02SubB _ hw02_Ur.1 heq hw02_Ur.2
          rwa [← h2])
      · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
        · exact by decide
        · exact False.elim (hQy1 (by rwa [show upSlot r 1 = w3Sub 1 by rcases hr with rfl | rfl <;> decide] at hmem))
        · rcases hr with rfl | rfl
          · exact False.elim (hm rfl)
          · exact by decide
        · rcases hr with rfl | rfl
          · exact by decide
          · exact False.elim (hm rfl)
        · exact False.elim (hQy3 (by rwa [hup_r4] at hmem))
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e14 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (t : K) : badP.eval t = eval (update a e14 t) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e14 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e14)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    let A0p4 := eval (a ∘ lowerInitSub 4) A₀'; let B2_4 := eval (a ∘ lowerInitSub 4) B₂
    let A10_4 := eval (a ∘ lowerInitSub 4) A₁_y10; let A11_4 := eval (a ∘ lowerInitSub 4) A₁_y11
    let denp : Polynomial K := Polynomial.C (s * A10_4) + Polynomial.C (A0p4 + s * A11_4) * Polynomial.X
    let Zp : Polynomial K := -Polynomial.C (s * B2_4) * Polynomial.X
    let b1_U1 := eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11
    let b1'_Ur := eval (upperProf P a r) b01' + s * eval (upperProf P a r) b11'
    let AL0 := eval (a ∘ lowerInitSub 0) a0 + s * eval (a ∘ lowerInitSub 0) a1
    let A0_Urp : Polynomial K := Polynomial.X * denp * Polynomial.C (s * MvPolynomial.eval (upperProf P a r) a10p) +
        Zp * (Polynomial.C (s * MvPolynomial.eval (upperProf P a r) a11_0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a r) (pderiv w02SubB a1)))
    let Pt : Polynomial K := Zp * Polynomial.C b1_U1 * (Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) b1 * AL0) * A0_Urp +
            Polynomial.X * Zp * Polynomial.C (s * MvPolynomial.eval (a ∘ lowerInitSub 0) b1 * MvPolynomial.eval (upperProf P a r) c1p) *
              (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) a0) + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) a1))) -
        Polynomial.X ^ 2 * Zp * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) b1 * AL0 * b1'_Ur) *
          (denp * Polynomial.C (s * MvPolynomial.eval (upperProf P a 1) a10) + Zp * Polynomial.C (MvPolynomial.eval (upperProf P a 1) a1))
    have hPt : Pt = 0 := poly_eq_zero_of_eval_zero_outside Pt badP hbadP_ne fun t ht ↦ by
      rw [hbadP_ev] at ht; dsimp only [Gbad] at ht; rw [map_prod] at ht
      have htA : ∀ m : Fin 5, eval (update a e14 t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp ht) m (Finset.mem_univ m)
      have hcr := hE2 r hr234 (update a e14 t) htA
      change eval (upperProf P (update a e14 t) 1) B₂0 *
          (eval (update a e14 t ∘ lowerInitSub 1) B₂0 * eval (update a e14 t ∘ lowerInitSub 0) A₀01 * eval (upperProf P (update a e14 t) r) A₀01 +
            eval (update a e14 t ∘ lowerInitSub 0) B₂0 * eval (update a e14 t ∘ lowerInitSub 1) A₀01 * eval (upperProf P (update a e14 t) r) A₁00) =
        eval (update a e14 t ∘ lowerInitSub 1) B₂0 * eval (update a e14 t ∘ lowerInitSub 0) A₀01 *
          eval (upperProf P (update a e14 t) r) B₂0 * eval (upperProf P (update a e14 t) 1) A₀01 at hcr
      have hden_ne : s * A10_4 + (A0p4 + s * A11_4) * t ≠ 0 := by
        have hrA := htA 4
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 4 e14 (w3Sub 1) he14_L4 a t, hA_eq, hA₀_eq, hA₁_y1_sp] at hrA
        simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
          eval_update_of_notMem hA₀'_y1, eval_update_of_notMem hA₁_y10_y1, eval_update_of_notMem hA₁_y11_y1] at hrA
        have h0 : (a ∘ lowerInitSub 4) (w3Sub 0) = s := by change a (lowerInitSub 4 (w3Sub 0)) = a e04; rw [← he04_L4]
        rw [h0] at hrA; intro h0_den; exact hrA (by dsimp only [A0p4, A10_4, A11_4] at h0_den; linear_combination h0_den)
      have hZ4t : lowerZ P id (update a e14 t) 4 = -(s * B2_4 * t) / (s * A10_4 + (A0p4 + s * A11_4) * t) := by
        rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 4 e14 (w3Sub 1) he14_L4 a t, hB_eq, hB1_eq, hA_eq, hA₀_eq, hA₁_y1_sp]
        simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1), eval_update_of_notMem hB₂_y1, eval_update_of_notMem hA₀'_y1,
          eval_update_of_notMem hA₁_y10_y1, eval_update_of_notMem hA₁_y11_y1]
        have h0 : (a ∘ lowerInitSub 4) (w3Sub 0) = s := by change a (lowerInitSub 4 (w3Sub 0)) = a e04; rw [← he04_L4]
        rw [h0]; dsimp only [A0p4, B2_4, A10_4, A11_4]; ring
      have hZmul : (s * A10_4 + (A0p4 + s * A11_4) * t) * lowerZ P id (update a e14 t) 4 = -(s * B2_4 * t) := by
        rw [hZ4t]; exact mul_div_cancel₀ _ hden_ne
      have hU1y3 : upperProf P (update a e14 t) 1 (w3Sub 3) = lowerZ P id (update a e14 t) 4 := by
        rw [← show upSlot 1 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide : (4 : Fin 5) ≠ 1)]
      have hUry3 : upperProf P (update a e14 t) r (w3Sub 3) = lowerZ P id (update a e14 t) 4 := by
        rw [← hup_r4, upperProf_upSlot P _ hr4]
      have hUrw02 : upperProf P (update a e14 t) r w02SubB = t := by
        rw [upperProf_eq_of_upperInitSub _ r w02SubB hw02_Ur.1 hw02_Ur.2, update_self]
      have hUrw12 : upperProf P (update a e14 t) r w12SubB = s := by
        rw [upperProf_eq_of_upperInitSub _ r w12SubB hw12_Ur.1 hw12_Ur.2, update_of_ne (by decide : e04 ≠ e14)]
      have hU1w12 : upperProf P (update a e14 t) 1 w12SubB = s := by
        rw [upperProf_eq_of_upperInitSub _ 1 w12SubB hw12_U1.1 hw12_U1.2, update_of_ne (by decide : e04 ≠ e14)]
      have hU1w12_a : upperProf P a 1 w12SubB = s := by rw [upperProf_eq_of_upperInitSub a 1 w12SubB hw12_U1.1 hw12_U1.2]
      have hUrw12_a : upperProf P a r w12SubB = s := by rw [upperProf_eq_of_upperInitSub a r w12SubB hw12_Ur.1 hw12_Ur.2]
      have hBU1 : eval (upperProf P (update a e14 t) 1) B₂0 = lowerZ P id (update a e14 t) 4 * b1_U1 := by
        rw [hB20_fac, map_mul, eval_X, hU1y3, hU1_e14_ind b1 (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))) t, hb1_sp, map_add, map_mul, eval_X, hU1w12_a]
      have hAU1 : eval (upperProf P (update a e14 t) 1) A₀01 = s * eval (upperProf P a 1) a10 + lowerZ P id (update a e14 t) 4 * eval (upperProf P a 1) a1 := by
        rw [hA001_sp, ha0_fac, map_add, map_mul, map_mul, eval_X, eval_X, hU1w12, hU1y3,
          hU1_e14_ind a10 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01)) t,
          hU1_e14_ind a1 (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3))) t]
      have hBUr : eval (upperProf P (update a e14 t) r) B₂0 = lowerZ P id (update a e14 t) 4 * (t * b1'_Ur) := by
        rw [hB20_fac, hb1_fac, map_mul, map_mul, eval_X, eval_X, hUry3, hUrw02, hUr_e14_ind b1' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))
            (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w02SubB)) t, hb1'_sp, map_add, map_mul, eval_X, hUrw12_a]
      have hC1Ur : eval (upperProf P (update a e14 t) r) A₁00 = lowerZ P id (update a e14 t) 4 * (t * eval (upperProf P a r) c1p) := by
        rw [hA100_fac, map_mul, map_mul, eval_X, eval_X, hUry3, hUrw02, hUr_e14_ind c1p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₁00_y1))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₁00_deg (w3Sub 3))))
            (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA₁00_deg w02SubB))) t]
      have hAUr : eval (upperProf P (update a e14 t) r) A₀01 = s * t * eval (upperProf P a r) a10p +
          lowerZ P id (update a e14 t) 4 * (s * eval (upperProf P a r) a11_0 + t * eval (upperProf P a r) (pderiv w02SubB a1)) := by
        have ha1_w02_sp : a1 = X w12SubB * a11_0 + X w02SubB * pderiv w02SubB a1 := by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha1_deg w02SubB)
          have h2 : evalZeroVar w02SubB a1 = X w12SubB * a11_0 := by
            rw [ha1_sp, map_add, map_mul, ha01_w02, zero_add, evalZeroVar_X_of_ne (by decide : w12SubB ≠ w02SubB)]
          linear_combination h1 + h2
        conv_lhs => rw [hA001_sp, ha0_fac, ha10_fac, ha1_w02_sp]
        simp only [map_add, map_mul, eval_X, hUrw12, hUrw02, hUry3, hUr_e14_ind a10p ha10p_not_y1 ha10p_not_y3 ha10p_not_w02 t,
          hUr_e14_ind a11_0 ha11_0_not_y1 ha11_0_not_y3 ha11_0_not_w02 t, hUr_e14_ind (pderiv w02SubB a1) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3))))
            (notMem_vars_pderiv_of_degreeOf_le_one (ha1_deg w02SubB)) t]; ring
      have hBL0 : eval (a ∘ lowerInitSub 0) B₂0 = s * eval (a ∘ lowerInitSub 0) b1 := by
        rw [hB20_fac, map_mul, eval_X]; congr 1; change a (lowerInitSub 0 (w3Sub 3)) = a e04; rw [← he04_L0]
      have hAL0 : eval (a ∘ lowerInitSub 0) A₀01 = AL0 := by
        rw [hA001_sp, map_add, map_mul, eval_X]
        have h0 : (a ∘ lowerInitSub 0) (w3Sub 3) = s := by change a (lowerInitSub 0 (w3Sub 3)) = a e04; rw [← he04_L0]
        rw [h0]
      have hBU1' : (s * A10_4 + (A0p4 + s * A11_4) * t) * eval (upperProf P (update a e14 t) 1) B₂0 = (Zp * Polynomial.C b1_U1).eval t := by
        rw [hBU1]; simp only [Zp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination b1_U1 * hZmul
      have hAU1' : (s * A10_4 + (A0p4 + s * A11_4) * t) * eval (upperProf P (update a e14 t) 1) A₀01 =
          (denp * Polynomial.C (s * eval (upperProf P a 1) a10) + Zp * Polynomial.C (eval (upperProf P a 1) a1)).eval t := by
        rw [hAU1]; simp only [denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination eval (upperProf P a 1) a1 * hZmul
      have hBUr' : (s * A10_4 + (A0p4 + s * A11_4) * t) * eval (upperProf P (update a e14 t) r) B₂0 = (Polynomial.X * Zp * Polynomial.C b1'_Ur).eval t := by
        rw [hBUr]; simp only [Zp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination t * b1'_Ur * hZmul
      have hC1Ur' : (s * A10_4 + (A0p4 + s * A11_4) * t) * eval (upperProf P (update a e14 t) r) A₁00 = (Polynomial.X * Zp * Polynomial.C (eval (upperProf P a r) c1p)).eval t := by
        rw [hC1Ur]; simp only [Zp, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination t * eval (upperProf P a r) c1p * hZmul
      have hAUr' : (s * A10_4 + (A0p4 + s * A11_4) * t) * eval (upperProf P (update a e14 t) r) A₀01 = A0_Urp.eval t := by
        rw [hAUr]; simp only [A0_Urp, denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination (s * eval (upperProf P a r) a11_0 + t * eval (upperProf P a r) (pderiv w02SubB a1)) * hZmul
      rw [eval_update_rename_lower_indep 0 e14 he14_bit0 a t B₂0, eval_update_rename_lower_indep 0 e14 he14_bit0 a t A₀01,
        hBL0, hAL0, comp_update_lowerInitSub_eq 1 e14 (w3Sub 3) he14_L1 a t, eval_update_linear (hB₂0_deg (w3Sub 3)), hB20_y3, map_zero, zero_add,
        eval_update_linear (hA₀01_deg (w3Sub 3))] at hcr
      dsimp only [Pt]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      rw [← hAUr']
      have h1 : (Zp.eval t * b1_U1) = (Zp * Polynomial.C b1_U1).eval t := by simp
      have h2 : (denp.eval t * (s * eval (upperProf P a 1) a10) + Zp.eval t * eval (upperProf P a 1) a1) =
          (denp * Polynomial.C (s * eval (upperProf P a 1) a10) + Zp * Polynomial.C (eval (upperProf P a 1) a1)).eval t := by simp
      have h3 : t * Zp.eval t * b1'_Ur = (Polynomial.X * Zp * Polynomial.C b1'_Ur).eval t := by simp
      have h4 : t * Zp.eval t * eval (upperProf P a r) c1p = (Polynomial.X * Zp * Polynomial.C (eval (upperProf P a r) c1p)).eval t := by simp
      rw [h1, h2, ← hBU1', ← hAU1']
      have hcr' : eval (upperProf P (update a e14 t) 1) B₂0 * (t * eval (a ∘ lowerInitSub 1) b1 * AL0 * eval (upperProf P (update a e14 t) r) A₀01 +
            s * eval (a ∘ lowerInitSub 0) b1 * (eval (a ∘ lowerInitSub 1) a0 + t * eval (a ∘ lowerInitSub 1) a1) * eval (upperProf P (update a e14 t) r) A₁00) =
        t * eval (a ∘ lowerInitSub 1) b1 * AL0 * eval (upperProf P (update a e14 t) r) B₂0 * eval (upperProf P (update a e14 t) 1) A₀01 := hcr
      have h3' : t * Zp.eval t * b1'_Ur = (s * A10_4 + (A0p4 + s * A11_4) * t) * eval (upperProf P (update a e14 t) r) B₂0 := h3.trans hBUr'.symm
      have h4' : t * Zp.eval t * eval (upperProf P a r) c1p = (s * A10_4 + (A0p4 + s * A11_4) * t) * eval (upperProf P (update a e14 t) r) A₁00 := h4.trans hC1Ur'.symm
      linear_combination (s * A10_4 + (A0p4 + s * A11_4) * t) ^ 2 * hcr' + ((s * A10_4 + (A0p4 + s * A11_4) * t) * eval (upperProf P (update a e14 t) 1) B₂0 *
          (s * eval (a ∘ lowerInitSub 0) b1 * (eval (a ∘ lowerInitSub 1) a0 + t * eval (a ∘ lowerInitSub 1) a1))) * h4' -
        ((s * A10_4 + (A0p4 + s * A11_4) * t) * eval (upperProf P (update a e14 t) 1) A₀01 * (t * eval (a ∘ lowerInitSub 1) b1 * AL0)) * h3'
    have hc3 := congrArg (fun r' : Polynomial K ↦ r'.coeff 3) hPt
    dsimp only [Pt, denp, Zp, A0_Urp] at hc3
    -- Evaluate `coeff 3` cleanly via a helper lemma!
    have hcoeff3 : ∀ (z1 d0 d1 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : K), ((-Polynomial.C z1 * Polynomial.X) * Polynomial.C c1 * (Polynomial.X * Polynomial.C c2 *
                (Polynomial.X * (Polynomial.C d0 + Polynomial.C d1 * Polynomial.X) * Polynomial.C c3 +
                  (-Polynomial.C z1 * Polynomial.X) * (Polynomial.C c4 + Polynomial.X * Polynomial.C c5)) + Polynomial.X * (-Polynomial.C z1 * Polynomial.X) * Polynomial.C c6 *
                (Polynomial.C c7 + Polynomial.X * Polynomial.C c8)) -
          Polynomial.X ^ 2 * (-Polynomial.C z1 * Polynomial.X) * Polynomial.C c9 * ((Polynomial.C d0 + Polynomial.C d1 * Polynomial.X) * Polynomial.C c10 +
              (-Polynomial.C z1 * Polynomial.X) * Polynomial.C c11)).coeff 3 = -z1 * c1 * (c2 * (d0 * c3 - z1 * c4) - z1 * c6 * c7) + z1 * c9 * d0 * c10 := by
      intro z1 d0 d1 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      simp [pow_two, Polynomial.coeff_X,
Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]; ring
    rw [Polynomial.coeff_zero, hcoeff3] at hc3
    have hfac : s ^ 3 * B2_4 * A10_4 * (R4 * eval (a ∘ lowerInitSub 1) a0 * eval (a ∘ lowerInitSub 0) b1 * b1_U1 * eval (upperProf P a r) c1p + eval (a ∘ lowerInitSub 1) b1 * AL0 *
            (eval (upperProf P a 1) a10 * b1'_Ur - b1_U1 * (eval (upperProf P a r) a10p - R4 * eval (upperProf P a r) a11_0))) = 0 := by
      dsimp only [R4, B2_4, A10_4] at hc3 ⊢; field_simp [haA10_4]; linear_combination hc3
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hae04) haB2_4) haA10_4)
  -- **Step 6d:** For `r = 3`, `hcoeff1_swap` kills `a10p(U₃) - R4 * a11_0(U₃) = 0`, and `hW_b1p_c1p_w12`
  -- makes `c1p(U₃) / b1'(U₃)` indep of `s = e04`, forcing `a0(L₀) * b11(U₁) = a1(L₀) * b01(U₁)`!
  have hU1_e04_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy3 : w3Sub 3 ∉ Q.vars)
      (hQw : w12SubB ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a e04 s) 1) Q = eval (upperProf P a 1) Q := by
    refine eval_upperProf_update_indep hMA 1 e04 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · exact hQw (by
        have h2 : u = w12SubB := eq_of_insertNth_eq_upperInitSub 1 u w12SubB _ hw12_U1.1 heq hw12_U1.2
        rwa [← h2])
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hQy0 (by rwa [show upSlot 1 0 = w3Sub 0 by decide] at hmem))
      · exact False.elim (hm rfl)
      · exact by decide
      · exact by decide
      · exact False.elim (hQy3 (by rwa [show upSlot 1 4 = w3Sub 3 by decide] at hmem))
  have hUr_e04_ind (r : Fin 5) (hr : r = 2 ∨ r = 3) (Q : MvPolynomial NonTop4 K)
      (hQy0 : w3Sub 0 ∉ Q.vars) (hQy3 : w3Sub 3 ∉ Q.vars) (hQw : w12SubB ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a e04 s) r) Q = eval (upperProf P a r) Q := by
    have hw12_Ur : Cube.weight (Fin.insertNth r true w12SubB.1) < 4 ∧ upperInitSub r w12SubB = e04 := by rcases hr with rfl | rfl <;> decide
    refine eval_upperProf_update_indep hMA r e04 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · exact hQw (by
        have h2 : u = w12SubB := eq_of_insertNth_eq_upperInitSub r u w12SubB _ hw12_Ur.1 heq hw12_Ur.2
        rwa [← h2])
    · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hQy0 (by rwa [show upSlot r 0 = w3Sub 0 by rcases hr with rfl | rfl <;> decide] at hmem))
      · exact by decide
      · rcases hr with rfl | rfl
        · exact False.elim (hm rfl)
        · exact by decide
      · rcases hr with rfl | rfl
        · exact by decide
        · exact False.elim (hm rfl)
      · exact False.elim (hQy3 (by rwa [show upSlot r 4 = w3Sub 3 by rcases hr with rfl | rfl <;> decide] at hmem))
  have ha0_b11_L0_U1 : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → eval (a ∘ lowerInitSub 0) a0 * eval (upperProf P a 1) b11 =
        eval (a ∘ lowerInitSub 0) a1 * eval (upperProf P a 1) b01 := by
    have hpoly : rename (lowerInitSub 0) a0 * clearedUpperEval P 1 b11 -
        rename (lowerInitSub 0) a1 * clearedUpperEval P 1 b01 = 0 := by
      let G7 : MvPolynomial (InitialVertex 4) K := rename (lowerInitSub 4) B₂ * rename (lowerInitSub 4) A₁_y10 * rename (lowerInitSub 1) b1 * clearedUpperEval P 1 a10 *
        clearedUpperEval P 3 b01' * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have hG7 : G7 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (rename_lowerInitSub_ne_zero 4 hB₂_ne) (rename_lowerInitSub_ne_zero 4 hA₁_y10_ne))
          (rename_lowerInitSub_ne_zero 1 hb1_ne)) (clearedUpperEval_ne_zero h 1 ha10_deg ha10_ne))
          (clearedUpperEval_ne_zero h 3 hb01'_deg hb01'_ne)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G7) hG7 fun a ha ↦ ?_
      simp only [G7, map_mul, map_prod, eval_rename] at ha
      have haB2_4 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
      have haA10_4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
      have hab1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have haa10_1 : eval (upperProf P a 1) a10 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        rw [eval_clearedUpperEval 1 ha10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hab01'_3 : eval (upperProf P a 3) b01' ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        rw [eval_clearedUpperEval 3 hb01'_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      -- Substitute `c1p = (c1p_0 / b01') * b1'` (from `hW_b1p_c1p_w12`!) into `ht3_E2 3` as `s = e04` varies!
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP0 : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e04 then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP0_ev (s : K) : badP0.eval s = eval (update a e04 s) Gbad := by
        dsimp only [badP0]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e04 <;> simp [hx]
      have hbadP0_ne : badP0 ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e04)) h0
        rw [hbadP0_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
      let R4 := eval (a ∘ lowerInitSub 4) B₂ / eval (a ∘ lowerInitSub 4) A₁_y10
      let c0_3 := eval (upperProf P a 3) (evalZeroVar w12SubB c1p)
      let b0_3 := eval (upperProf P a 3) b01'
      let linB : Polynomial K := Polynomial.C b0_3 + Polynomial.X * Polynomial.C (eval (upperProf P a 3) b11')
      have hlinB_ne : linB ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) h0
        simp [linB] at h1; exact hab01'_3 h1
      let badP : Polynomial K := Polynomial.X * linB * badP0
      have hbadP_ne : badP ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hlinB_ne) hbadP0_ne
      have hlin := lin_coeffs_eq_zero_outside
        (R4 * eval (a ∘ lowerInitSub 1) a0 * eval (a ∘ lowerInitSub 0) b1 * c0_3 * eval (upperProf P a 1) b01 +
          eval (a ∘ lowerInitSub 1) b1 * eval (upperProf P a 1) a10 * b0_3 * eval (a ∘ lowerInitSub 0) a0)
        (R4 * eval (a ∘ lowerInitSub 1) a0 * eval (a ∘ lowerInitSub 0) b1 * c0_3 * eval (upperProf P a 1) b11 +
          eval (a ∘ lowerInitSub 1) b1 * eval (upperProf P a 1) a10 * b0_3 * eval (a ∘ lowerInitSub 0) a1)
        badP hbadP_ne fun s hs ↦ by
          dsimp only [badP] at hs; simp only [Polynomial.eval_mul, Polynomial.eval_X, hbadP0_ev] at hs
          have hs0 : s ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hs)
          have hlinB_s : b0_3 + s * eval (upperProf P a 3) b11' ≠ 0 := by
            have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
            simp only [linB, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h1
            exact h1
          have hsA : ∀ m : Fin 5, eval (update a e04 s) (lowerA4 (polyFn P) m) ≠ 0 := by
            have h1 := right_ne_zero_of_mul hs; dsimp only [Gbad] at h1; rw [map_prod] at h1
            exact fun m ↦ (Finset.prod_ne_zero_iff.mp h1) m (Finset.mem_univ m)
          have hB2_s : eval (update a e04 s ∘ lowerInitSub 4) B₂ ≠ 0 := by
            rw [eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 B₂ hB₂_y0 a s]; exact haB2_4
          have hA10_s : eval (update a e04 s ∘ lowerInitSub 4) A₁_y10 ≠ 0 := by
            rw [eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 A₁_y10 hA₁_y10_y0 a s]; exact haA10_4
          have ht3 := ht3_E2 3 (Or.inr rfl) (update a e04 s) hsA (by rw [update_self]; exact hs0) hB2_s hA10_s
          have hsw := hcoeff1_swap (update a e04 s) hsA
          have hcancel_sw : eval (upperProf P (update a e04 s) 3) a10p -
              (eval (update a e04 s ∘ lowerInitSub 4) B₂ / eval (update a e04 s ∘ lowerInitSub 4) A₁_y10) * eval (upperProf P (update a e04 s) 3) a11_0 = 0 := by
            field_simp [hA10_s]; linear_combination hsw
          dsimp only at ht3; rw [hcancel_sw, mul_zero, sub_zero, update_self, eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 B₂ hB₂_y0 a s,
            eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 A₁_y10 hA₁_y10_y0 a s, eval_update_rename_lower_indep 1 e04 he04_bit1 a s a0,
            eval_update_rename_lower_indep 1 e04 he04_bit1 a s b1,
            eval_update_lower_indep_of_notMem 0 e04 (w3Sub 3) he04_L0 b1 (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))) a s,
            eval_update_lower_indep_of_notMem 0 e04 (w3Sub 3) he04_L0 a0 (notMem_vars_evalZeroVar (w3Sub 3) A₀01) a s,
            eval_update_lower_indep_of_notMem 0 e04 (w3Sub 3) he04_L0 a1 (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3))) a s,
            hU1_e04_ind b01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))) (notMem_vars_evalZeroVar w12SubB b1) a s,
            hU1_e04_ind b11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))) (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w12SubB)) a s,
            hU1_e04_ind a10 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01)) (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w12SubB)) a s,
            hUr_e04_ind 3 (Or.inr rfl) b01' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar w12SubB b1)) a s,
            hUr_e04_ind 3 (Or.inr rfl) b11' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w12SubB))) a s] at ht3
          have hW_ev : b0_3 * eval (upperProf P (update a e04 s) 3) c1p = (b0_3 + s * eval (upperProf P a 3) b11') * c0_3 := by
            have hc := cross_update_of_pairWronskian_zero (hb1'_deg w12SubB) (hc1p_deg w12SubB) hW_b1p_c1p_w12
              (upperProf P (update a e04 s) 3) 0
            rw [← eval_evalZeroVar, ← eval_evalZeroVar] at hc
            have hb1'_ev : eval (upperProf P (update a e04 s) 3) b1' = b0_3 + s * eval (upperProf P a 3) b11' := by
              rw [hb1'_sp, map_add, map_mul, eval_X, upperProf_eq_of_upperInitSub _ 3 w12SubB (by decide) (by decide : upperInitSub 3 w12SubB = e04), update_self,
                hUr_e04_ind 3 (Or.inr rfl) b01' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
                  (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))
                  (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar w12SubB b1)) a s,
                hUr_e04_ind 3 (Or.inr rfl) b11' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
                  (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))
                  (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w12SubB))) a s]
            have h0b : evalZeroVar w12SubB b1' = b01' := by
              show evalZeroVar w12SubB (pderiv w02SubB b1) = pderiv w02SubB (evalZeroVar w12SubB b1)
              rw [pderiv_evalZeroVar_of_ne (by decide : w02SubB ≠ w12SubB)]
            rw [hb1'_ev, h0b, hUr_e04_ind 3 (Or.inr rfl) b01' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar w12SubB b1)) a s, hUr_e04_ind 3 (Or.inr rfl) (evalZeroVar w12SubB c1p)
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₁00_y0)))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₁00_deg (w3Sub 3)))))
                (notMem_vars_evalZeroVar w12SubB c1p) a s] at hc
            linear_combination hc
          have hfac : (b0_3 + s * eval (upperProf P a 3) b11') * ((R4 * eval (a ∘ lowerInitSub 1) a0 * eval (a ∘ lowerInitSub 0) b1 * c0_3 * eval (upperProf P a 1) b01 +
                  eval (a ∘ lowerInitSub 1) b1 * eval (upperProf P a 1) a10 * b0_3 * eval (a ∘ lowerInitSub 0) a0) +
                (R4 * eval (a ∘ lowerInitSub 1) a0 * eval (a ∘ lowerInitSub 0) b1 * c0_3 * eval (upperProf P a 1) b11 +
                  eval (a ∘ lowerInitSub 1) b1 * eval (upperProf P a 1) a10 * b0_3 * eval (a ∘ lowerInitSub 0) a1) * s) = 0 := by
            linear_combination b0_3 * ht3 -
              R4 * eval (a ∘ lowerInitSub 1) a0 * eval (a ∘ lowerInitSub 0) b1 * (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) * hW_ev
          exact (mul_eq_zero.mp hfac).resolve_left hlinB_s
      have helim : eval (a ∘ lowerInitSub 1) b1 * eval (upperProf P a 1) a10 * b0_3 * (eval (a ∘ lowerInitSub 0) a0 * eval (upperProf P a 1) b11 -
            eval (a ∘ lowerInitSub 0) a1 * eval (upperProf P a 1) b01) = 0 := by
        linear_combination eval (upperProf P a 1) b11 * hlin.1 - eval (upperProf P a 1) b01 * hlin.2
      have hinner := (mul_eq_zero.mp helim).resolve_left (mul_ne_zero (mul_ne_zero hab1_1 haa10_1) hab01'_3)
      simp only [map_sub, map_mul, eval_rename, eval_clearedUpperEval 1 hb11_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)]
      linear_combination (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) * hinner
    intro a haA
    have h1 := congrArg (MvPolynomial.eval a) hpoly
    simp only [map_zero, map_sub, map_mul, eval_rename, eval_clearedUpperEval 1 hb11_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)] at h1
    have hfac : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) * (eval (a ∘ lowerInitSub 0) a0 * eval (upperProf P a 1) b11 -
          eval (a ∘ lowerInitSub 0) a1 * eval (upperProf P a 1) b01) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k))
  -- **Step 6e:** Kill `a01 ≠ 0` by sending `v_w12 := lowerInitSub 0 w12SubB = (0,0,1,1,0) → 0` in `ha0_b11_L0_U1`!
  have ha01_eq_zero : a01 = 0 := by
    by_contra ha01_ne
    let vw : InitialVertex 4 := lowerInitSub 0 w12SubB
    have hU1_vw_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy3 : w3Sub 3 ∉ Q.vars)
        (a : InitialData 4 K) (s : K) :
        eval (upperProf P (update a vw s) 1) Q = eval (upperProf P a 1) Q := by
      refine eval_upperProf_update_indep hMA 1 vw Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
      · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
        simp only [Fin.insertNth_apply_same] at h1
        exact Bool.noConfusion (h1.trans (by decide : vw.1 1 = false))
      · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hQy0 (by rwa [show upSlot 1 0 = w3Sub 0 by decide] at hmem))
        · exact False.elim (hm rfl)
        · exact by decide
        · exact by decide
        · exact False.elim (hQy3 (by rwa [show upSlot 1 4 = w3Sub 3 by decide] at hmem))
    let G8 : MvPolynomial (InitialVertex 4) K := rename (lowerInitSub 0) a01 * clearedUpperEval P 1 b01 * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG8 : G8 ≠ 0 := mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 ha01_ne)
        (clearedUpperEval_ne_zero h 1 hb01_deg hb01_ne)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG8
    simp only [G8, map_mul, map_prod, eval_rename] at ha
    have haa01 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have hab01 : eval (upperProf P a 1) b01 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = vw then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a vw s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = vw <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a vw)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    have hlin := lin_coeffs_eq_zero_outside
      (-eval (a ∘ lowerInitSub 0) a01 * eval (upperProf P a 1) b01)
      (eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 1) b11 -
        eval (a ∘ lowerInitSub 0) a11 * eval (upperProf P a 1) b01)
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ m : Fin 5, eval (update a vw s) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
        have hcr := ha0_b11_L0_U1 (update a vw s) hsA
        rw [comp_update_lowerInitSub_eq 0 vw w12SubB rfl a s, eval_update_linear (ha0_deg w12SubB), ha0_w12, map_zero, zero_add, eval_update_linear (ha1_deg w12SubB),
          hU1_vw_ind b11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))) a s,
          hU1_vw_ind b01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))) a s] at hcr
        linear_combination hcr
    exact mul_ne_zero (neg_ne_zero.mpr haa01) hab01 hlin.1
  -- **Step 6f (Kill `a01 = 0`):** Now `a1 = X w12SubB * a11`, `a0 = X w12SubB * a10`, `A₀01 = X w12SubB * (a10 + X y₃ * a11)`!
  have ha1_fac : a1 = X w12SubB * a11 := by rw [ha1_sp, ha01_eq_zero, zero_add]
  have ha1_ne : a1 ≠ 0 := fun h0 ↦ ha11_w02_ne (by show evalZeroVar w02SubB (pderiv w12SubB a1) = 0; rw [h0, map_zero, map_zero])
  have ha11_ne : a11 ≠ 0 := fun h0 ↦ ha1_ne (by rw [ha1_fac, h0, mul_zero])
  -- 1) From `hE1_b11_b01_ev` (`b11(U₀) * a0(L₁) = b01(U₀) * a1(L₁)`), prove `u2 ∣ b01'` and `u2 ∤ b11'`!
  have hb01'_u2_and_b11'_not : evalZeroVar u2SubB b01' = 0 ∧ evalZeroVar u2SubB b11' ≠ 0 := by
    let v5 : InitialVertex 4 := lowerInitSub 1 w02SubB
    have hu2_U0 : Cube.weight (Fin.insertNth 0 true u2SubB.1) < 4 ∧ upperInitSub 0 u2SubB = v5 := by decide
    have hU0_v5_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
        (hQy3 : w3Sub 3 ∉ Q.vars) (hQu : u2SubB ∉ Q.vars) (a : InitialData 4 K) (s : K) :
        eval (upperProf P (update a v5 s) 0) Q = eval (upperProf P a 0) Q := by
      refine eval_upperProf_update_indep hMA 0 v5 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
      · exact hQu (by
          have h2 : u = u2SubB := eq_of_insertNth_eq_upperInitSub 0 u u2SubB _ hu2_U0.1 heq hu2_U0.2
          rwa [← h2])
      · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hm rfl)
        · exact False.elim (hQy0 (by rwa [show upSlot 0 1 = w3Sub 0 by decide] at hmem))
        · exact False.elim (hQy1 (by rwa [show upSlot 0 2 = w3Sub 1 by decide] at hmem))
        · exact by decide
        · exact False.elim (hQy3 (by rwa [show upSlot 0 4 = w3Sub 3 by decide] at hmem))
    have hrel_p : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → eval (upperProf P a 0) b11' * eval (a ∘ lowerInitSub 1) a10 =
          eval (upperProf P a 0) b01' * eval (a ∘ lowerInitSub 1) a11 := by
      have hpoly : clearedUpperEval P 0 b11' * rename (lowerInitSub 1) a10 -
          clearedUpperEval P 0 b01' * rename (lowerInitSub 1) a11 = 0 := by
        let wU0 : InitialVertex 4 := upperInitSub 0 w02SubB
        let wL1 : InitialVertex 4 := lowerInitSub 1 w12SubB
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := X wU0 * X wL1 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
          (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero wU0) (MvPolynomial.X_ne_zero wL1))
            (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
        simp only [map_mul, eval_X, map_prod] at ha
        have hawU0 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
        have hawL1 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have hcr := hE1_b11_b01_ev a haA
        change eval (upperProf P a 0) b11 * eval (a ∘ lowerInitSub 1) a0 = eval (upperProf P a 0) b01 * eval (a ∘ lowerInitSub 1) a1 at hcr
        rw [hb11_fac, hb01_fac, ha0_fac, ha1_fac] at hcr
        simp only [map_mul, eval_X] at hcr
        have h1 : upperProf P a 0 w02SubB = a wU0 := upperProf_eq_of_upperInitSub a 0 w02SubB (by decide) rfl
        have h2 : (a ∘ lowerInitSub 1) w12SubB = a wL1 := rfl
        rw [h1, h2] at hcr
        have hfac : (a wU0 * a wL1) * (eval (upperProf P a 0) b11' * eval (a ∘ lowerInitSub 1) a10 -
            eval (upperProf P a 0) b01' * eval (a ∘ lowerInitSub 1) a11) = 0 := by linear_combination hcr
        have hinner := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hawU0 hawL1)
        simp only [map_sub, map_mul, eval_rename, eval_clearedUpperEval 0 hb11'_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 0 hb01'_deg a (fun k _ ↦ haA k)]
        linear_combination (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) * hinner
      intro a haA
      have h1 := congrArg (MvPolynomial.eval a) hpoly
      simp only [map_zero, map_sub, map_mul, eval_rename, eval_clearedUpperEval 0 hb11'_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 0 hb01'_deg a (fun k _ ↦ haA k)] at h1
      have hfac : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) * (eval (upperProf P a 0) b11' * eval (a ∘ lowerInitSub 1) a10 -
            eval (upperProf P a 0) b01' * eval (a ∘ lowerInitSub 1) a11) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k))
    have hv5_kill : ∀ (F1 F0 : MvPolynomial NonTop4 K), (∀ v, F1.degreeOf v ≤ 1) → (∀ v, F0.degreeOf v ≤ 1) → w3Sub 0 ∉ F1.vars → w3Sub 1 ∉ F1.vars → w3Sub 3 ∉ F1.vars →
        w3Sub 0 ∉ F0.vars → w3Sub 1 ∉ F0.vars → w3Sub 3 ∉ F0.vars → (∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
          eval (upperProf P a 0) F1 * eval (a ∘ lowerInitSub 1) a10 = eval (upperProf P a 0) F0 * eval (a ∘ lowerInitSub 1) a11) → evalZeroVar u2SubB F0 = 0 := by
      intro F1 F0 hF1d hF0d hF1y0 hF1y1 hF1y3 hF0y0 hF0y1 hF0y3 hrel
      by_contra hF0_ne
      let G9 : MvPolynomial (InitialVertex 4) K := rename (lowerInitSub 1) a11_0 * clearedUpperEval P 0 (evalZeroVar u2SubB F0) * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have hG9 : G9 ≠ 0 := mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 1 ha11_w02_ne)
          (clearedUpperEval_ne_zero h 0 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hF0d v)) hF0_ne))
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
      obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG9
      simp only [G9, map_mul, map_prod, eval_rename] at ha
      have haa11 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have haF0 : eval (upperProf P a 0) (evalZeroVar u2SubB F0) ≠ 0 := by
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
      let Ps : Polynomial K := (Polynomial.C (eval (upperProf P a 0) (evalZeroVar u2SubB F1)) + Polynomial.X * Polynomial.C (eval (upperProf P a 0) (pderiv u2SubB F1))) *
            (Polynomial.X * Polynomial.C (eval (a ∘ lowerInitSub 1) a10p)) -
          (Polynomial.C (eval (upperProf P a 0) (evalZeroVar u2SubB F0)) + Polynomial.X * Polynomial.C (eval (upperProf P a 0) (pderiv u2SubB F0))) *
            (Polynomial.C (eval (a ∘ lowerInitSub 1) a11_0) + Polynomial.X * Polynomial.C (eval (a ∘ lowerInitSub 1) (pderiv w02SubB a11)))
      have hPs : Ps = 0 := poly_eq_zero_of_eval_zero_outside Ps badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ m : Fin 5, eval (update a v5 s) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
        have hcr := hrel (update a v5 s) hsA
        have hU0u : upperProf P (update a v5 s) 0 u2SubB = s := by
          rw [upperProf_eq_of_upperInitSub _ 0 u2SubB hu2_U0.1 hu2_U0.2, update_self]
        have hlinU (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
            (hy0 : w3Sub 0 ∉ Q.vars) (hy1 : w3Sub 1 ∉ Q.vars) (hy3 : w3Sub 3 ∉ Q.vars) :
            eval (upperProf P (update a v5 s) 0) Q = eval (upperProf P a 0) (evalZeroVar u2SubB Q) + s * eval (upperProf P a 0) (pderiv u2SubB Q) := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd u2SubB)]
          rw [map_add, map_mul, eval_X, hU0u, hU0_v5_ind (pderiv u2SubB Q) (notMem_vars_pd_of_notMem _ _ _ hy0) (notMem_vars_pd_of_notMem _ _ _ hy1)
              (notMem_vars_pd_of_notMem _ _ _ hy3) (notMem_vars_pderiv_of_degreeOf_le_one (hQd u2SubB)) a s,
            hU0_v5_ind (evalZeroVar u2SubB Q) (notMem_vars_ez_of_notMem _ _ _ hy0) (notMem_vars_ez_of_notMem _ _ _ hy1)
              (notMem_vars_ez_of_notMem _ _ _ hy3) (notMem_vars_evalZeroVar u2SubB Q) a s]; ring
        rw [hlinU F1 hF1d hF1y0 hF1y1 hF1y3, hlinU F0 hF0d hF0y0 hF0y1 hF0y3, comp_update_lowerInitSub_eq 1 v5 w02SubB rfl a s,
          eval_update_linear (ha10_deg w02SubB), ha10_w02, map_zero, zero_add, eval_update_linear (ha11_deg w02SubB)] at hcr
        simp only [Ps, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination hcr
      have hc0 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) hPs
      simp only [Ps, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, zero_mul, mul_zero, add_zero, zero_sub, neg_eq_zero] at hc0
      exact mul_ne_zero haF0 haa11 hc0
    have hb01'_u2 : evalZeroVar u2SubB b01' = 0 := hv5_kill b11' b01' hb11'_deg hb01'_deg
      (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
      (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1)))
      (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))
      (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
      (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1)))
      (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))
      hrel_p
    refine ⟨hb01'_u2, fun hb11'_u2 ↦ ?_⟩
    set b01'' := pderiv u2SubB b01'; set b11'' := pderiv u2SubB b11'
    have h01f : b01' = X u2SubB * b01'' := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb01'_deg u2SubB); rwa [hb01'_u2, add_zero] at h1
    have h11f : b11' = X u2SubB * b11'' := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb11'_deg u2SubB); rwa [hb11'_u2, add_zero] at h1
    have hb01''_ne : b01'' ≠ 0 := fun h0 ↦ hb01'_ne (by rw [h01f, h0, mul_zero])
    have hrel_pp : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → eval (upperProf P a 0) b11'' * eval (a ∘ lowerInitSub 1) a10 =
          eval (upperProf P a 0) b01'' * eval (a ∘ lowerInitSub 1) a11 := by
      have hpoly : clearedUpperEval P 0 b11'' * rename (lowerInitSub 1) a10 -
          clearedUpperEval P 0 b01'' * rename (lowerInitSub 1) a11 = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := X v5 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
          (mul_ne_zero (MvPolynomial.X_ne_zero v5) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
        rw [map_mul, eval_X, map_prod] at ha
        have hav5 := left_ne_zero_of_mul ha
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have hcr := hrel_p a haA
        have hU0u : upperProf P a 0 u2SubB = a v5 := by rw [upperProf_eq_of_upperInitSub a 0 u2SubB hu2_U0.1 hu2_U0.2]
        rw [h01f, h11f] at hcr; simp only [map_mul, eval_X, hU0u] at hcr
        have hfac : a v5 * (eval (upperProf P a 0) b11'' * eval (a ∘ lowerInitSub 1) a10 -
            eval (upperProf P a 0) b01'' * eval (a ∘ lowerInitSub 1) a11) = 0 := by linear_combination hcr
        have hinner := (mul_eq_zero.mp hfac).resolve_left hav5
        have hb11''_deg : ∀ v, b11''.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11'_deg v)
        have hb01''_deg : ∀ v, b01''.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01'_deg v)
        simp only [map_sub, map_mul, eval_rename, eval_clearedUpperEval 0 hb11''_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 0 hb01''_deg a (fun k _ ↦ haA k)]
        linear_combination (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) * hinner
      intro a haA
      have h1 := congrArg (MvPolynomial.eval a) hpoly
      have hb11''_deg : ∀ v, b11''.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11'_deg v)
      have hb01''_deg : ∀ v, b01''.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01'_deg v)
      simp only [map_zero, map_sub, map_mul, eval_rename, eval_clearedUpperEval 0 hb11''_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 0 hb01''_deg a (fun k _ ↦ haA k)] at h1
      have hfac : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) * (eval (upperProf P a 0) b11'' * eval (a ∘ lowerInitSub 1) a10 -
            eval (upperProf P a 0) b01'' * eval (a ∘ lowerInitSub 1) a11) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k))
    have h0 := hv5_kill b11'' b01''
      (fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb11'_deg v)) (fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb01'_deg v))
      (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))))
      (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))))
      (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))))
      (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))))
      (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))))
      (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))))
      hrel_pp
    exact hb01''_ne (by rwa [evalZeroVar_eq_self_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hb01'_deg u2SubB))] at h0)
  obtain ⟨hb01'_u2, hb11'_u2_ne⟩ := hb01'_u2_and_b11'_not
  have hb11'_ne : b11' ≠ 0 := fun h0 ↦ hb11'_u2_ne (by rw [h0, map_zero])
  -- 2) From `(E1)` with `a01 = 0` + `hE1_b11_b01_ev` + `ha0_b11_L0_U1`, get `hE1_z0` and `hE1_z1`!
  have hE1_z0_z1 :
      (∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 0) b01 * eval (upperProf P a 1) a10 =
          eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a10 * eval (upperProf P a 0) a10 * eval (upperProf P a 1) b01) ∧
      (∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → eval (upperProf P a 1) a11 * eval (upperProf P a 0) a10 =
          eval (upperProf P a 0) a11 * eval (upperProf P a 1) a10) := by
    have hE1_Z4 (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
        (hae04 : a e04 ≠ 0) (hae14 : a e14 ≠ 0) (haL0w12 : (a ∘ lowerInitSub 0) w12SubB ≠ 0)
        (haZ4 : lowerZ P id a 4 ≠ 0)
        (haAL0 : eval (a ∘ lowerInitSub 0) A₀01 ≠ 0) (haAL1 : eval (a ∘ lowerInitSub 1) A₀01 ≠ 0) :
        eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 0) b01 * (eval (upperProf P a 1) a10 + lowerZ P id a 4 * eval (upperProf P a 1) a11) =
          eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a10 * eval (upperProf P a 1) b01 *
            (eval (upperProf P a 0) a10 + lowerZ P id a 4 * eval (upperProf P a 0) a11) := by
      have hcr := hE1 a haA
      have h0 := hE1_b11_b01_ev a haA
      have h1 := ha0_b11_L0_U1 a haA
      have hL1w12 : (a ∘ lowerInitSub 1) w12SubB = (a ∘ lowerInitSub 0) w12SubB := congrArg a (by decide)
      have hU0w12 : upperProf P a 0 w12SubB = a e14 := by
        rw [upperProf_eq_of_upperInitSub a 0 w12SubB (by decide) (by decide : upperInitSub 0 w12SubB = e14)]
      have hU1w12 : upperProf P a 1 w12SubB = a e04 := by rw [upperProf_eq_of_upperInitSub a 1 w12SubB hw12_U1.1 hw12_U1.2]
      have hU0y3 : upperProf P a 0 (w3Sub 3) = lowerZ P id a 4 := by
        rw [← show upSlot 0 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide : (4 : Fin 5) ≠ 0)]
      have hU1y3 : upperProf P a 1 (w3Sub 3) = lowerZ P id a 4 := by
        rw [← show upSlot 1 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide : (4 : Fin 5) ≠ 1)]
      have hL0y3 : (a ∘ lowerInitSub 0) (w3Sub 3) = a e04 := by change a (lowerInitSub 0 (w3Sub 3)) = a e04; rw [← he04_L0]
      have hL1y3 : (a ∘ lowerInitSub 1) (w3Sub 3) = a e14 := by change a (lowerInitSub 1 (w3Sub 3)) = a e14; rw [← he14_L1]
      have hAL0_eq : eval (a ∘ lowerInitSub 0) A₀01 = (a ∘ lowerInitSub 0) w12SubB * (eval (a ∘ lowerInitSub 0) a10 + a e04 * eval (a ∘ lowerInitSub 0) a11) := by
        rw [hA001_sp, ha0_fac, ha1_fac]; simp only [map_add, map_mul, eval_X, hL0y3]; ring
      have hAL1_eq : eval (a ∘ lowerInitSub 1) A₀01 = (a ∘ lowerInitSub 0) w12SubB * (eval (a ∘ lowerInitSub 1) a10 + a e14 * eval (a ∘ lowerInitSub 1) a11) := by
        rw [hA001_sp, ha0_fac, ha1_fac]; simp only [map_add, map_mul, eval_X, hL1y3, hL1w12]; ring
      have hb0_fac : eval (a ∘ lowerInitSub 1) a10 * eval (upperProf P a 0) b1 =
          eval (upperProf P a 0) b01 * (eval (a ∘ lowerInitSub 1) a10 + a e14 * eval (a ∘ lowerInitSub 1) a11) := by
        rw [hb1_sp, map_add, map_mul, eval_X, hU0w12]
        change eval (upperProf P a 0) b11 * eval (a ∘ lowerInitSub 1) a0 = eval (upperProf P a 0) b01 * eval (a ∘ lowerInitSub 1) a1 at h0
        rw [ha0_fac, ha1_fac, map_mul, map_mul, eval_X, hL1w12] at h0
        have h0' : eval (upperProf P a 0) b11 * eval (a ∘ lowerInitSub 1) a10 = eval (upperProf P a 0) b01 * eval (a ∘ lowerInitSub 1) a11 :=
          (mul_eq_zero.mp (show (a ∘ lowerInitSub 0) w12SubB * (eval (upperProf P a 0) b11 * eval (a ∘ lowerInitSub 1) a10 -
            eval (upperProf P a 0) b01 * eval (a ∘ lowerInitSub 1) a11) = 0 by linear_combination h0)).resolve_left haL0w12 |> sub_eq_zero.mp
        linear_combination a e14 * h0'
      have hb1_fac' : eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 1) b1 =
          eval (upperProf P a 1) b01 * (eval (a ∘ lowerInitSub 0) a10 + a e04 * eval (a ∘ lowerInitSub 0) a11) := by
        rw [hb1_sp, map_add, map_mul, eval_X, hU1w12]
        rw [ha0_fac, ha1_fac, map_mul, map_mul, eval_X] at h1
        have h1' : eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 1) b11 = eval (a ∘ lowerInitSub 0) a11 * eval (upperProf P a 1) b01 :=
          (mul_eq_zero.mp (show (a ∘ lowerInitSub 0) w12SubB * (eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 1) b11 -
            eval (a ∘ lowerInitSub 0) a11 * eval (upperProf P a 1) b01) = 0 by linear_combination h1)).resolve_left haL0w12 |> sub_eq_zero.mp
        linear_combination a e04 * h1'
      change eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) A₀01 * eval (upperProf P a 0) B₂0 * eval (upperProf P a 1) A₀01 =
          eval (a ∘ lowerInitSub 0) B₂0 * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a 0) A₀01 * eval (upperProf P a 1) B₂0 at hcr
      rw [hB20_fac, hA001_sp, ha0_fac, ha1_fac] at hcr
      simp only [map_add, map_mul, eval_X, hL0y3, hL1y3, hU0y3, hU1y3, hU0w12, hU1w12, hL1w12] at hcr
      have hfac : (a e04 * a e14 * lowerZ P id a 4 * eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01) *
          (eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 0) b01 * (eval (upperProf P a 1) a10 + lowerZ P id a 4 * eval (upperProf P a 1) a11) -
            eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a10 * eval (upperProf P a 1) b01 *
              (eval (upperProf P a 0) a10 + lowerZ P id a 4 * eval (upperProf P a 0) a11)) = 0 := by
        rw [hAL0_eq, hAL1_eq]
        linear_combination
          (a ∘ lowerInitSub 0) w12SubB * eval (a ∘ lowerInitSub 0) a10 * eval (a ∘ lowerInitSub 1) a10 * hcr -
          a e04 * a e14 * lowerZ P id a 4 * ((a ∘ lowerInitSub 0) w12SubB ^ 2) * (eval (a ∘ lowerInitSub 0) a10 + a e04 * eval (a ∘ lowerInitSub 0) a11) *
            eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * (eval (upperProf P a 1) a10 + lowerZ P id a 4 * eval (upperProf P a 1) a11) * hb0_fac +
          a e04 * a e14 * lowerZ P id a 4 * ((a ∘ lowerInitSub 0) w12SubB ^ 2) * (eval (a ∘ lowerInitSub 1) a10 + a e14 * eval (a ∘ lowerInitSub 1) a11) *
            eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a10 * (eval (upperProf P a 0) a10 + lowerZ P id a 4 * eval (upperProf P a 0) a11) * hb1_fac'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hae04 hae14) haZ4) haAL0) haAL1))
    -- Vary `s = e04` in `hE1_Z4` (`Z4 = -s*t*B2_4 / (t*A0p_4 + s*A1_4)`, while ALL other terms in `hE1_Z4` are indep of `e04`!)!
    -- Wait: `e04 = L₀.y₃` is NOT in `b1, a10, a11, b01`, `e04 = U₁.w12` is NOT in `b01, a10, a11`, `e04 ∉ L₁`, `e04 ∉ U₀` directly!
    -- So in `hE1_Z4`, ONLY `Z4` depends on `s = e04`, and `Z4` takes `0` at `s = 0` and nonzero at `s = a e04`!
    have hpoly_z0 :
        rename (lowerInitSub 1) b1 * rename (lowerInitSub 0) a10 * clearedUpperEval P 0 b01 * clearedUpperEval P 1 a10 -
          rename (lowerInitSub 0) b1 * rename (lowerInitSub 1) a10 * clearedUpperEval P 0 a10 * clearedUpperEval P 1 b01 = 0 := by
      let Gz : MvPolynomial (InitialVertex 4) K := X e04 * X e14 * X (lowerInitSub 0 w12SubB) * rename (lowerInitSub 4) B₂ * rename (lowerInitSub 4) A₀' *
        rename (lowerInitSub 0) A₀01 * rename (lowerInitSub 1) A₀01 * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have hGz : Gz ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (MvPolynomial.X_ne_zero e04) (MvPolynomial.X_ne_zero e14)) (MvPolynomial.X_ne_zero (lowerInitSub 0 w12SubB)))
          (rename_lowerInitSub_ne_zero 4 hB₂_ne)) (rename_lowerInitSub_ne_zero 4 (fun h0 ↦ hA001_ne (by show evalZeroVar w23SubB A₀' = 0; rw [h0, map_zero]))))
          (rename_lowerInitSub_ne_zero 0 hA001_ne)) (rename_lowerInitSub_ne_zero 1 hA001_ne))
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Gz) hGz fun a ha ↦ ?_
      simp only [Gz, map_mul, map_prod, eval_X, eval_rename] at ha
      have hae04 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      have hae14 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      have haw12 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      have haB2_4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
      have haA0p4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have haAL0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have haAL1 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have hU0_e04_ind (Q : MvPolynomial NonTop4 K) (hQy3 : w3Sub 3 ∉ Q.vars) (s : K) :
          eval (upperProf P (update a e04 s) 0) Q = eval (upperProf P a 0) Q := by
        refine eval_upperProf_update_indep hMA 0 e04 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
        · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
          simp only [Fin.insertNth_apply_same] at h1
          exact Bool.noConfusion (h1.trans (by decide : e04.1 0 = false))
        · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hm rfl)
          · exact by decide
          · exact by decide
          · exact by decide
          · exact False.elim (hQy3 (by rwa [show upSlot 0 4 = w3Sub 3 by decide] at hmem))
      let Gbad : MvPolynomial (InitialVertex 4) K := X e04 * rename (lowerInitSub 0) A₀01 * ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e04 then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (s : K) : badP.eval s = eval (update a e04 s) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e04 <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e04)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; simp only [map_mul, map_prod, eval_X, eval_rename] at hev
        exact mul_ne_zero (mul_ne_zero hae04 haAL0) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
      let t0 := a e14
      let A0p4 := eval (a ∘ lowerInitSub 4) A₀'; let B2_4 := eval (a ∘ lowerInitSub 4) B₂
      let A10_4 := eval (a ∘ lowerInitSub 4) A₁_y10; let A11_4 := eval (a ∘ lowerInitSub 4) A₁_y11
      let c0 := eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 0) b01 * eval (upperProf P a 1) a10 -
        eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a10 * eval (upperProf P a 1) b01 * eval (upperProf P a 0) a10
      let c1 := eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 0) b01 * eval (upperProf P a 1) a11 -
        eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a10 * eval (upperProf P a 1) b01 * eval (upperProf P a 0) a11
      have hlin := lin_coeffs_eq_zero_outside
        (t0 * A0p4 * c0) ((A10_4 + t0 * A11_4) * c0 - t0 * B2_4 * c1) badP hbadP_ne fun s hs ↦ by
          rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; simp only [map_mul, map_prod, eval_X, eval_rename, update_self] at hs
          have hs0 := left_ne_zero_of_mul (left_ne_zero_of_mul hs)
          have hsAL0 := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
          have hsA : ∀ m : Fin 5, eval (update a e04 s) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)) m (Finset.mem_univ m)
          have hden_ne : t0 * A0p4 + (A10_4 + t0 * A11_4) * s ≠ 0 := by
            have hrA := hsA 4
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 4 e04 (w3Sub 0) he04_L4 a s, hA_eq, hA₀_eq, hA₁_y1_sp] at hrA
            simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
              eval_update_of_notMem hA₀'_y0, eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0] at hrA
            have h1 : (a ∘ lowerInitSub 4) (w3Sub 1) = t0 := by change a (lowerInitSub 4 (w3Sub 1)) = a e14; rw [← he14_L4]
            rw [h1] at hrA; intro h0_den; exact hrA (by dsimp only [A0p4, A10_4, A11_4] at h0_den; linear_combination h0_den)
          have hZ4s : lowerZ P id (update a e04 s) 4 = -(t0 * B2_4 * s) / (t0 * A0p4 + (A10_4 + t0 * A11_4) * s) := by
            rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 4 e04 (w3Sub 0) he04_L4 a s, hB_eq, hB1_eq, hA_eq, hA₀_eq, hA₁_y1_sp]
            simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), eval_update_of_notMem hB₂_y0, eval_update_of_notMem hA₀'_y0,
              eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0]
            have h1 : (a ∘ lowerInitSub 4) (w3Sub 1) = t0 := by change a (lowerInitSub 4 (w3Sub 1)) = a e14; rw [← he14_L4]
            rw [h1]; dsimp only [A0p4, B2_4, A10_4, A11_4]; ring
          have hZmul : (t0 * A0p4 + (A10_4 + t0 * A11_4) * s) * lowerZ P id (update a e04 s) 4 = -(t0 * B2_4 * s) := by
            rw [hZ4s]; exact mul_div_cancel₀ _ hden_ne
          have hZ4_ne : lowerZ P id (update a e04 s) 4 ≠ 0 := by
            rw [hZ4s]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hae14 haB2_4) hs0)) hden_ne
          have hcr := hE1_Z4 (update a e04 s) hsA (by rw [update_self]; exact hs0)
            (by rw [update_of_ne (by decide : e14 ≠ e04)]; exact hae14)
            (by change update a e04 s (lowerInitSub 0 w12SubB) ≠ 0; rw [update_of_ne (by decide)]; exact haw12)
            hZ4_ne hsAL0 (by rw [eval_update_rename_lower_indep 1 e04 he04_bit1 a s A₀01]; exact haAL1)
          rw [eval_update_rename_lower_indep 1 e04 he04_bit1 a s b1, eval_update_rename_lower_indep 1 e04 he04_bit1 a s a10,
            eval_update_lower_indep_of_notMem 0 e04 (w3Sub 3) he04_L0 a10 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01)) a s,
            eval_update_lower_indep_of_notMem 0 e04 (w3Sub 3) he04_L0 b1 (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))) a s,
            hU0_e04_ind b01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))) s,
            hU0_e04_ind a10 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01)) s,
            hU0_e04_ind a11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3)))) s,
            hU1_e04_ind b01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))) (notMem_vars_evalZeroVar w12SubB b1) a s,
            hU1_e04_ind a10 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01)) (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w12SubB)) a s,
            hU1_e04_ind a11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3)))) (notMem_vars_pderiv_of_degreeOf_le_one (ha1_deg w12SubB)) a s] at hcr
          dsimp only [c0, c1]
          linear_combination (t0 * A0p4 + (A10_4 + t0 * A11_4) * s) * hcr -
            (eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 0) b01 * eval (upperProf P a 1) a11 -
              eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a10 * eval (upperProf P a 1) b01 * eval (upperProf P a 0) a11) * hZmul
      have hc0 : c0 = 0 := (mul_eq_zero.mp hlin.1).resolve_left (mul_ne_zero hae14 haA0p4)
      simp only [map_sub, map_mul, eval_rename, eval_clearedUpperEval 0 hb01_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 1 ha10_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 0 ha10_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)]
      dsimp only [c0] at hc0
      linear_combination ((∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) * (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k))) * hc0
    have hz0 : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 0) b01 * eval (upperProf P a 1) a10 =
          eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a10 * eval (upperProf P a 0) a10 * eval (upperProf P a 1) b01 := by
      intro a haA
      have h1 := congrArg (MvPolynomial.eval a) hpoly_z0
      simp only [map_zero, map_sub, map_mul, eval_rename, eval_clearedUpperEval 0 hb01_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 1 ha10_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 0 ha10_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)] at h1
      have hfac : ((∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) * (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k))) *
          (eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 0) b01 * eval (upperProf P a 1) a10 -
            eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a10 * eval (upperProf P a 0) a10 * eval (upperProf P a 1) b01) = 0 := by
        linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)))
    have hpoly_z1 : clearedUpperEval P 1 a11 * clearedUpperEval P 0 a10 -
        clearedUpperEval P 0 a11 * clearedUpperEval P 1 a10 = 0 := by
      let Gz : MvPolynomial (InitialVertex 4) K := X e04 * X e14 * X (lowerInitSub 0 w12SubB) * rename (lowerInitSub 4) B₂ *
        rename (lowerInitSub 0) A₀01 * rename (lowerInitSub 1) A₀01 * rename (lowerInitSub 1) b1 * rename (lowerInitSub 0) a10 * clearedUpperEval P 0 b01 *
        (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have hGz : Gz ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (MvPolynomial.X_ne_zero e04) (MvPolynomial.X_ne_zero e14)) (MvPolynomial.X_ne_zero (lowerInitSub 0 w12SubB)))
          (rename_lowerInitSub_ne_zero 4 hB₂_ne)) (rename_lowerInitSub_ne_zero 0 hA001_ne))
          (rename_lowerInitSub_ne_zero 1 hA001_ne)) (rename_lowerInitSub_ne_zero 1 hb1_ne))
          (rename_lowerInitSub_ne_zero 0 ha10_ne)) (clearedUpperEval_ne_zero h 0 hb01_deg hb01_ne))
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Gz) hGz fun a ha ↦ ?_
      simp only [Gz, map_mul, map_prod, eval_X, eval_rename] at ha
      have hae04 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))
      have hae14 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))
      have haw12 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))
      have haB2_4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      have haAL0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      have haAL1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
      have hab1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have haa10_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have hab01_0 : eval (upperProf P a 0) b01 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        rw [eval_clearedUpperEval 0 hb01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have haZ4 : lowerZ P id a 4 ≠ 0 := by
        rw [lowerZ_id_eq hMA, hB_eq, hB1_eq, map_mul, map_mul, eval_X, eval_X,
          show (a ∘ lowerInitSub 4) (w3Sub 0) = a e04 by change a (lowerInitSub 4 (w3Sub 0)) = a e04; rw [← he04_L4],
          show (a ∘ lowerInitSub 4) (w3Sub 1) = a e14 by change a (lowerInitSub 4 (w3Sub 1)) = a e14; rw [← he14_L4]]
        refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hae04 (mul_ne_zero hae14 haB2_4))) ?_
        have h4 := haA 4; rw [lowerA4_eq_rename_topASub hMA, eval_rename] at h4; exact h4
      have h1 := hE1_Z4 a haA hae04 hae14 haw12 haZ4 haAL0 haAL1
      have h0 := hz0 a haA
      have hsub : lowerZ P id a 4 * (eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 0) b01 * eval (upperProf P a 1) a11 -
          eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a10 * eval (upperProf P a 1) b01 * eval (upperProf P a 0) a11) = 0 := by
        linear_combination h1 - h0
      have h2 := (mul_eq_zero.mp hsub).resolve_left haZ4
      have hfac : (eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 0) b01) * (eval (upperProf P a 1) a11 * eval (upperProf P a 0) a10 -
            eval (upperProf P a 0) a11 * eval (upperProf P a 1) a10) = 0 := by
        linear_combination eval (upperProf P a 0) a10 * h2 - eval (upperProf P a 0) a11 * h0
      have hinner := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hab1_1 haa10_0) hab01_0)
      simp only [map_sub, map_mul, eval_clearedUpperEval 1 ha11_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 0 ha10_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 0 ha11_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 1 ha10_deg a (fun k _ ↦ haA k)]
      linear_combination ((∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) * (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k))) * hinner
    refine ⟨hz0, fun a haA ↦ ?_⟩
    have h1 := congrArg (MvPolynomial.eval a) hpoly_z1
    simp only [map_zero, map_sub, map_mul, eval_clearedUpperEval 1 ha11_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 0 ha10_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 0 ha11_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 1 ha10_deg a (fun k _ ↦ haA k)] at h1
    have hfac : ((∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) * (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k))) *
        (eval (upperProf P a 1) a11 * eval (upperProf P a 0) a10 -
          eval (upperProf P a 0) a11 * eval (upperProf P a 1) a10) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)))
  obtain ⟨hE1_z0, hE1_z1⟩ := hE1_z0_z1
  have hFu_not_y : ∀ j : Fin 4, w3Sub j ∉ Fu.vars ∧ w3Sub j ∉ Gu.vars := fun j ↦
    ⟨fun hm ↦ (hFu0_not_y j).1 (hFu_sub hm), fun hm ↦ (hFu0_not_y j).2 (hGu_sub hm)⟩
  -- 3) Set `U₀.w02 = U₁.w02 = (1,1,0,1,0) → 0` in `hE1_z1` ⇒ `a11_0(U₁) * a10p(U₀) = a11_0(U₀) * a10p(U₁)`
  -- ⇒ kills `u1, u2, b` in `Fu/Gu` (`a10p/a11_0`) and `w13, w23, u3` in `Fl/Gl` (`B₂/A₁_y10`)!
  have hU01_Fu_Gu : rename (upperInitSub 1) Gu * rename (upperInitSub 0) Fu = rename (upperInitSub 0) Gu * rename (upperInitSub 1) Fu := by
    let e24 : InitialVertex 4 := edgeY5 2 4 (by decide)
    have hU01_a11_0 : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → eval (upperProf P a 1) a11_0 * eval (upperProf P a 0) a10p =
          eval (upperProf P a 0) a11_0 * eval (upperProf P a 1) a10p := by
      have hw02_U0 : Cube.weight (Fin.insertNth 0 true w02SubB.1) < 4 ∧ upperInitSub 0 w02SubB = e24 := by decide
      have hw02_U1 : Cube.weight (Fin.insertNth 1 true w02SubB.1) < 4 ∧ upperInitSub 1 w02SubB = e24 := by decide
      have hU0_e24_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (hQy3 : w3Sub 3 ∉ Q.vars)
          (hQw : w02SubB ∉ Q.vars) (a : InitialData 4 K) (s : K) :
          eval (upperProf P (update a e24 s) 0) Q = eval (upperProf P a 0) Q := by
        refine eval_upperProf_update_indep hMA 0 e24 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
        · exact hQw (by
            have h2 : u = w02SubB := eq_of_insertNth_eq_upperInitSub 0 u w02SubB _ hw02_U0.1 heq hw02_U0.2
            rwa [← h2])
        · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hm rfl)
          · exact by decide
          · exact False.elim (hQy1 (by rwa [show upSlot 0 2 = w3Sub 1 by decide] at hmem))
          · exact by decide
          · exact False.elim (hQy3 (by rwa [show upSlot 0 4 = w3Sub 3 by decide] at hmem))
      have hU1_e24_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (hQy3 : w3Sub 3 ∉ Q.vars)
          (hQw : w02SubB ∉ Q.vars) (a : InitialData 4 K) (s : K) :
          eval (upperProf P (update a e24 s) 1) Q = eval (upperProf P a 1) Q := by
        refine eval_upperProf_update_indep hMA 1 e24 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
        · exact hQw (by
            have h2 : u = w02SubB := eq_of_insertNth_eq_upperInitSub 1 u w02SubB _ hw02_U1.1 heq hw02_U1.2
            rwa [← h2])
        · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
          · exact by decide
          · exact False.elim (hm rfl)
          · exact False.elim (hQy1 (by rwa [show upSlot 1 2 = w3Sub 1 by decide] at hmem))
          · exact by decide
          · exact False.elim (hQy3 (by rwa [show upSlot 1 4 = w3Sub 3 by decide] at hmem))
      intro a haA
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP0 : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e24 then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP0_ev (s : K) : badP0.eval s = eval (update a e24 s) Gbad := by
        dsimp only [badP0]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e24 <;> simp [hx]
      have hbadP0_ne : badP0 ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e24)) h0
        rw [hbadP0_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
      let badP : Polynomial K := Polynomial.X * badP0
      have hlin := lin_coeffs_eq_zero_outside
        (eval (upperProf P a 1) a11_0 * eval (upperProf P a 0) a10p -
          eval (upperProf P a 0) a11_0 * eval (upperProf P a 1) a10p)
        (eval (upperProf P a 1) (pderiv w02SubB a11) * eval (upperProf P a 0) a10p -
          eval (upperProf P a 0) (pderiv w02SubB a11) * eval (upperProf P a 1) a10p)
        badP (mul_ne_zero Polynomial.X_ne_zero hbadP0_ne) fun s hs ↦ by
          dsimp only [badP] at hs; rw [Polynomial.eval_mul, Polynomial.eval_X, hbadP0_ev] at hs
          have hs0 := left_ne_zero_of_mul hs
          have hsA : ∀ m : Fin 5, eval (update a e24 s) (lowerA4 (polyFn P) m) ≠ 0 := by
            have h1 := right_ne_zero_of_mul hs; dsimp only [Gbad] at h1; rw [map_prod] at h1
            exact fun m ↦ (Finset.prod_ne_zero_iff.mp h1) m (Finset.mem_univ m)
          have hcr := hE1_z1 (update a e24 s) hsA
          rw [ha10_fac, eq_X_mul_pderiv_add_evalZeroVar (ha11_deg w02SubB)] at hcr
          simp only [map_add, map_mul, eval_X, upperProf_eq_of_upperInitSub _ 0 w02SubB hw02_U0.1 hw02_U0.2,
            upperProf_eq_of_upperInitSub _ 1 w02SubB hw02_U1.1 hw02_U1.2, update_self, hU0_e24_ind a10p ha10p_not_y1 ha10p_not_y3 ha10p_not_w02 a s,
            hU1_e24_ind a10p ha10p_not_y1 ha10p_not_y3 ha10p_not_w02 a s, show eval (upperProf P (update a e24 s) 0) (evalZeroVar w02SubB a11) = eval (upperProf P a 0) a11_0 from
              hU0_e24_ind a11_0 ha11_0_not_y1 ha11_0_not_y3 ha11_0_not_w02 a s,
            show eval (upperProf P (update a e24 s) 1) (evalZeroVar w02SubB a11) = eval (upperProf P a 1) a11_0 from
              hU1_e24_ind a11_0 ha11_0_not_y1 ha11_0_not_y3 ha11_0_not_w02 a s,
            hU0_e24_ind (pderiv w02SubB a11) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1)))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3)))))
              (notMem_vars_pderiv_of_degreeOf_le_one (ha11_deg w02SubB)) a s,
            hU1_e24_ind (pderiv w02SubB a11) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1)))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3)))))
              (notMem_vars_pderiv_of_degreeOf_le_one (ha11_deg w02SubB)) a s] at hcr
          exact (mul_eq_zero.mp (show s * _ = 0 by linear_combination hcr)).resolve_left hs0
      exact sub_eq_zero.mp hlin.1
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := clearedUpperEval P 0 a11_0 * clearedUpperEval P 1 a11_0 * clearedUpperEval P 0 Gu0 * clearedUpperEval P 1 Gu0 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (clearedUpperEval_ne_zero h 0 ha11_0_deg ha11_w02_ne) (clearedUpperEval_ne_zero h 1 ha11_0_deg ha11_w02_ne))
        (clearedUpperEval_ne_zero h 0 hGu0d hGu0_ne)) (clearedUpperEval_ne_zero h 1 hGu0d hGu0_ne))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_)
    simp only [map_mul, map_prod] at ha
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have ha11_0_0 : eval (upperProf P a 0) a11_0 ≠ 0 := by
      have hcl := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      rw [eval_clearedUpperEval 0 ha11_0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have ha11_0_1 : eval (upperProf P a 1) a11_0 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      rw [eval_clearedUpperEval 1 ha11_0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haGu0_0 : eval (upperProf P a 0) Gu0 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      rw [eval_clearedUpperEval 0 hGu0d a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haGu0_1 : eval (upperProf P a 1) Gu0 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 1 hGu0d a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have h1 := hU01_a11_0 a haA
    have hu0_0 := congrArg (MvPolynomial.eval (upperProf P a 0)) hrel_u0
    have hu0_1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hrel_u0
    have hu_0 := congrArg (MvPolynomial.eval (upperProf P a 0)) hrel_u
    have hu_1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hrel_u
    simp only [map_mul] at hu0_0 hu0_1 hu_0 hu_1
    have hfac : (eval (upperProf P a 0) a11_0 * eval (upperProf P a 1) a11_0 * eval (upperProf P a 0) Gu0 * eval (upperProf P a 1) Gu0) *
        (eval (upperProf P a 1) Gu * eval (upperProf P a 0) Fu -
          eval (upperProf P a 0) Gu * eval (upperProf P a 1) Fu) = 0 := by
      linear_combination
        eval (upperProf P a 0) Gu0 * eval (upperProf P a 1) Gu0 * eval (upperProf P a 0) Gu * eval (upperProf P a 1) Gu * h1 -
        eval (upperProf P a 0) a11_0 * eval (upperProf P a 1) a11_0 * eval (upperProf P a 1) Gu0 * eval (upperProf P a 1) Gu * hu_0 +
        eval (upperProf P a 0) a11_0 * eval (upperProf P a 1) a11_0 * eval (upperProf P a 0) Gu0 * eval (upperProf P a 0) Gu * hu_1 -
        eval (upperProf P a 1) a11_0 * eval (upperProf P a 1) Gu0 * eval (upperProf P a 0) Gu * eval (upperProf P a 1) Gu * hu0_0 +
        eval (upperProf P a 0) a11_0 * eval (upperProf P a 0) Gu0 * eval (upperProf P a 0) Gu * eval (upperProf P a 1) Gu * hu0_1
    have hinner := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero ha11_0_0 ha11_0_1) haGu0_0) haGu0_1)
    simp only [map_sub, map_mul, eval_rename, ← hU_direct 0 Fu (fun j ↦ (hFu_not_y j).1), ← hU_direct 0 Gu (fun j ↦ (hFu_not_y j).2),
      ← hU_direct 1 Fu (fun j ↦ (hFu_not_y j).1), ← hU_direct 1 Gu (fun j ↦ (hFu_not_y j).2)]
    exact hinner
  -- Kill `u1, u2, b` in `(Fu, Gu)` via `U₀.{u1, u2, b}` (`bit 1 = 0 ⇒ ∉ U₁`)!
  have hkill_Fu_U0 (u : NonTop4) (hbit : (upperInitSub 0 u).1 1 = false) : pairWronskian Fu Gu u = 0 := by
    let e : InitialVertex 4 := upperInitSub 0 u
    have hnotU1 : e ∉ (rename (upperInitSub 1) Fu).vars ∧ e ∉ (rename (upperInitSub 1) Gu).vars :=
      ⟨notMem_vars_rename_upperInitSub_of_bit_false 1 e hbit (hFu_not_y 0).1 (hFu_not_y 1).1 (hFu_not_y 2).1 (hFu_not_y 3).1,
       notMem_vars_rename_upperInitSub_of_bit_false 1 e hbit (hFu_not_y 0).2 (hFu_not_y 1).2 (hFu_not_y 2).2 (hFu_not_y 3).2⟩
    by_cases hu_mem : u ∈ Fu.vars ∪ Gu.vars
    · have hu_lt : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by
        rcases hFu_live u hu_mem with rfl | rfl | rfl | rfl | rfl <;> decide
      have hpd := congrArg (pderiv e) hU01_Fu_Gu
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars hnotU1.1, pderiv_eq_zero_of_notMem_vars hnotU1.2, mul_zero, add_zero, zero_add] at hpd
      rw [pderiv_rename_upperInitSub 0 u hu_lt (hFu_not_y 0).1 (hFu_not_y 1).1 (hFu_not_y 2).1 (hFu_not_y 3).1,
        pderiv_rename_upperInitSub 0 u hu_lt (hFu_not_y 0).2 (hFu_not_y 1).2 (hFu_not_y 2).2 (hFu_not_y 3).2] at hpd
      have hfac : rename (upperInitSub 1) Gu * rename (upperInitSub 0) (pairWronskian Fu Gu u) = 0 := by
        rw [pairWronskian, map_sub, map_mul, map_mul]
        linear_combination rename (upperInitSub 0) Gu * hpd - rename (upperInitSub 0) (pderiv u Gu) * hU01_Fu_Gu
      have hren0 := (mul_eq_zero.mp hfac).resolve_left
        (rename_upperInitSub_ne_zero 1 (hFu_not_y 0).2 (hFu_not_y 1).2 (hFu_not_y 2).2 (hFu_not_y 3).2 hGu_ne)
      have hWnot (j : Fin 4) : w3Sub j ∉ (pairWronskian Fu Gu u).vars := by
        dsimp only [pairWronskian]
        exact notMem_vars_sub_of_notMem
          (notMem_vars_mul_of_notMem (notMem_vars_pd_of_notMem _ _ _ (hFu_not_y j).1) (hFu_not_y j).2)
          (notMem_vars_mul_of_notMem (hFu_not_y j).1 (notMem_vars_pd_of_notMem _ _ _ (hFu_not_y j).2))
      exact (rename_upperInitSub_eq_zero_iff 0 (hWnot 0) (hWnot 1) (hWnot 2) (hWnot 3)).mp hren0
    · rw [Finset.mem_union, not_or] at hu_mem
      simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hu_mem.1, pderiv_eq_zero_of_notMem_vars hu_mem.2]
  obtain ⟨Fu2, Gu2, hFu2d, hGu2d, hGu2_ne, hFu2_sub, hGu2_sub, hFu2_dead, hrel_u2⟩ :=
    exists_reduced_ratio_of_dead_vars hFud hGud hGu_ne [u1SubB, u2SubB, bSubB] (fun v hv ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact hkill_Fu_U0 u1SubB (by decide)
      · exact hkill_Fu_U0 u2SubB (by decide)
      · exact hkill_Fu_U0 bSubB (by decide))
  have hFu2_live : ∀ v ∈ Fu2.vars ∪ Gu2.vars, v = w01SubB ∨ v = u0SubB := by
    intro v hv
    have h1 := hFu_live v (by
      rcases Finset.mem_union.mp hv with hF | hG
      · exact Finset.mem_union_left _ (hFu2_sub hF)
      · exact Finset.mem_union_right _ (hGu2_sub hG))
    rcases h1 with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; rcases Finset.mem_union.mp hv with hF | hG
      · exact (hFu2_dead u1SubB (by simp)).1 hF
      · exact (hFu2_dead u1SubB (by simp)).2 hG
    · exfalso; rcases Finset.mem_union.mp hv with hF | hG
      · exact (hFu2_dead u2SubB (by simp)).1 hF
      · exact (hFu2_dead u2SubB (by simp)).2 hG
    · exfalso; rcases Finset.mem_union.mp hv with hF | hG
      · exact (hFu2_dead bSubB (by simp)).1 hF
      · exact (hFu2_dead bSubB (by simp)).2 hG
  -- 4) From `r = 2` (`ht3_E2 2`) using `ha0_b11_L0_U1` and `hW_b1p_c1p_w12`, deduce
  --    `(b01'(U₁) * b11'(U₂) = b11'(U₁) * b01'(U₂)) ∨ (A₁_y10(L₄) * a10p(U₂) = B₂(L₄) * a11_0(U₂))`!
  have hr2_disj :
      (∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → eval (upperProf P a 1) b01' * eval (upperProf P a 2) b11' =
          eval (upperProf P a 1) b11' * eval (upperProf P a 2) b01') ∨ (∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (a ∘ lowerInitSub 4) A₁_y10 * eval (upperProf P a 2) a10p = eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 2) a11_0) := by
    have hprod_poly :
        (clearedUpperEval P 1 b01' * clearedUpperEval P 2 b11' -
          clearedUpperEval P 1 b11' * clearedUpperEval P 2 b01') * (rename (lowerInitSub 4) A₁_y10 * clearedUpperEval P 2 a10p -
          rename (lowerInitSub 4) B₂ * clearedUpperEval P 2 a11_0) = 0 := by
      let Gr2 : MvPolynomial (InitialVertex 4) K := X (upperInitSub 1 w02SubB) * rename (lowerInitSub 4) B₂ * rename (lowerInitSub 4) A₁_y10 *
        rename (lowerInitSub 1) b1 * rename (lowerInitSub 0) a0 * clearedUpperEval P 1 b01 * clearedUpperEval P 2 b01' * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have hGr2 : Gr2 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (MvPolynomial.X_ne_zero (upperInitSub 1 w02SubB)) (rename_lowerInitSub_ne_zero 4 hB₂_ne))
          (rename_lowerInitSub_ne_zero 4 hA₁_y10_ne)) (rename_lowerInitSub_ne_zero 1 hb1_ne))
          (rename_lowerInitSub_ne_zero 0 hA001_y3_ne)) (clearedUpperEval_ne_zero h 1 hb01_deg hb01_ne))
          (clearedUpperEval_ne_zero h 2 hb01'_deg hb01'_ne)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Gr2) hGr2 fun a ha ↦ ?_
      simp only [Gr2, map_mul, map_prod, eval_X, eval_rename] at ha
      have haw02_1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      have haB2_4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      have haA10_4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      have hab1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
      have haa0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have hab01_1 : eval (upperProf P a 1) b01 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        rw [eval_clearedUpperEval 1 hb01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hab01'_2 : eval (upperProf P a 2) b01' ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        rw [eval_clearedUpperEval 2 hb01'_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      -- Vary `s = e04` in `ht3_E2 2`: cancel `b1(U₁)` using `ha0_b11_L0_U1` and `b0_2 * c1p(U₂) = b1'(U₂) * c0_2`!
      let R4 := eval (a ∘ lowerInitSub 4) B₂ / eval (a ∘ lowerInitSub 4) A₁_y10
      let c0_2 := eval (upperProf P a 2) (evalZeroVar w12SubB c1p)
      let b0_2 := eval (upperProf P a 2) b01'
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP0 : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e04 then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP0_ev (s : K) : badP0.eval s = eval (update a e04 s) Gbad := by
        dsimp only [badP0]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e04 <;> simp [hx]
      have hbadP0_ne : badP0 ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e04)) h0
        rw [hbadP0_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
      let linB1 : Polynomial K := Polynomial.C (eval (upperProf P a 1) b01) + Polynomial.X * Polynomial.C (eval (upperProf P a 1) b11)
      have hlinB1_ne : linB1 ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) h0
        simp [linB1] at h1; exact hab01_1 h1
      let badP : Polynomial K := Polynomial.X * linB1 * badP0
      have hlin := lin_coeffs_eq_zero_outside
        (R4 * eval (a ∘ lowerInitSub 1) a0 * eval (a ∘ lowerInitSub 0) b1 * eval (upperProf P a 1) b01 * c0_2 * b0_2 +
          eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 * b0_2 *
            (eval (upperProf P a 1) a10 * b0_2 - eval (upperProf P a 1) b01 * (eval (upperProf P a 2) a10p - R4 * eval (upperProf P a 2) a11_0)))
        (R4 * eval (a ∘ lowerInitSub 1) a0 * eval (a ∘ lowerInitSub 0) b1 * eval (upperProf P a 1) b01 * c0_2 * eval (upperProf P a 2) b11' +
          eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 * b0_2 * (eval (upperProf P a 1) a10 * eval (upperProf P a 2) b11' -
              eval (upperProf P a 1) b11 * (eval (upperProf P a 2) a10p - R4 * eval (upperProf P a 2) a11_0)))
        badP (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hlinB1_ne) hbadP0_ne) fun s hs ↦ by
          dsimp only [badP] at hs; simp only [Polynomial.eval_mul, Polynomial.eval_X, hbadP0_ev] at hs
          have hs0 := left_ne_zero_of_mul (left_ne_zero_of_mul hs)
          have hlinB1_s : eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11 ≠ 0 := by
            have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
            simp only [linB1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h1; exact h1
          have hsA : ∀ m : Fin 5, eval (update a e04 s) (lowerA4 (polyFn P) m) ≠ 0 := by
            have h1 := right_ne_zero_of_mul hs; dsimp only [Gbad] at h1; rw [map_prod] at h1
            exact fun m ↦ (Finset.prod_ne_zero_iff.mp h1) m (Finset.mem_univ m)
          have hB2_s : eval (update a e04 s ∘ lowerInitSub 4) B₂ ≠ 0 := by
            rw [eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 B₂ hB₂_y0 a s]; exact haB2_4
          have hA10_s : eval (update a e04 s ∘ lowerInitSub 4) A₁_y10 ≠ 0 := by
            rw [eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 A₁_y10 hA₁_y10_y0 a s]; exact haA10_4
          have ht3 := ht3_E2 2 (Or.inl rfl) (update a e04 s) hsA (by rw [update_self]; exact hs0) hB2_s hA10_s
          dsimp only at ht3
          rw [update_self, eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 B₂ hB₂_y0 a s, eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 A₁_y10 hA₁_y10_y0 a s,
            eval_update_rename_lower_indep 1 e04 he04_bit1 a s a0, eval_update_rename_lower_indep 1 e04 he04_bit1 a s b1,
            eval_update_lower_indep_of_notMem 0 e04 (w3Sub 3) he04_L0 b1 (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))) a s,
            eval_update_lower_indep_of_notMem 0 e04 (w3Sub 3) he04_L0 a0 (notMem_vars_evalZeroVar (w3Sub 3) A₀01) a s,
            eval_update_lower_indep_of_notMem 0 e04 (w3Sub 3) he04_L0 a1 (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3))) a s,
            hU1_e04_ind b01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))) (notMem_vars_evalZeroVar w12SubB b1) a s,
            hU1_e04_ind b11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))) (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w12SubB)) a s,
            hU1_e04_ind a10 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01)) (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w12SubB)) a s,
            hUr_e04_ind 2 (Or.inl rfl) b01' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar w12SubB b1)) a s,
            hUr_e04_ind 2 (Or.inl rfl) b11' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w12SubB))) a s,
            hUr_e04_ind 2 (Or.inl rfl) a10p ha10p_not_y0 ha10p_not_y3 ha10p_not_w12 a s, hUr_e04_ind 2 (Or.inl rfl) a11_0 ha11_0_not_y0 ha11_0_not_y3 ha11_0_not_w12 a s] at ht3
          have hW_ev : b0_2 * eval (upperProf P (update a e04 s) 2) c1p = (b0_2 + s * eval (upperProf P a 2) b11') * c0_2 := by
            have hc := cross_update_of_pairWronskian_zero (hb1'_deg w12SubB) (hc1p_deg w12SubB) hW_b1p_c1p_w12
              (upperProf P (update a e04 s) 2) 0
            rw [← eval_evalZeroVar, ← eval_evalZeroVar] at hc
            have hb1'_ev : eval (upperProf P (update a e04 s) 2) b1' = b0_2 + s * eval (upperProf P a 2) b11' := by
              rw [hb1'_sp, map_add, map_mul, eval_X, upperProf_eq_of_upperInitSub _ 2 w12SubB (by decide) (by decide : upperInitSub 2 w12SubB = e04), update_self,
                hUr_e04_ind 2 (Or.inl rfl) b01' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
                  (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))
                  (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar w12SubB b1)) a s,
                hUr_e04_ind 2 (Or.inl rfl) b11' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
                  (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))
                  (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w12SubB))) a s]
            have h0b : evalZeroVar w12SubB b1' = b01' := by
              show evalZeroVar w12SubB (pderiv w02SubB b1) = pderiv w02SubB (evalZeroVar w12SubB b1)
              rw [pderiv_evalZeroVar_of_ne (by decide : w02SubB ≠ w12SubB)]
            rw [hb1'_ev, h0b, hUr_e04_ind 2 (Or.inl rfl) b01' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar w12SubB b1)) a s, hUr_e04_ind 2 (Or.inl rfl) (evalZeroVar w12SubB c1p)
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₁00_y0)))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₁00_deg (w3Sub 3)))))
                (notMem_vars_evalZeroVar w12SubB c1p) a s] at hc
            linear_combination hc
          have hL0U1 := ha0_b11_L0_U1 a haA
          have hfac : (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) *
              ((R4 * eval (a ∘ lowerInitSub 1) a0 * eval (a ∘ lowerInitSub 0) b1 * eval (upperProf P a 1) b01 * c0_2 * b0_2 +
                  eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 * b0_2 *
                    (eval (upperProf P a 1) a10 * b0_2 - eval (upperProf P a 1) b01 * (eval (upperProf P a 2) a10p - R4 * eval (upperProf P a 2) a11_0))) +
                (R4 * eval (a ∘ lowerInitSub 1) a0 * eval (a ∘ lowerInitSub 0) b1 * eval (upperProf P a 1) b01 * c0_2 * eval (upperProf P a 2) b11' +
                  eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 * b0_2 * (eval (upperProf P a 1) a10 * eval (upperProf P a 2) b11' -
                      eval (upperProf P a 1) b11 * (eval (upperProf P a 2) a10p - R4 * eval (upperProf P a 2) a11_0))) * s) = 0 := by
            linear_combination eval (upperProf P a 1) b01 * b0_2 * ht3 -
              R4 * eval (a ∘ lowerInitSub 1) a0 * eval (a ∘ lowerInitSub 0) b1 * eval (upperProf P a 1) b01 *
                (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) * hW_ev + s * b0_2 * eval (a ∘ lowerInitSub 1) b1 *
                (eval (upperProf P a 1) a10 * (b0_2 + s * eval (upperProf P a 2) b11') -
                  (eval (upperProf P a 1) b01 + s * eval (upperProf P a 1) b11) * (eval (upperProf P a 2) a10p - R4 * eval (upperProf P a 2) a11_0)) * hL0U1
          exact (mul_eq_zero.mp hfac).resolve_left hlinB1_s
      have helim : eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a0 * b0_2 *
          ((eval (upperProf P a 1) b01 * eval (upperProf P a 2) b11' - eval (upperProf P a 1) b11 * b0_2) *
            (eval (upperProf P a 2) a10p - R4 * eval (upperProf P a 2) a11_0)) = 0 := by
        linear_combination b0_2 * hlin.2 - eval (upperProf P a 2) b11' * hlin.1
      have hinner := (mul_eq_zero.mp helim).resolve_left (mul_ne_zero (mul_ne_zero hab1_1 haa0_0) hab01'_2)
      have hb01_ev : eval (upperProf P a 1) b01 = a (upperInitSub 1 w02SubB) * eval (upperProf P a 1) b01' := by
        rw [hb01_fac, map_mul, eval_X, upperProf_eq_of_upperInitSub a 1 w02SubB (by decide) rfl]
      have hb11_ev : eval (upperProf P a 1) b11 = a (upperInitSub 1 w02SubB) * eval (upperProf P a 1) b11' := by
        rw [hb11_fac, map_mul, eval_X, upperProf_eq_of_upperInitSub a 1 w02SubB (by decide) rfl]
      have hinner2 : (eval (upperProf P a 1) b01' * eval (upperProf P a 2) b11' -
            eval (upperProf P a 1) b11' * eval (upperProf P a 2) b01') * (eval (a ∘ lowerInitSub 4) A₁_y10 * eval (upperProf P a 2) a10p -
            eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 2) a11_0) = 0 := by
        have h1 : (a (upperInitSub 1 w02SubB) / eval (a ∘ lowerInitSub 4) A₁_y10) * ((eval (upperProf P a 1) b01' * eval (upperProf P a 2) b11' -
                eval (upperProf P a 1) b11' * eval (upperProf P a 2) b01') * (eval (a ∘ lowerInitSub 4) A₁_y10 * eval (upperProf P a 2) a10p -
                eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 2) a11_0)) = 0 := by
          dsimp only [R4, b0_2] at hinner; rw [hb01_ev, hb11_ev] at hinner
          field_simp [haA10_4] at hinner ⊢; linear_combination hinner
        exact (mul_eq_zero.mp h1).resolve_left (div_ne_zero haw02_1 haA10_4)
      simp only [map_mul, map_sub, eval_rename, eval_clearedUpperEval 1 hb01'_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 2 hb11'_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 1 hb11'_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 2 hb01'_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 2 ha10p_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 2 ha11_0_deg a (fun k _ ↦ haA k)]
      linear_combination ((∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        ((∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) ^ 2)) * hinner2
    rcases mul_eq_zero.mp hprod_poly with h1 | h2
    · left; intro a haA
      have hev := congrArg (MvPolynomial.eval a) h1
      simp only [map_zero, map_sub, map_mul, eval_clearedUpperEval 1 hb01'_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 2 hb11'_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 1 hb11'_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 2 hb01'_deg a (fun k _ ↦ haA k)] at hev
      have hfac : ((∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) * (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k))) *
          (eval (upperProf P a 1) b01' * eval (upperProf P a 2) b11' -
            eval (upperProf P a 1) b11' * eval (upperProf P a 2) b01') = 0 := by linear_combination hev
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)))
    · right; intro a haA
      have hev := congrArg (MvPolynomial.eval a) h2
      simp only [map_zero, map_sub, map_mul, eval_rename, eval_clearedUpperEval 2 ha10p_deg a (fun k _ ↦ haA k), eval_clearedUpperEval 2 ha11_0_deg a (fun k _ ↦ haA k)] at hev
      have hfac : (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) * (eval (a ∘ lowerInitSub 4) A₁_y10 * eval (upperProf P a 2) a10p -
            eval (a ∘ lowerInitSub 4) B₂ * eval (upperProf P a 2) a11_0) = 0 := by linear_combination hev
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k))
  rcases hr2_disj with hb01_b11_U12 | hL4_U2
  · -- Kill `b01'(U₁) * b11'(U₂) = b11'(U₁) * b01'(U₂)` at `vu := upperInitSub 1 u2SubB = (0,1,0,1,0) → 0`!
    let vu : InitialVertex 4 := upperInitSub 1 u2SubB
    have hu2_U1 : Cube.weight (Fin.insertNth 1 true u2SubB.1) < 4 ∧ upperInitSub 1 u2SubB = vu := ⟨by decide, rfl⟩
    have hU1_vu_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
        (hQy3 : w3Sub 3 ∉ Q.vars) (hQu : u2SubB ∉ Q.vars) (a : InitialData 4 K) (s : K) :
        eval (upperProf P (update a vu s) 1) Q = eval (upperProf P a 1) Q := by
      refine eval_upperProf_update_indep hMA 1 vu Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
      · exact hQu (by
          have h2 : u = u2SubB := eq_of_insertNth_eq_upperInitSub 1 u u2SubB _ hu2_U1.1 heq hu2_U1.2
          rwa [← h2])
      · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hQy0 (by rwa [show upSlot 1 0 = w3Sub 0 by decide] at hmem))
        · exact False.elim (hm rfl)
        · exact False.elim (hQy1 (by rwa [show upSlot 1 2 = w3Sub 1 by decide] at hmem))
        · exact by decide
        · exact False.elim (hQy3 (by rwa [show upSlot 1 4 = w3Sub 3 by decide] at hmem))
    have hU2_vu_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy3 : w3Sub 3 ∉ Q.vars)
        (a : InitialData 4 K) (s : K) :
        eval (upperProf P (update a vu s) 2) Q = eval (upperProf P a 2) Q := by
      refine eval_upperProf_update_indep hMA 2 vu Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
      · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
        simp only [Fin.insertNth_apply_same] at h1
        exact Bool.noConfusion (h1.trans (by decide : vu.1 2 = false))
      · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hQy0 (by rwa [show upSlot 2 0 = w3Sub 0 by decide] at hmem))
        · exact by decide
        · exact False.elim (hm rfl)
        · exact by decide
        · exact False.elim (hQy3 (by rwa [show upSlot 2 4 = w3Sub 3 by decide] at hmem))
    let G10 : MvPolynomial (InitialVertex 4) K := clearedUpperEval P 1 (evalZeroVar u2SubB b11') * clearedUpperEval P 2 b01' * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG10 : G10 ≠ 0 := mul_ne_zero (mul_ne_zero (clearedUpperEval_ne_zero h 1 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb11'_deg v)) hb11'_u2_ne)
        (clearedUpperEval_ne_zero h 2 hb01'_deg hb01'_ne)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG10
    simp only [G10, map_mul, map_prod] at ha
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have hab11_1 : eval (upperProf P a 1) (evalZeroVar u2SubB b11') ≠ 0 := by
      have hcl := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 1 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb11'_deg v)) a (fun k _ ↦ haA k)] at hcl
      exact right_ne_zero_of_mul hcl
    have hab01_2 : eval (upperProf P a 2) b01' ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 2 hb01'_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = vu then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a vu s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = vu <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a vu)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    have hlin := lin_coeffs_eq_zero_outside
      (-eval (upperProf P a 1) (evalZeroVar u2SubB b11') * eval (upperProf P a 2) b01')
      (eval (upperProf P a 1) (pderiv u2SubB b01') * eval (upperProf P a 2) b11' -
        eval (upperProf P a 1) (pderiv u2SubB b11') * eval (upperProf P a 2) b01')
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ m : Fin 5, eval (update a vu s) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
        have hcr := hb01_b11_U12 (update a vu s) hsA
        have hU1u : upperProf P (update a vu s) 1 u2SubB = s := by
          rw [upperProf_eq_of_upperInitSub _ 1 u2SubB hu2_U1.1 hu2_U1.2, update_self]
        have hU1_b01' : eval (upperProf P (update a vu s) 1) b01' = s * eval (upperProf P a 1) (pderiv u2SubB b01') := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hb01'_deg u2SubB)]
          rw [hb01'_u2, add_zero, map_mul, eval_X, hU1u, hU1_vu_ind (pderiv u2SubB b01')
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))))
              (notMem_vars_pderiv_of_degreeOf_le_one (hb01'_deg u2SubB)) a s]
        have hU1_b11' : eval (upperProf P (update a vu s) 1) b11' = eval (upperProf P a 1) (evalZeroVar u2SubB b11') + s * eval (upperProf P a 1) (pderiv u2SubB b11') := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hb11'_deg u2SubB)]
          rw [map_add, map_mul, eval_X, hU1u, hU1_vu_ind (pderiv u2SubB b11')
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))))
              (notMem_vars_pderiv_of_degreeOf_le_one (hb11'_deg u2SubB)) a s, hU1_vu_ind (evalZeroVar u2SubB b11')
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))))
              (notMem_vars_evalZeroVar u2SubB b11') a s]; ring
        rw [hU1_b01', hU1_b11', hU2_vu_ind b11' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))) a s,
          hU2_vu_ind b01' (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0)))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))) a s] at hcr
        linear_combination hcr
    exact mul_ne_zero (neg_ne_zero.mpr hab11_1) hab01_2 hlin.1
  · -- Kill `A₁_y10(L₄) * a10p(U₂) = B₂(L₄) * a11_0(U₂)`: `Fu2/Gu2` lives ONLY on `{w01, u0}`,
    -- whose `U₂` images `(1,1,1,0,0), (1,0,1,0,0)` have `bit 4 = 0` (`L₄.y₃, L₄.w02` — ALREADY DEAD in `Fl/Gl`!)!
    have hL4_U2_red : rename (lowerInitSub 4) Gl * rename (upperInitSub 2) Fu2 = rename (lowerInitSub 4) Fl * rename (upperInitSub 2) Gu2 := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := rename (lowerInitSub 4) A₁_y10 * clearedUpperEval P 2 a11_0 * clearedUpperEval P 2 Gu0 * clearedUpperEval P 2 Gu * ∏ m : Fin 5, lowerA4 (polyFn P) m)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (rename_lowerInitSub_ne_zero 4 hA₁_y10_ne) (clearedUpperEval_ne_zero h 2 ha11_0_deg ha11_w02_ne))
          (clearedUpperEval_ne_zero h 2 hGu0d hGu0_ne)) (clearedUpperEval_ne_zero h 2 hGud hGu_ne))
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_)
      simp only [map_mul, map_prod, eval_rename] at ha
      have haA10 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have ha11_2 : eval (upperProf P a 2) a11_0 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
        rw [eval_clearedUpperEval 2 ha11_0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have haGu0_2 : eval (upperProf P a 2) Gu0 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        rw [eval_clearedUpperEval 2 hGu0d a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have haGu_2 : eval (upperProf P a 2) Gu ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        rw [eval_clearedUpperEval 2 hGud a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have h1 := hL4_U2 a haA
      have hl := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 4)) hrel_l
      have hu0 := congrArg (MvPolynomial.eval (upperProf P a 2)) hrel_u0
      have hu := congrArg (MvPolynomial.eval (upperProf P a 2)) hrel_u
      have hu2 := congrArg (MvPolynomial.eval (upperProf P a 2)) hrel_u2
      simp only [map_mul] at hl hu0 hu hu2
      have hfac : (eval (a ∘ lowerInitSub 4) A₁_y10 * eval (upperProf P a 2) a11_0 * eval (upperProf P a 2) Gu0 * eval (upperProf P a 2) Gu) *
          (eval (a ∘ lowerInitSub 4) Gl * eval (upperProf P a 2) Fu2 -
            eval (a ∘ lowerInitSub 4) Fl * eval (upperProf P a 2) Gu2) = 0 := by
        linear_combination
          eval (a ∘ lowerInitSub 4) Gl * eval (upperProf P a 2) Gu0 * eval (upperProf P a 2) Gu * eval (upperProf P a 2) Gu2 * h1 +
          eval (upperProf P a 2) a11_0 * eval (upperProf P a 2) Gu0 * eval (upperProf P a 2) Gu * eval (upperProf P a 2) Gu2 * hl -
          eval (a ∘ lowerInitSub 4) A₁_y10 * eval (a ∘ lowerInitSub 4) Gl * eval (upperProf P a 2) Gu * eval (upperProf P a 2) Gu2 * hu0 -
          eval (a ∘ lowerInitSub 4) A₁_y10 * eval (a ∘ lowerInitSub 4) Gl * eval (upperProf P a 2) a11_0 * eval (upperProf P a 2) Gu2 * hu -
          eval (a ∘ lowerInitSub 4) A₁_y10 * eval (a ∘ lowerInitSub 4) Gl * eval (upperProf P a 2) a11_0 * eval (upperProf P a 2) Gu0 * hu2
      have hinner := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero haA10 ha11_2) haGu0_2) haGu_2)
      have hFu2_not_y : ∀ j : Fin 4, w3Sub j ∉ Fu2.vars ∧ w3Sub j ∉ Gu2.vars := fun j ↦
        ⟨fun hm ↦ (hFu0_not_y j).1 (hFu_sub (hFu2_sub hm)), fun hm ↦ (hFu0_not_y j).2 (hGu_sub (hGu2_sub hm))⟩
      simp only [map_sub, map_mul, eval_rename, ← hU_direct 2 Fu2 (fun j ↦ (hFu2_not_y j).1), ← hU_direct 2 Gu2 (fun j ↦ (hFu2_not_y j).2)]
      exact hinner
    -- Since every var of `Fu2, Gu2` is `w01SubB` or `u0SubB`, whose `U₂` image does NOT occur in `rename (lowerInitSub 4) Fl` or `Gl`,
    -- `Fu2/Gu2` is constant (`∃ k, Fu2 = C k * Gu2`), hence `B₂ = C k * A₁_y10` (`k ≠ 0`)!
    have hkill_Fu2 (u : NonTop4) (hu : u = w01SubB ∨ u = u0SubB) : pairWronskian Fu2 Gu2 u = 0 := by
      let e : InitialVertex 4 := upperInitSub 2 u
      have hnotL4 : e ∉ (rename (lowerInitSub 4) Fl).vars ∧ e ∉ (rename (lowerInitSub 4) Gl).vars := by
        constructor <;> intro hm <;>
          · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
            have hw5 := hFl_live w (by first | exact Finset.mem_union_left _ hw | exact Finset.mem_union_right _ hw)
            rcases hu with rfl | rfl <;> rcases hw5 with rfl | rfl | rfl | rfl | rfl <;> exact absurd hwe (by decide)
      have hFu2_not_y : ∀ j : Fin 4, w3Sub j ∉ Fu2.vars ∧ w3Sub j ∉ Gu2.vars := fun j ↦
        ⟨fun hm ↦ (hFu0_not_y j).1 (hFu_sub (hFu2_sub hm)), fun hm ↦ (hFu0_not_y j).2 (hGu_sub (hGu2_sub hm))⟩
      have hu_lt : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4 := by rcases hu with rfl | rfl <;> decide
      have hpd := congrArg (pderiv e) hL4_U2_red
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars hnotL4.1, pderiv_eq_zero_of_notMem_vars hnotL4.2, mul_zero, add_zero] at hpd
      rw [pderiv_rename_upperInitSub 2 u hu_lt (hFu2_not_y 0).1 (hFu2_not_y 1).1 (hFu2_not_y 2).1 (hFu2_not_y 3).1,
        pderiv_rename_upperInitSub 2 u hu_lt (hFu2_not_y 0).2 (hFu2_not_y 1).2 (hFu2_not_y 2).2 (hFu2_not_y 3).2] at hpd
      have hfac : rename (lowerInitSub 4) Gl * rename (upperInitSub 2) (pairWronskian Fu2 Gu2 u) = 0 := by
        rw [pairWronskian, map_sub, map_mul, map_mul]
        linear_combination rename (upperInitSub 2) Gu2 * hpd - rename (upperInitSub 2) (pderiv u Gu2) * hL4_U2_red
      have hren0 := (mul_eq_zero.mp hfac).resolve_left (rename_lowerInitSub_ne_zero 4 hGl_ne)
      have hWnot (j : Fin 4) : w3Sub j ∉ (pairWronskian Fu2 Gu2 u).vars := by
        dsimp only [pairWronskian]
        exact notMem_vars_sub_of_notMem
          (notMem_vars_mul_of_notMem (notMem_vars_pd_of_notMem _ _ _ (hFu2_not_y j).1) (hFu2_not_y j).2)
          (notMem_vars_mul_of_notMem (hFu2_not_y j).1 (notMem_vars_pd_of_notMem _ _ _ (hFu2_not_y j).2))
      exact (rename_upperInitSub_eq_zero_iff 2 (hWnot 0) (hWnot 1) (hWnot 2) (hWnot 3)).mp hren0
    have hFu2_allW : ∀ v : NonTop4, pairWronskian Fu2 Gu2 v = 0 := fun v ↦ by
      by_cases hv : v ∈ Fu2.vars ∪ Gu2.vars
      · exact hkill_Fu2 v (hFu2_live v hv)
      · rw [Finset.mem_union, not_or] at hv
        simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hv.1, pderiv_eq_zero_of_notMem_vars hv.2]
    obtain ⟨k, hk_eq⟩ := ratio_const_of_all_pairWronskian_zero hFu2d hGu2d hGu2_ne hFu2_allW
    have hB2_eq_k : B₂ = C k * A₁_y10 := by
      have h1 : rename (lowerInitSub 4) (Fl - C k * Gl) * rename (upperInitSub 2) Gu2 = 0 := by
        rw [map_sub, map_mul, rename_C]; rw [hk_eq, map_mul, rename_C] at hL4_U2_red; linear_combination -hL4_U2_red
      have hGu2_not_y : ∀ j : Fin 4, w3Sub j ∉ Gu2.vars := fun j hm ↦ (hFu0_not_y j).2 (hGu_sub (hGu2_sub hm))
      have hFl_eq : Fl = C k * Gl := sub_eq_zero.mp (MvPolynomial.rename_injective _ (lowerInitSub_injective 4)
        (((mul_eq_zero.mp h1).resolve_right (rename_upperInitSub_ne_zero 2 (hGu2_not_y 0) (hGu2_not_y 1) (hGu2_not_y 2) (hGu2_not_y 3) hGu2_ne)).trans (map_zero _).symm))
      rw [hFl_eq] at hrel_l
      exact (mul_eq_zero.mp (show Gl * (B₂ - C k * A₁_y10) = 0 by linear_combination hrel_l)).resolve_left hGl_ne |> sub_eq_zero.mp
    have hk_ne : k ≠ 0 := fun h0 ↦ hB₂_ne (by rw [hB2_eq_k, h0, map_zero, zero_mul])
    have hb1'_eq_k : b1' = C k * c1p := by
      have h1 := congrArg (pderiv w02SubB ∘ pderiv (w3Sub 3) ∘ evalZeroVar w23SubB) hB2_eq_k
      simp only [Function.comp_apply, map_mul, evalZeroVar_C, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero] at h1
      exact h1
    -- Plug `B₂ = C k * A₁_y10` and `b1' = C k * c1p` into `ht3_E2 3` (where `a10p(U₃) - R4 * a11_0(U₃) = 0`)
    -- AND into `hE1_z0`: gives `b01 = -a10`, hence `u2 ∣ A₀01`, contradicting `(E2)` (`r = 2`) at `v = (0,0,1,1,0), e04 → 0`!
    have hB20_eq_k : B₂0 = C k * A₁00 := by
      have h1 := congrArg (evalZeroVar w23SubB) hB2_eq_k
      rw [map_mul, evalZeroVar_C] at h1; exact h1
    have ha10p_eq_k : a10p = C k * a11_0 := by
      have hcl : clearedUpperEval P 3 (a10p - C k * a11_0) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := rename (lowerInitSub 4) A₁_y10 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
          (mul_ne_zero (rename_lowerInitSub_ne_zero 4 hA₁_y10_ne) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
        rw [map_mul, eval_rename, map_prod] at ha
        have haA10_4 := left_ne_zero_of_mul ha
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have hsw := hcoeff1_swap a haA
        rw [hB2_eq_k, map_mul, eval_C] at hsw
        have h0 : eval (upperProf P a 3) (a10p - C k * a11_0) = 0 := by
          rw [map_sub, map_mul, eval_C]
          exact (mul_eq_zero.mp (show eval (a ∘ lowerInitSub 4) A₁_y10 *
            (eval (upperProf P a 3) a10p - k * eval (upperProf P a 3) a11_0) = 0 by linear_combination hsw)).resolve_left haA10_4
        rw [eval_clearedUpperEval 3 (fun v ↦ (degreeOf_sub_le v _ _).trans (max_le (ha10p_deg v)
          ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact ha11_0_deg v)))) a (fun j _ ↦ haA j), h0, mul_zero]
      by_contra hne
      exact clearedUpperEval_ne_zero h 3 (fun v ↦ (degreeOf_sub_le v _ _).trans (max_le (ha10p_deg v)
        ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact ha11_0_deg v)))) (sub_ne_zero.mpr hne) hcl
    have hsum_eq : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (a ∘ lowerInitSub 1) a10 * eval (a ∘ lowerInitSub 0) b1 * eval (upperProf P a 1) b01 +
          eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 1) a10 = 0 := by
      have hpoly : rename (lowerInitSub 1) a10 * rename (lowerInitSub 0) b1 * clearedUpperEval P 1 b01 +
          rename (lowerInitSub 1) b1 * rename (lowerInitSub 0) a10 * clearedUpperEval P 1 a10 = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := X e04 * X (lowerInitSub 0 w12SubB) * rename (lowerInitSub 4) A₁_y10 * clearedUpperEval P 3 b1' * clearedUpperEval P 1 b1 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (MvPolynomial.X_ne_zero e04) (MvPolynomial.X_ne_zero (lowerInitSub 0 w12SubB)))
            (rename_lowerInitSub_ne_zero 4 hA₁_y10_ne)) (clearedUpperEval_ne_zero h 3 hb1'_deg hb1'_ne))
            (clearedUpperEval_ne_zero h 1 hb1_deg hb1_ne)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
        simp only [map_mul, map_prod, eval_X, eval_rename] at ha
        have hae04 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
        have haw12 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
        have haA10_4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have hab1'_3 : eval (upperProf P a 3) b1' ≠ 0 := by
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
          rw [eval_clearedUpperEval 3 hb1'_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
        have hab1_1 : eval (upperProf P a 1) b1 ≠ 0 := by
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
          rw [eval_clearedUpperEval 1 hb1_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
        have haB2_4 : eval (a ∘ lowerInitSub 4) B₂ ≠ 0 := by rw [hB2_eq_k, map_mul, eval_C]; exact mul_ne_zero hk_ne haA10_4
        have ht3 := ht3_E2 3 (Or.inr rfl) a haA hae04 haB2_4 haA10_4
        have hR4 : eval (a ∘ lowerInitSub 4) B₂ / eval (a ∘ lowerInitSub 4) A₁_y10 = k := by
          rw [hB2_eq_k, map_mul, eval_C, mul_div_cancel_right₀ k haA10_4]
        dsimp only at ht3; rw [hR4] at ht3
        have hsw0 : eval (upperProf P a 3) a10p - k * eval (upperProf P a 3) a11_0 = 0 := by
          have h1 := congrArg (MvPolynomial.eval (upperProf P a 3)) ha10p_eq_k
          rw [map_mul, eval_C] at h1; exact sub_eq_zero.mpr h1
        rw [hsw0, mul_zero, sub_zero] at ht3
        have hb1'_3_eq : eval (upperProf P a 3) b01' + a e04 * eval (upperProf P a 3) b11' = k * eval (upperProf P a 3) c1p := by
          have h1 := congrArg (MvPolynomial.eval (upperProf P a 3)) hb1'_eq_k
          rw [hb1'_sp, map_add, map_mul, map_mul, eval_C, eval_X, upperProf_eq_of_upperInitSub a 3 w12SubB (by decide) (by decide : upperInitSub 3 w12SubB = e04)] at h1; exact h1
        rw [hb1'_3_eq] at ht3
        have hL0U1 := ha0_b11_L0_U1 a haA
        have hL1w12 : (a ∘ lowerInitSub 1) w12SubB = (a ∘ lowerInitSub 0) w12SubB := congrArg a (by decide)
        rw [ha0_fac, ha1_fac, map_mul, map_mul, eval_X] at hL0U1
        have hL0U1' : eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 1) b11 = eval (a ∘ lowerInitSub 0) a11 * eval (upperProf P a 1) b01 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (show (a ∘ lowerInitSub 0) w12SubB * (eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 1) b11 -
              eval (a ∘ lowerInitSub 0) a11 * eval (upperProf P a 1) b01) = 0 by linear_combination hL0U1)).resolve_left haw12)
        have hb1_1_eq : eval (upperProf P a 1) b01 + a e04 * eval (upperProf P a 1) b11 = eval (upperProf P a 1) b1 := by
          rw [hb1_sp, map_add, map_mul, eval_X, upperProf_eq_of_upperInitSub a 1 w12SubB hw12_U1.1 hw12_U1.2]
        have hfac : (k * eval (upperProf P a 3) c1p * (a ∘ lowerInitSub 0) w12SubB * eval (upperProf P a 1) b1) *
            (eval (a ∘ lowerInitSub 1) a10 * eval (a ∘ lowerInitSub 0) b1 * eval (upperProf P a 1) b01 +
              eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 1) a10) = 0 := by
          rw [← hb1_1_eq]; rw [ha0_fac, ha1_fac] at ht3; simp only [map_mul, eval_X, hL1w12] at ht3
          linear_combination eval (upperProf P a 1) b01 * ht3 + a e04 * k * eval (upperProf P a 3) c1p * (a ∘ lowerInitSub 0) w12SubB *
              eval (a ∘ lowerInitSub 1) b1 * eval (upperProf P a 1) a10 * hL0U1'
        have hc1p_3 : k * eval (upperProf P a 3) c1p ≠ 0 := by
          rw [← hb1'_3_eq, ← show eval (upperProf P a 3) b1' = eval (upperProf P a 3) b01' + a e04 * eval (upperProf P a 3) b11' by
            rw [hb1'_sp, map_add, map_mul, eval_X, upperProf_eq_of_upperInitSub a 3 w12SubB (by decide) (by decide : upperInitSub 3 w12SubB = e04)]]
          exact hab1'_3
        have hinner := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hc1p_3 haw12) hab1_1)
        simp only [map_add, map_mul, eval_rename, eval_clearedUpperEval 1 hb01_deg a (fun j _ ↦ haA j), eval_clearedUpperEval 1 ha10_deg a (fun j _ ↦ haA j)]
        linear_combination (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) j)) * hinner
      intro a haA
      have h1 := congrArg (MvPolynomial.eval a) hpoly
      simp only [map_zero, map_add, map_mul, eval_rename, eval_clearedUpperEval 1 hb01_deg a (fun j _ ↦ haA j), eval_clearedUpperEval 1 ha10_deg a (fun j _ ↦ haA j)] at h1
      have hfac : (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) j)) *
          (eval (a ∘ lowerInitSub 1) a10 * eval (a ∘ lowerInitSub 0) b1 * eval (upperProf P a 1) b01 +
            eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 0) a10 * eval (upperProf P a 1) a10) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ haA j)
    -- Plug `hsum_eq` into `hE1_z0_z1.1`: `b01 = -a10` (hence `b01' = -a10p`)!
    have hb01_eq_neg_a10 : b01 = -a10 := by
      have hcl : clearedUpperEval P 0 (b01 + a10) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := rename (lowerInitSub 1) a10 * rename (lowerInitSub 0) b1 * clearedUpperEval P 1 b01 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 1 ha10_ne)
            (rename_lowerInitSub_ne_zero 0 hb1_ne)) (clearedUpperEval_ne_zero h 1 hb01_deg hb01_ne))
            (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
        simp only [map_mul, map_prod, eval_rename] at ha
        have haa10_1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        have hab1_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have hab01_1 : eval (upperProf P a 1) b01 ≠ 0 := by
          have hcl1 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
          rw [eval_clearedUpperEval 1 hb01_deg a (fun j _ ↦ haA j)] at hcl1; exact right_ne_zero_of_mul hcl1
        have hz0 := hE1_z0 a haA
        have hs := hsum_eq a haA
        have hfac : (eval (a ∘ lowerInitSub 1) a10 * eval (a ∘ lowerInitSub 0) b1 * eval (upperProf P a 1) b01) *
            (eval (upperProf P a 0) b01 + eval (upperProf P a 0) a10) = 0 := by
          linear_combination eval (upperProf P a 0) b01 * hs - hz0
        have h0 : eval (upperProf P a 0) (b01 + a10) = 0 := by
          rw [map_add]; exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero haa10_1 hab1_0) hab01_1)
        rw [eval_clearedUpperEval 0 (fun v ↦ (degreeOf_add_le v _ _).trans (max_le (hb01_deg v) (ha10_deg v))) a (fun j _ ↦ haA j), h0, mul_zero]
      by_contra hne
      exact clearedUpperEval_ne_zero h 0 (fun v ↦ (degreeOf_add_le v _ _).trans (max_le (hb01_deg v) (ha10_deg v)))
        (fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)) hcl
    have hb01'_eq_neg_a10p : b01' = -a10p := by
      have h1 := congrArg (pderiv w02SubB) hb01_eq_neg_a10; rw [map_neg] at h1; exact h1
    have ha10p_u2 : evalZeroVar u2SubB a10p = 0 := by
      have h1 := hb01'_u2; rw [hb01'_eq_neg_a10p, map_neg, neg_eq_zero] at h1; exact h1
    have ha11_0_u2 : evalZeroVar u2SubB a11_0 = 0 := by
      have h1 := congrArg (evalZeroVar u2SubB) ha10p_eq_k
      rw [ha10p_u2, map_mul, evalZeroVar_C] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (by simp [hk_ne])
    -- From `ha0_b11_L0_U1` + `b01 = -a10`: deduce `u2 ∣ pderiv w02SubB a11`, hence `u2 ∣ A₀01`!
    set a10pp := pderiv u2SubB a10p
    have ha10pp_deg : ∀ v, a10pp.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha10p_deg v)
    have ha10p_u2_fac : a10p = X u2SubB * a10pp := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha10p_deg u2SubB); rwa [ha10p_u2, add_zero] at h1
    have ha10pp_ne : a10pp ≠ 0 := fun h0 ↦ ha10p_ne (by rw [ha10p_u2_fac, h0, mul_zero])
    let vu : InitialVertex 4 := lowerInitSub 0 w02SubB
    have hvu_U1 : Cube.weight (Fin.insertNth 1 true u2SubB.1) < 4 ∧ upperInitSub 1 u2SubB = vu := ⟨by decide, by decide⟩
    have ha10p_b11'_L0U1 : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → eval (a ∘ lowerInitSub 0) a10p * eval (upperProf P a 1) b11' +
          eval (a ∘ lowerInitSub 0) a11 * eval (upperProf P a 1) a10pp = 0 := by
      have hpoly : rename (lowerInitSub 0) a10p * clearedUpperEval P 1 b11' + rename (lowerInitSub 0) a11 * clearedUpperEval P 1 a10pp = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := X (lowerInitSub 0 w12SubB) * X (upperInitSub 1 w02SubB) * X vu * ∏ m : Fin 5, lowerA4 (polyFn P) m)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero (lowerInitSub 0 w12SubB))
            (MvPolynomial.X_ne_zero (upperInitSub 1 w02SubB))) (MvPolynomial.X_ne_zero vu))
            (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
        simp only [map_mul, map_prod, eval_X] at ha
        have haw12 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        have haw02_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        have havu := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have h1 := ha0_b11_L0_U1 a haA
        rw [ha0_fac, ha1_fac, ha10_fac, hb11_fac, hb01_eq_neg_a10, ha10_fac, ha10p_u2_fac] at h1
        simp only [map_mul, map_neg, eval_X, upperProf_eq_of_upperInitSub a 1 w02SubB (by decide) rfl, upperProf_eq_of_upperInitSub a 1 u2SubB hvu_U1.1 hvu_U1.2] at h1
        have hL0w02 : (a ∘ lowerInitSub 0) w02SubB = a vu := rfl
        rw [hL0w02] at h1
        have hfac : ((a ∘ lowerInitSub 0) w12SubB * a (upperInitSub 1 w02SubB) * a vu) * (eval (a ∘ lowerInitSub 0) a10p * eval (upperProf P a 1) b11' +
              eval (a ∘ lowerInitSub 0) a11 * eval (upperProf P a 1) a10pp) = 0 := by
          rw [ha10p_u2_fac, map_mul, eval_X]; linear_combination h1
        have hinner := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero haw12 haw02_1) havu)
        simp only [map_add, map_mul, eval_rename, eval_clearedUpperEval 1 hb11'_deg a (fun j _ ↦ haA j), eval_clearedUpperEval 1 ha10pp_deg a (fun j _ ↦ haA j)]
        linear_combination (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) j)) * hinner
      intro a haA
      have h1 := congrArg (MvPolynomial.eval a) hpoly
      simp only [map_zero, map_add, map_mul, eval_rename, eval_clearedUpperEval 1 hb11'_deg a (fun j _ ↦ haA j), eval_clearedUpperEval 1 ha10pp_deg a (fun j _ ↦ haA j)] at h1
      have hfac : (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) j)) * (eval (a ∘ lowerInitSub 0) a10p * eval (upperProf P a 1) b11' +
            eval (a ∘ lowerInitSub 0) a11 * eval (upperProf P a 1) a10pp) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ haA j)
    -- Extract `vu^1` coeff (`L₀.w02 = U₁.u2 = vu`): `a10p(L₀) * (pderiv u2 b11')(U₁) + (pderiv w02 a11)(L₀) * a10pp(U₁) = 0`,
    -- then set `L₀.u2 = (0,0,0,1,0) = 0` (`∉ U₁`, `∉ L₃`) ⇒ `u2 ∣ pderiv w02SubB a11`!
    set a11_1 := pderiv w02SubB a11
    have ha11_1_deg : ∀ v, a11_1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha11_deg v)
    have hvu_lin : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → eval (a ∘ lowerInitSub 0) a10p * eval (upperProf P a 1) (pderiv u2SubB b11') +
          eval (a ∘ lowerInitSub 0) a11_1 * eval (upperProf P a 1) a10pp = 0 := by
      intro a haA
      have hU1_vu_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
          (hQy3 : w3Sub 3 ∉ Q.vars) (hQu : u2SubB ∉ Q.vars) (s : K) :
          eval (upperProf P (update a vu s) 1) Q = eval (upperProf P a 1) Q := by
        refine eval_upperProf_update_indep hMA 1 vu Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
        · exact hQu (by
            have h2 : u = u2SubB := eq_of_insertNth_eq_upperInitSub 1 u u2SubB _ hvu_U1.1 heq hvu_U1.2
            rwa [← h2])
        · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hQy0 (by rwa [show upSlot 1 0 = w3Sub 0 by decide] at hmem))
          · exact False.elim (hm rfl)
          · exact False.elim (hQy1 (by rwa [show upSlot 1 2 = w3Sub 1 by decide] at hmem))
          · exact by decide
          · exact False.elim (hQy3 (by rwa [show upSlot 1 4 = w3Sub 3 by decide] at hmem))
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = vu then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (s : K) : badP.eval s = eval (update a vu s) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = vu <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a vu)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
      have hlin := lin_coeffs_eq_zero_outside
        (eval (a ∘ lowerInitSub 0) a10p * eval (upperProf P a 1) (evalZeroVar u2SubB b11') + eval (a ∘ lowerInitSub 0) a11_0 * eval (upperProf P a 1) a10pp)
        (eval (a ∘ lowerInitSub 0) a10p * eval (upperProf P a 1) (pderiv u2SubB b11') + eval (a ∘ lowerInitSub 0) a11_1 * eval (upperProf P a 1) a10pp)
        badP hbadP_ne fun s hs ↦ by
          rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
          have hsA : ∀ m : Fin 5, eval (update a vu s) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
          have h1 := ha10p_b11'_L0U1 (update a vu s) hsA
          have hU1u : upperProf P (update a vu s) 1 u2SubB = s := by
            rw [upperProf_eq_of_upperInitSub _ 1 u2SubB hvu_U1.1 hvu_U1.2, update_self]
          rw [eval_update_lower_indep_of_notMem 0 vu w02SubB rfl a10p ha10p_not_w02 a s, comp_update_lowerInitSub_eq 0 vu w02SubB rfl a s, eval_update_linear (ha11_deg w02SubB),
            eq_X_mul_pderiv_add_evalZeroVar (hb11'_deg u2SubB), map_add, map_mul, eval_X, hU1u, hU1_vu_ind (pderiv u2SubB b11')
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))))
              (notMem_vars_pderiv_of_degreeOf_le_one (hb11'_deg u2SubB)) s, hU1_vu_ind (evalZeroVar u2SubB b11')
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))))
              (notMem_vars_evalZeroVar u2SubB b11') s, hU1_vu_ind a10pp (notMem_vars_pd_of_notMem _ _ _ ha10p_not_y0) (notMem_vars_pd_of_notMem _ _ _ ha10p_not_y1)
              (notMem_vars_pd_of_notMem _ _ _ ha10p_not_y3) (notMem_vars_pderiv_of_degreeOf_le_one (ha10p_deg u2SubB)) s] at h1
          linear_combination h1
      exact hlin.2
    have ha11_1_u2 : evalZeroVar u2SubB a11_1 = 0 := by
      by_contra hne
      let vLu : InitialVertex 4 := lowerInitSub 0 u2SubB
      let Gu : MvPolynomial (InitialVertex 4) K := rename (lowerInitSub 0) (evalZeroVar u2SubB a11_1) * clearedUpperEval P 1 a10pp * ∏ m : Fin 5, lowerA4 (polyFn P) m
      have hGu : Gu ≠ 0 := mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hne)
        (clearedUpperEval_ne_zero h 1 ha10pp_deg ha10pp_ne)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
      obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hGu
      simp only [Gu, map_mul, map_prod, eval_rename] at ha
      have haa11_0 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have haa10pp_1 : eval (upperProf P a 1) a10pp ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        rw [eval_clearedUpperEval 1 ha10pp_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
      have hU1_vLu_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
          (hQy3 : w3Sub 3 ∉ Q.vars) (s : K) :
          eval (upperProf P (update a vLu s) 1) Q = eval (upperProf P a 1) Q := by
        refine eval_upperProf_update_indep hMA 1 vLu Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
        · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
          simp only [Fin.insertNth_apply_same] at h1
          exact Bool.noConfusion (h1.trans (by decide : vLu.1 1 = false))
        · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hQy0 (by rwa [show upSlot 1 0 = w3Sub 0 by decide] at hmem))
          · exact False.elim (hm rfl)
          · exact False.elim (hQy1 (by rwa [show upSlot 1 2 = w3Sub 1 by decide] at hmem))
          · exact by decide
          · exact False.elim (hQy3 (by rwa [show upSlot 1 4 = w3Sub 3 by decide] at hmem))
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = vLu then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (s : K) : badP.eval s = eval (update a vLu s) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = vLu <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a vLu)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
      have hlin := lin_coeffs_eq_zero_outside
        (eval (a ∘ lowerInitSub 0) (evalZeroVar u2SubB a11_1) * eval (upperProf P a 1) a10pp)
        (eval (a ∘ lowerInitSub 0) a10pp * eval (upperProf P a 1) (pderiv u2SubB b11') + eval (a ∘ lowerInitSub 0) (pderiv u2SubB a11_1) * eval (upperProf P a 1) a10pp)
        badP hbadP_ne fun s hs ↦ by
          rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
          have hsA : ∀ m : Fin 5, eval (update a vLu s) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
          have h1 := hvu_lin (update a vLu s) hsA
          rw [comp_update_lowerInitSub_eq 0 vLu u2SubB rfl a s, eval_update_linear (ha10p_deg u2SubB), ha10p_u2, map_zero, zero_add, eval_update_linear (ha11_1_deg u2SubB),
            hU1_vLu_ind (pderiv u2SubB b11')
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))))) s,
            hU1_vLu_ind a10pp (notMem_vars_pd_of_notMem _ _ _ ha10p_not_y0) (notMem_vars_pd_of_notMem _ _ _ ha10p_not_y1)
              (notMem_vars_pd_of_notMem _ _ _ ha10p_not_y3) s] at h1
          linear_combination h1
      exact mul_ne_zero haa11_0 haa10pp_1 hlin.1
    -- Hence `u2 ∣ a11`, `u2 ∣ a0`, `u2 ∣ a1`, and `u2 ∣ A₀01`, while `u2 ∤ b1`!
    have ha11_u2 : evalZeroVar u2SubB a11 = 0 := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha11_deg w02SubB)
      have h2 := congrArg (evalZeroVar u2SubB) h1
      rw [map_add, map_mul, evalZeroVar_X_of_ne (by decide : w02SubB ≠ u2SubB), ha11_1_u2, ha11_0_u2] at h2
      simpa using h2
    have ha0_u2 : evalZeroVar u2SubB a0 = 0 := by
      rw [ha0_fac, ha10_fac, map_mul, map_mul, ha10p_u2, mul_zero, mul_zero]
    have ha1_u2 : evalZeroVar u2SubB a1 = 0 := by
      rw [ha1_fac, map_mul, ha11_u2, mul_zero]
    have hb1_u2_ne : evalZeroVar u2SubB b1 ≠ 0 := fun h0 ↦ by
      rw [hb1_fac, hb1'_sp, map_mul, map_add, map_mul, hb01'_u2, zero_add, evalZeroVar_X_of_ne (by decide : w02SubB ≠ u2SubB),
        evalZeroVar_X_of_ne (by decide : w12SubB ≠ u2SubB)] at h0
      exact hb11'_u2_ne ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero w02SubB))).resolve_left (MvPolynomial.X_ne_zero w12SubB))
    -- **Final kill:** Plug `B₂0 = C k * A₁00` and `u2 ∣ a0, a1` into `(E2)` (`r = 2`) at `v := (0,0,1,1,0) = L₀.w12 = L₁.w12 = U₂.u2 = L₄.w23 → 0`,
    -- then take `O(e04^1)` (`e04 = L₀.y₃ = U₁.w12 = L₄.y₀ → 0`)!
    set A001_w := a10 + X (w3Sub 3) * a11
    have hA001_w_fac : A₀01 = X w12SubB * A001_w := by
      rw [hA001_sp, ha0_fac, ha1_fac]; ring
    have hA001_w_deg : ∀ v, A001_w.degreeOf v ≤ 1 := fun v ↦
      (degreeOf_add_le v _ _).trans (max_le (ha10_deg v)
        ((degreeOf_mul_le v _ _).trans (by
          by_cases hv : v = w3Sub 3
          · subst hv; rw [degreeOf_X_self, degreeOf_eq_zero_of_notMem_vars (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3))))]
          · rw [MvPolynomial.degreeOf_X_of_ne hv, zero_add]; exact ha11_deg v)))
    let v00110 : InitialVertex 4 := lowerInitSub 0 w12SubB
    have hv00110_L0 : lowerInitSub 0 w12SubB = v00110 := rfl
    have hv00110_L1 : lowerInitSub 1 w12SubB = v00110 := by decide
    have hv00110_L4 : lowerInitSub 4 w23SubB = v00110 := by decide
    have hv00110_U2 : Cube.weight (Fin.insertNth 2 true u2SubB.1) < 4 ∧ upperInitSub 2 u2SubB = v00110 := ⟨by decide, by decide⟩
    -- Step 6f-1: `O(v00110^1)` of `(E2)` (`r = 2`) after clearing `Z₄` (`A(L₄)`):
    have hE2_v0 : ∀ (a : InitialData 4 K), (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (a ∘ lowerInitSub 4) (evalZeroVar w23SubB (topBSub P)) * eval (upperProf P a 1) b1 *
            eval (a ∘ lowerInitSub 0) (evalZeroVar w12SubB B₂0) * eval (a ∘ lowerInitSub 1) A001_w +
          k * eval (a ∘ lowerInitSub 1) (evalZeroVar w12SubB B₂0) * eval (a ∘ lowerInitSub 0) A001_w *
            (eval (a ∘ lowerInitSub 4) (evalZeroVar w23SubB (topASub P)) * eval (upperProf P a 1) a0 -
              eval (a ∘ lowerInitSub 4) (evalZeroVar w23SubB (topBSub P)) * eval (upperProf P a 1) a1) = 0 := by
      have hpoly :
          rename (lowerInitSub 4) (evalZeroVar w23SubB (topBSub P)) * clearedUpperEval P 1 b1 * rename (lowerInitSub 0) (evalZeroVar w12SubB B₂0) * rename (lowerInitSub 1) A001_w +
            C k * rename (lowerInitSub 1) (evalZeroVar w12SubB B₂0) * rename (lowerInitSub 0) A001_w *
              (rename (lowerInitSub 4) (evalZeroVar w23SubB (topASub P)) * clearedUpperEval P 1 a0 -
                rename (lowerInitSub 4) (evalZeroVar w23SubB (topBSub P)) * clearedUpperEval P 1 a1) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := X v00110 * rename (lowerInitSub 4) (topBSub P) * clearedUpperEval P 2 (evalZeroVar u2SubB b1) * ∏ m : Fin 5, lowerA4 (polyFn P) m)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero v00110)
            (rename_lowerInitSub_ne_zero 4 (topBSub_ne_zero_of_allDeg h)))
            (clearedUpperEval_ne_zero h 2 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb1_deg v)) hb1_u2_ne))
            (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_
        simp only [map_mul, map_prod, eval_X, eval_rename] at ha
        have hav0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        have haB4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have hab1_U2_0 : eval (upperProf P a 2) (evalZeroVar u2SubB b1) ≠ 0 := by
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
          rw [eval_clearedUpperEval 2 (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb1_deg v)) a (fun j _ ↦ haA j)] at hcl
          exact right_ne_zero_of_mul hcl
        have hU1_v_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
            (hQy3 : w3Sub 3 ∉ Q.vars) (s : K) :
            eval (upperProf P (update a v00110 s) 1) Q = eval (upperProf P a 1) Q := by
          refine eval_upperProf_update_indep hMA 1 v00110 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
          · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
            simp only [Fin.insertNth_apply_same] at h1
            exact Bool.noConfusion (h1.trans (by decide : v00110.1 1 = false))
          · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
            · exact False.elim (hQy0 (by rwa [show upSlot 1 0 = w3Sub 0 by decide] at hmem))
            · exact False.elim (hm rfl)
            · exact False.elim (hQy1 (by rwa [show upSlot 1 2 = w3Sub 1 by decide] at hmem))
            · exact by decide
            · exact False.elim (hQy3 (by rwa [show upSlot 1 4 = w3Sub 3 by decide] at hmem))
        have hU2_v_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
            (hQy3 : w3Sub 3 ∉ Q.vars) (hQu : u2SubB ∉ Q.vars) (s : K) :
            eval (upperProf P (update a v00110 s) 2) Q = eval (upperProf P a 2) Q := by
          refine eval_upperProf_update_indep hMA 2 v00110 Q (fun u _ _ heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
          · exact hQu (by
              have h2 : u = u2SubB := eq_of_insertNth_eq_upperInitSub 2 u u2SubB _ hv00110_U2.1 heq hv00110_U2.2
              rwa [← h2])
          · rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
            · exact False.elim (hQy0 (by rwa [show upSlot 2 0 = w3Sub 0 by decide] at hmem))
            · exact False.elim (hQy1 (by rwa [show upSlot 2 1 = w3Sub 1 by decide] at hmem))
            · exact False.elim (hm rfl)
            · exact by decide
            · exact False.elim (hQy3 (by rwa [show upSlot 2 4 = w3Sub 3 by decide] at hmem))
        let A40 := eval (a ∘ lowerInitSub 4) (evalZeroVar w23SubB (topASub P))
        let A41 := eval (a ∘ lowerInitSub 4) (pderiv w23SubB (topASub P))
        let B40 := eval (a ∘ lowerInitSub 4) (evalZeroVar w23SubB (topBSub P))
        let B41 := eval (a ∘ lowerInitSub 4) (pderiv w23SubB (topBSub P))
        let BL0_0 := eval (a ∘ lowerInitSub 0) (evalZeroVar w12SubB B₂0)
        let BL0_1 := eval (a ∘ lowerInitSub 0) (pderiv w12SubB B₂0)
        let BL1_0 := eval (a ∘ lowerInitSub 1) (evalZeroVar w12SubB B₂0)
        let BL1_1 := eval (a ∘ lowerInitSub 1) (pderiv w12SubB B₂0)
        let AW0 := eval (a ∘ lowerInitSub 0) A001_w
        let AW1 := eval (a ∘ lowerInitSub 1) A001_w
        let b1_U1 := eval (upperProf P a 1) b1
        let a0_U1 := eval (upperProf P a 1) a0
        let a1_U1 := eval (upperProf P a 1) a1
        let b1_U2_0 := eval (upperProf P a 2) (evalZeroVar u2SubB b1)
        let b1_U2_1 := eval (upperProf P a 2) (pderiv u2SubB b1)
        let a0_U2_1 := eval (upperProf P a 2) (pderiv u2SubB a0)
        let a1_U2_1 := eval (upperProf P a 2) (pderiv u2SubB a1)
        let Ps : Polynomial K := -(Polynomial.C B40 + Polynomial.X * Polynomial.C B41) * Polynomial.C b1_U1 *
            (Polynomial.C BL0_0 + Polynomial.X * Polynomial.C BL0_1) * Polynomial.C AW1 * (Polynomial.C b1_U2_0 + Polynomial.X * Polynomial.C b1_U2_1) +
          Polynomial.C k * (Polynomial.C BL1_0 + Polynomial.X * Polynomial.C BL1_1) * Polynomial.C AW0 * (Polynomial.C b1_U1 * Polynomial.X *
                ((Polynomial.C A40 + Polynomial.X * Polynomial.C A41) * Polynomial.C a0_U2_1 -
                  (Polynomial.C B40 + Polynomial.X * Polynomial.C B41) * Polynomial.C a1_U2_1) -
              (Polynomial.C b1_U2_0 + Polynomial.X * Polynomial.C b1_U2_1) * ((Polynomial.C A40 + Polynomial.X * Polynomial.C A41) * Polynomial.C a0_U1 -
                  (Polynomial.C B40 + Polynomial.X * Polynomial.C B41) * Polynomial.C a1_U1))
        let Gbad : MvPolynomial (InitialVertex 4) K := X v00110 * rename (lowerInitSub 4) (topBSub P) * ∏ m : Fin 5, lowerA4 (polyFn P) m
        let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = v00110 then Polynomial.X else Polynomial.C (a x)) Gbad
        have hbadP_ev (s : K) : badP.eval s = eval (update a v00110 s) Gbad := by
          dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
          | C c => simp
          | add f g hf hg => simp [hf, hg]
          | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = v00110 <;> simp [hx]
        have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
          have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a v00110)) h0
          rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
          dsimp only [Gbad] at hev; simp only [map_mul, map_prod, eval_X, eval_rename] at hev
          exact mul_ne_zero (mul_ne_zero hav0 haB4) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
        have hPs0 : Ps = 0 := poly_eq_zero_of_eval_zero_outside Ps badP hbadP_ne fun s hs ↦ by
          rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; simp only [map_mul, map_prod, eval_X, eval_rename, update_self] at hs
          have hs0 := left_ne_zero_of_mul (left_ne_zero_of_mul hs)
          have hsB4 := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
          have hsA : ∀ m : Fin 5, eval (update a v00110 s) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)) m (Finset.mem_univ m)
          have hsA4 : eval (update a v00110 s ∘ lowerInitSub 4) (topASub P) ≠ 0 := by
            have h4 := hsA 4; rw [lowerA4_eq_rename_topASub hMA, eval_rename] at h4; exact h4
          have hE := hE2 2 (Or.inl rfl) (update a v00110 s) hsA
          change eval (upperProf P (update a v00110 s) 1) B₂0 *
              (eval (update a v00110 s ∘ lowerInitSub 1) B₂0 * eval (update a v00110 s ∘ lowerInitSub 0) A₀01 * eval (upperProf P (update a v00110 s) 2) A₀01 +
                eval (update a v00110 s ∘ lowerInitSub 0) B₂0 * eval (update a v00110 s ∘ lowerInitSub 1) A₀01 * eval (upperProf P (update a v00110 s) 2) A₁00) =
            eval (update a v00110 s ∘ lowerInitSub 1) B₂0 * eval (update a v00110 s ∘ lowerInitSub 0) A₀01 *
              eval (upperProf P (update a v00110 s) 2) B₂0 * eval (upperProf P (update a v00110 s) 1) A₀01 at hE
          have hA1_eq : eval (upperProf P (update a v00110 s) 2) A₁00 = k⁻¹ * eval (upperProf P (update a v00110 s) 2) B₂0 := by
            have h1 := congrArg (MvPolynomial.eval (upperProf P (update a v00110 s) 2)) hB20_eq_k
            rw [map_mul, eval_C] at h1; rw [h1, inv_mul_cancel_left₀ hk_ne]
          rw [hA1_eq, hB20_fac, hA001_sp] at hE
          have hU1y3 : upperProf P (update a v00110 s) 1 (w3Sub 3) = lowerZ P id (update a v00110 s) 4 := by
            rw [← show upSlot 1 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide : (4 : Fin 5) ≠ 1)]
          have hU2y3 : upperProf P (update a v00110 s) 2 (w3Sub 3) = lowerZ P id (update a v00110 s) 4 := by
            rw [← show upSlot 2 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide : (4 : Fin 5) ≠ 2)]
          have hZ4 : lowerZ P id (update a v00110 s) 4 = -eval (update a v00110 s ∘ lowerInitSub 4) (topBSub P) / eval (update a v00110 s ∘ lowerInitSub 4) (topASub P) := by
            rw [lowerZ_id_eq hMA]
          have hZ4_ne : lowerZ P id (update a v00110 s) 4 ≠ 0 := by
            rw [hZ4]; exact div_ne_zero (neg_ne_zero.mpr hsB4) hsA4
          -- Expand `A₀01(L₀), A₀01(L₁)` via `hA001_w_fac` (factor of `s`), and `a0(U₂), a1(U₂), b1(U₂)` in `U₂.u2 = s`!
          have hA001_L0_eq : eval (update a v00110 s ∘ lowerInitSub 0) (a0 + X (w3Sub 3) * a1) = s * AW0 := by
            rw [← hA001_sp, hA001_w_fac, map_mul, eval_X, comp_update_lowerInitSub_eq 0 v00110 w12SubB hv00110_L0 a s, update_self, eval_update_of_notMem (notMem_vars_add_of_notMem
                (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w12SubB))
                (notMem_vars_mul_of_notMem (by simp [show w12SubB ≠ w3Sub 3 by decide])
                  (notMem_vars_pderiv_of_degreeOf_le_one (ha1_deg w12SubB))))]
          have hA001_L1_eq : eval (update a v00110 s ∘ lowerInitSub 1) (a0 + X (w3Sub 3) * a1) = s * AW1 := by
            rw [← hA001_sp, hA001_w_fac, map_mul, eval_X, comp_update_lowerInitSub_eq 1 v00110 w12SubB hv00110_L1.symm a s,
              update_self, eval_update_of_notMem (notMem_vars_add_of_notMem
                (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w12SubB))
                (notMem_vars_mul_of_notMem (by simp [show w12SubB ≠ w3Sub 3 by decide])
                  (notMem_vars_pderiv_of_degreeOf_le_one (ha1_deg w12SubB))))]
          have hBL0_eq : eval (update a v00110 s ∘ lowerInitSub 0) (X (w3Sub 3) * b1) = BL0_0 + s * BL0_1 := by
            rw [← hB20_fac, comp_update_lowerInitSub_eq 0 v00110 w12SubB hv00110_L0.symm a s, eval_update_linear (hB₂0_deg w12SubB)]
          have hBL1_eq : eval (update a v00110 s ∘ lowerInitSub 1) (X (w3Sub 3) * b1) = BL1_0 + s * BL1_1 := by
            rw [← hB20_fac, comp_update_lowerInitSub_eq 1 v00110 w12SubB hv00110_L1.symm a s, eval_update_linear (hB₂0_deg w12SubB)]
          have hA4_eq : eval (update a v00110 s ∘ lowerInitSub 4) (topASub P) = A40 + s * A41 := by
            rw [comp_update_lowerInitSub_eq 4 v00110 w23SubB hv00110_L4.symm a s, eval_update_linear (degreeOf_topASub_le_one hMA w23SubB)]
          have hB4_eq : eval (update a v00110 s ∘ lowerInitSub 4) (topBSub P) = B40 + s * B41 := by
            rw [comp_update_lowerInitSub_eq 4 v00110 w23SubB hv00110_L4.symm a s, eval_update_linear (degreeOf_topBSub_le_one hMA w23SubB)]
          have hU2u : upperProf P (update a v00110 s) 2 u2SubB = s := by
            rw [upperProf_eq_of_upperInitSub _ 2 u2SubB hv00110_U2.1 hv00110_U2.2, update_self]
          have hb1_U2_eq : eval (upperProf P (update a v00110 s) 2) b1 = b1_U2_0 + s * b1_U2_1 := by
            conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hb1_deg u2SubB)]
            rw [map_add, map_mul, eval_X, hU2u, hU2_v_ind (pderiv u2SubB b1) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))
                (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg u2SubB)) s,
              hU2_v_ind (evalZeroVar u2SubB b1) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))))
                (notMem_vars_evalZeroVar u2SubB b1) s]; ring
          have ha0_U2_eq : eval (upperProf P (update a v00110 s) 2) a0 = s * a0_U2_1 := by
            conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (ha0_deg u2SubB)]
            rw [ha0_u2, add_zero, map_mul, eval_X, hU2u, hU2_v_ind (pderiv u2SubB a0) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01))
                (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg u2SubB)) s]
          have ha1_U2_eq : eval (upperProf P (update a v00110 s) 2) a1 = s * a1_U2_1 := by
            conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (ha1_deg u2SubB)]
            rw [ha1_u2, add_zero, map_mul, eval_X, hU2u, hU2_v_ind (pderiv u2SubB a1) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3))))
                (notMem_vars_pderiv_of_degreeOf_le_one (ha1_deg u2SubB)) s]
          rw [hA001_L0_eq, hA001_L1_eq, hBL0_eq, hBL1_eq] at hE
          simp only [map_add, map_mul, eval_X, hU1y3, hU2y3, hb1_U2_eq, ha0_U2_eq, ha1_U2_eq,
            hU1_v_ind b1 (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0) (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1)
              (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3))) s, hU1_v_ind a0 (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0) (notMem_vars_ez_of_notMem _ _ _ hA₀01_y1)
              (notMem_vars_evalZeroVar (w3Sub 3) A₀01) s, hU1_v_ind a1 (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0) (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1)
              (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3))) s] at hE
          have hfac : (lowerZ P id (update a v00110 s) 4 * s) * (k⁻¹ * lowerZ P id (update a v00110 s) 4 * b1_U1 * (BL0_0 + s * BL0_1) * AW1 * (b1_U2_0 + s * b1_U2_1) +
                (BL1_0 + s * BL1_1) * AW0 * (b1_U1 * (s * a0_U2_1 + lowerZ P id (update a v00110 s) 4 * (s * a1_U2_1)) -
                  (b1_U2_0 + s * b1_U2_1) * (a0_U1 + lowerZ P id (update a v00110 s) 4 * a1_U1))) = 0 := by
            linear_combination hE
          have hinner := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hZ4_ne hs0)
          rw [hZ4, hA4_eq, hB4_eq] at hinner
          rw [hA4_eq] at hsA4
          have hcleared : Ps.eval s = 0 := by
            simp only [Ps, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
            field_simp [hk_ne, hsA4] at hinner
            linear_combination hinner
          exact hcleared
        have hc0 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) hPs0
        simp only [Ps, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, zero_mul, mul_zero, add_zero] at hc0
        have hinner0 : B40 * b1_U1 * BL0_0 * AW1 + k * BL1_0 * AW0 * (A40 * a0_U1 - B40 * a1_U1) = 0 :=
          (mul_eq_zero.mp (show -b1_U2_0 * (B40 * b1_U1 * BL0_0 * AW1 + k * BL1_0 * AW0 * (A40 * a0_U1 - B40 * a1_U1)) = 0 by
            linear_combination hc0)).resolve_left (neg_ne_zero.mpr hab1_U2_0)
        simp only [map_add, map_sub, map_mul, eval_C, eval_rename, eval_clearedUpperEval 1 hb1_deg a (fun j _ ↦ haA j), eval_clearedUpperEval 1 ha0_deg a (fun j _ ↦ haA j),
          eval_clearedUpperEval 1 ha1_deg a (fun j _ ↦ haA j)]
        linear_combination (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) j)) * hinner0
      intro a haA
      have h1 := congrArg (MvPolynomial.eval a) hpoly
      simp only [map_zero, map_add, map_sub, map_mul, eval_C, eval_rename, eval_clearedUpperEval 1 hb1_deg a (fun j _ ↦ haA j), eval_clearedUpperEval 1 ha0_deg a (fun j _ ↦ haA j),
        eval_clearedUpperEval 1 ha1_deg a (fun j _ ↦ haA j)] at h1
      have hfac : (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) j)) * (eval (a ∘ lowerInitSub 4) (evalZeroVar w23SubB (topBSub P)) * eval (upperProf P a 1) b1 *
              eval (a ∘ lowerInitSub 0) (evalZeroVar w12SubB B₂0) * eval (a ∘ lowerInitSub 1) A001_w +
            k * eval (a ∘ lowerInitSub 1) (evalZeroVar w12SubB B₂0) * eval (a ∘ lowerInitSub 0) A001_w *
              (eval (a ∘ lowerInitSub 4) (evalZeroVar w23SubB (topASub P)) * eval (upperProf P a 1) a0 -
                eval (a ∘ lowerInitSub 4) (evalZeroVar w23SubB (topBSub P)) * eval (upperProf P a 1) a1)) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ haA j)
    -- Step 6f-2: In `hE2_v0`, divide by `e04` (`L₄.y₀ = L₀.y₃ = U₁.w12`) and take `e04 → 0`:
    -- gives `k * (e14 * b01(L₁)) * a10(L₀) * (e14 * A₀01(L₄)) * a10(U₁) = 0`, CONTRADICTION!
    have hA_w23_eq : evalZeroVar w23SubB (topASub P) = X (w3Sub 1) * A₀01 + X (w3Sub 0) * (A₁00 + X (w3Sub 1) * evalZeroVar w23SubB A₁_y11) := by
      rw [hA_eq, hA₀_eq, hA₁_y1_sp]
      simp only [map_add, map_mul, evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w23SubB), evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w23SubB)]; rfl
    have hB_w23_eq : evalZeroVar w23SubB (topBSub P) = X (w3Sub 0) * (X (w3Sub 1) * B₂0) := by
      rw [hB_eq, hB1_eq]
      simp only [map_mul, evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w23SubB), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w23SubB)]; rfl
    have hB20_w12_eq : evalZeroVar w12SubB B₂0 = X (w3Sub 3) * b01 := by
      rw [hB20_fac, map_mul, evalZeroVar_X_of_ne (by decide : w3Sub 3 ≠ w12SubB)]
    let Gfin : MvPolynomial (InitialVertex 4) K := X e14 * rename (lowerInitSub 1) b01 * rename (lowerInitSub 0) a10 * rename (lowerInitSub 4) A₀01 *
        clearedUpperEval P 1 a10 * ∏ m : Fin 5, lowerA4 (polyFn P) m
    have hGfin : Gfin ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero e14)
        (rename_lowerInitSub_ne_zero 1 hb01_ne)) (rename_lowerInitSub_ne_zero 0 ha10_ne))
        (rename_lowerInitSub_ne_zero 4 hA001_ne)) (clearedUpperEval_ne_zero h 1 ha10_deg ha10_ne))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hGfin
    simp only [Gfin, map_mul, map_prod, eval_X, eval_rename] at ha
    have hae14 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
    have hab01_L1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
    have haa10_L0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have haA001_L4 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haa10_U1 : eval (upperProf P a 1) a10 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 1 ha10_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP0 : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e04 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP0_ev (s : K) : badP0.eval s = eval (update a e04 s) Gbad := by
      dsimp only [badP0]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e04 <;> simp [hx]
    have hbadP0_ne : badP0 ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e04)) h0
      rw [hbadP0_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    let badP : Polynomial K := Polynomial.X * badP0
    let t1 := a e14
    let B20_4 := eval (a ∘ lowerInitSub 4) B₂0
    let A001_4 := eval (a ∘ lowerInitSub 4) A₀01
    let A1_4 := eval (a ∘ lowerInitSub 4) (A₁00 + X (w3Sub 1) * evalZeroVar w23SubB A₁_y11)
    let b01_0 := eval (a ∘ lowerInitSub 0) b01
    let b01_1 := eval (a ∘ lowerInitSub 1) b01
    let a10_0 := eval (a ∘ lowerInitSub 0) a10
    let a11_0L := eval (a ∘ lowerInitSub 0) a11
    let AW1 := eval (a ∘ lowerInitSub 1) A001_w
    let b01_U1 := eval (upperProf P a 1) b01
    let b11_U1 := eval (upperProf P a 1) b11
    let a10_U1 := eval (upperProf P a 1) a10
    let a11_U1 := eval (upperProf P a 1) a11
    let Qf : Polynomial K := Polynomial.X * Polynomial.C (t1 * B20_4) * (Polynomial.C b01_U1 + Polynomial.X * Polynomial.C b11_U1) * Polynomial.C b01_0 * Polynomial.C AW1 +
      Polynomial.C (k * t1 * b01_1) * (Polynomial.C a10_0 + Polynomial.X * Polynomial.C a11_0L) *
        ((Polynomial.C (t1 * A001_4) + Polynomial.X * Polynomial.C A1_4) * Polynomial.C a10_U1 -
          Polynomial.X * Polynomial.C (t1 * B20_4) * Polynomial.C a11_U1)
    have hQf0 : Qf = 0 := poly_eq_zero_of_eval_zero_outside Qf badP (mul_ne_zero Polynomial.X_ne_zero hbadP0_ne) fun s hs ↦ by
      dsimp only [badP] at hs; rw [Polynomial.eval_mul, Polynomial.eval_X, hbadP0_ev] at hs
      have hs0 := left_ne_zero_of_mul hs
      have hsA : ∀ m : Fin 5, eval (update a e04 s) (lowerA4 (polyFn P) m) ≠ 0 := by
        have h1 := right_ne_zero_of_mul hs; dsimp only [Gbad] at h1; rw [map_prod] at h1
        exact fun m ↦ (Finset.prod_ne_zero_iff.mp h1) m (Finset.mem_univ m)
      have h0 := hE2_v0 (update a e04 s) hsA
      rw [hA_w23_eq, hB_w23_eq, hB20_w12_eq, hb1_sp, ha0_fac, ha1_fac] at h0
      have hL4y0 : (update a e04 s ∘ lowerInitSub 4) (w3Sub 0) = s := by
        change update a e04 s (lowerInitSub 4 (w3Sub 0)) = s; rw [← he04_L4, update_self]
      have hL4y1 : (update a e04 s ∘ lowerInitSub 4) (w3Sub 1) = t1 := by
        change update a e04 s (lowerInitSub 4 (w3Sub 1)) = a e14; rw [← he14_L4, update_of_ne (by decide : e14 ≠ e04)]
      have hL0y3 : (update a e04 s ∘ lowerInitSub 0) (w3Sub 3) = s := by
        change update a e04 s (lowerInitSub 0 (w3Sub 3)) = s; rw [← he04_L0, update_self]
      have hL1y3 : (update a e04 s ∘ lowerInitSub 1) (w3Sub 3) = t1 := by
        change update a e04 s (lowerInitSub 1 (w3Sub 3)) = a e14; rw [← he14_L1, update_of_ne (by decide : e14 ≠ e04)]
      have hU1w12 : upperProf P (update a e04 s) 1 w12SubB = s := by
        rw [upperProf_eq_of_upperInitSub _ 1 w12SubB hw12_U1.1 hw12_U1.2, update_self]
      have hA1_4_eq : eval (update a e04 s ∘ lowerInitSub 4) (A₁00 + X (w3Sub 1) * evalZeroVar w23SubB A₁_y11) = A1_4 := eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 _
          (notMem_vars_add_of_notMem hA₁00_y0 (notMem_vars_mul_of_notMem (by simp [show w3Sub 0 ≠ w3Sub 1 by decide])
            (notMem_vars_ez_of_notMem _ _ _ hA₁_y11_y0))) a s
      have hAW0_eq : eval (update a e04 s ∘ lowerInitSub 0) A001_w = a10_0 + s * a11_0L := by
        show eval (update a e04 s ∘ lowerInitSub 0) (a10 + X (w3Sub 3) * a11) = _
        rw [map_add, map_mul, eval_X, hL0y3,
          eval_update_lower_indep_of_notMem 0 e04 (w3Sub 3) he04_L0 a10 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01)) a s,
          eval_update_lower_indep_of_notMem 0 e04 (w3Sub 3) he04_L0 a11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3)))) a s]
      simp only [map_add, map_mul, eval_X, hL4y0, hL4y1, hL0y3, hL1y3, hU1w12, hA1_4_eq, hAW0_eq, eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 B₂0 hB₂0_y0 a s,
        eval_update_lower_indep_of_notMem 4 e04 (w3Sub 0) he04_L4 A₀01 hA₀01_y0 a s,
        eval_update_lower_indep_of_notMem 0 e04 (w3Sub 3) he04_L0 b01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))) a s,
        eval_update_rename_lower_indep 1 e04 he04_bit1 a s b01, eval_update_rename_lower_indep 1 e04 he04_bit1 a s A001_w,
        hU1_e04_ind b01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))) (notMem_vars_evalZeroVar w12SubB b1) a s,
        hU1_e04_ind b11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg (w3Sub 3)))) (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w12SubB)) a s,
        hU1_e04_ind a10 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 3) A₀01)) (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w12SubB)) a s,
        hU1_e04_ind a11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg (w3Sub 3)))) (notMem_vars_pderiv_of_degreeOf_le_one (ha1_deg w12SubB)) a s] at h0
      have hfac : s * Qf.eval s = 0 := by
        simp only [Qf, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_left hs0
    have hc0 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) hQf0
    simp only [Qf, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, zero_mul, zero_add, add_zero, sub_zero] at hc0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hk_ne hae14) hab01_L1) haa10_L0)
      (mul_ne_zero hae14 haA001_L4)) haa10_U1 (by linear_combination hc0)


end LeafBetaH2ClassAconstBranchIIbPart1Internal

end BranchIIbKill

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
