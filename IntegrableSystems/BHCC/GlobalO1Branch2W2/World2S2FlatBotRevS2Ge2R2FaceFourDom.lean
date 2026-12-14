/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2TheoremGUniv
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingR2Bridge

/-!
# DPV at `r = 2`: (D1) for any face, and Theorem G for the cells `S ∋ 3` and `S = {0}`

`World2S2FlatBotRevS2Ge2R2TheoremGUniv` proves the universal Theorem G
(`ThetaData.fourFaceRatio_of_gUniv_ne_zero`) and applies it to the DPV cells `S ∋ 1` through
(D1) for face `1` (`exists_generic_faceOneDom_of_dpv`, which needs `G_{l_1} ≢ 0`), and to the
cells `S ∋ 2` through `revDirPoly`. This file supplies (D1) for an arbitrary face `j ≠ 0` of a
DPV polynomial (the DPV analogue of `exists_generic_faceDom_of_sing`), and uses face `4`, which
needs `G_{l_3} ≢ 0`, for the cells `S ∋ 3`. The cell `{0}` goes to the cell `{3}` through
`revDirPoly` (`Fin.rev` exchanges `0 ↔ 3` and `1 ↔ 2`).

## Main results

* `tauUp_single_lagW3_dpv`, `faceDom_of_dpv`, `exists_generic_faceDom_of_dpv`: (D1) for face
  `j ≠ 0` of `R = complementPoly Q` at generic `x` when `r = 2` and `clearedGradX R w ≠ 0` for the
  slot `w` that carries the three private coefficients of face `j`.
* `exists_generic_faceFourDom_of_dpv`: face `4`, `w = lagW3 3`.
* `false_of_dpvR2_fourFaceRatio_faceDom`: Theorem C'' for DPV with (D1) for any face `j ≠ 0`.
* `false_of_dpvR2_thetaFourFaceRatio_of_three_mem`, `false_of_dpvR2_gUniv_of_three_mem`,
  `false_of_dpvR2_gUniv_rev_of_zero_mem`.
* Named cells: `false_of_dpvR2_cell03A0_gUniv` (`O1DPVCell03A0`, `S = {0,3}`; the extra
  hypothesis `a = 0` of that cell is not needed), `false_of_dpvR2_cell3_gUniv` (`S = {3}`),
  `false_of_dpvR2_cell0_gUniv` (`O1DPVCell0`, `S = {0}`, through `revDirPoly`),
  `false_of_dpvR2_cell1_gUniv` (`O1DPVCell1`).
* `false_of_dpvR2_gUniv_of_nonempty`: every DPV cell with nonempty `W₃` support at `r = 2` is
  impossible unless the tangent-cone data of `complementPoly Q` or of
  `complementPoly (revDirPoly Q)` lie on `gUniv = 0` at Zariski-dense `x`.

## Coverage at `r = 2`

The seven open DPV cells of `O1OpenAssembly` (`O1DPVCell03A0`, `123`, `02`, `12`, `01`, `0`, `1`)
all have a `gUniv` corollary at `r = 2` now: `123`, `12`, `01`, `1` (`1 ∈ S`, face `1`), `02`
(`revDirPoly`, `S ∋ 2`), `03A0` (`3 ∈ S`, face `4`), `0` (`revDirPoly` to `{3}`, face `4`).
The remaining hypothesis in every cell is `gUniv ≠ 0` at generic `x` (for `Q` or for
`revDirPoly Q`); the cases `r ≥ 3` are not touched.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (revDirPoly)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### (D1) for face `j` of a DPV polynomial -/

/-- **The private coefficient `τ_{j,k}` for DPV** (`R = complementPoly Q`). If `w` is the
non-top slot with `ins(j.succAbove k, false, w) = ins(j, false, lagW3 k)`, then
`τ_{j,k} = -∂_w R(X) / A(x)`. -/
theorem tauUp_single_lagW3_dpv [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : DoublePoleVanishData Q) {x : Fin 4 → K}
    (hαR : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAR : eval x (allDegA (complementPoly Q)) ≠ 0) (j : Fin 5) (k : Fin 4) {w : Vertex 4}
    (hwt : w ≠ top4V)
    (hw : (Fin.insertNth (j.succAbove k) false w : Vertex 5) = Fin.insertNth j false (lagW3 k)) :
    tauUp (complementPoly Q) (layB (x 0) (x 1) (x 2) (x 3))
        (Pi.single (Fin.insertNth j false (lagW3 k)) 1) j (lagW3 k) =
      -eval (splitProfX (complementPoly Q) x) (pderiv w (complementPoly Q)) /
        eval x (allDegA (complementPoly Q)) := by
  classical
  have hMAR : IsMultiAffine (complementPoly Q) := (dpvCandR h).multiAffine
  rw [tauUp_layB_lagW3_eq_sum_splitProfX hMAR (allDegDisc_rev_aw3 h.hΔ) hαR hAR,
    Finset.sum_eq_single w]
  · rw [ite_eq_right hwt, hw, Pi.single_eq_same, mul_one]
  · intro v _ hvw
    by_cases hvt : v = top4V
    · rw [ite_eq_left hvt]
    · rw [ite_eq_right hvt, ← hw, Pi.single_eq_of_ne, mul_zero]
      intro heq
      exact hvw (insertNth_false_injective_sb _ heq)
  · intro hw'; exact absurd (Finset.mem_univ w) hw'

/-- **(D1) for face `j ≠ 0` of a DPV polynomial at a point `x`.** With `R = complementPoly Q`:
`α(x) ≠ 0`, `A(x) ≠ 0`, `Dr ≠ 0` at `x`, and `∂_w R(X) ≠ 0` for the slot `w` carrying the three
private coefficients of face `j`. -/
theorem faceDom_of_dpv [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : DoublePoleVanishData Q) {x : Fin 4 → K}
    (hαR : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAR : eval x (allDegA (complementPoly Q)) ≠ 0)
    (hDr : drForm (complementPoly Q) x ≠ 0) {j : Fin 5} (hj : j ≠ 0)
    {w : Vertex 4} (hwt : w ≠ top4V)
    (hw : ∀ k : Fin 4, k ≠ 0 →
      (Fin.insertNth (j.succAbove k) false w : Vertex 5) = Fin.insertNth j false (lagW3 k))
    (hG : eval (splitProfX (complementPoly Q) x) (pderiv w (complementPoly Q)) ≠ 0) :
    FaceDom (complementPoly Q) x j := by
  have hMAR : IsMultiAffine (complementPoly Q) := (dpvCandR h).multiAffine
  refine faceDom_of_ne_zero hj hαR (drP_zero_ne_zero hMAR hDr) fun k hk ↦ ?_
  rw [tauUp_single_lagW3_dpv h hαR hAR j k hwt (hw k hk)]
  exact div_ne_zero (neg_ne_zero.mpr hG) hAR

/-- **(D1) for face `j ≠ 0` at generic `x`, DPV at `r = 2`.** If `globalMinOrderBT = 2` and
`clearedGradX R w ≠ 0` (`R = complementPoly Q`) for the slot `w` carrying the private
coefficients of face `j`, then `FaceDom R x j` holds off the zero set of a nonzero polynomial. -/
theorem exists_generic_faceDom_of_dpv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr : globalMinOrderBT (dpvCandR h) = 2) {j : Fin 5} (hj : j ≠ 0)
    {w : Vertex 4} (hwt : w ≠ top4V)
    (hw : ∀ k : Fin 4, k ≠ 0 →
      (Fin.insertNth (j.succAbove k) false w : Vertex 5) = Fin.insertNth j false (lagW3 k))
    (hG : clearedGradX (complementPoly Q) w ≠ 0) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      FaceDom (complementPoly Q) x j := by
  classical
  set R := complementPoly Q
  obtain ⟨D, hD, hDm⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder (dpvCandR h)
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hren : ∀ {P : MvPolynomial (Fin 3) K}, P ≠ 0 → rename Fin.succ P ≠ 0 := fun hP h0 ↦
    hP (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  refine ⟨rename Fin.succ (allDegAlpha R) * allDegA R * clearedGradX R w * rename Fin.succ D,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hren hαR) (dpv_allDegA_ne_zero h)) hG) (hren hD),
    fun x hx ↦ ?_⟩
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmx, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨hαx, hAx⟩, hGx⟩, hDx⟩ := hx
  rw [eval_clearedGradX R w x hαx] at hGx
  have hDr := hDm _ hDx
  rw [hr] at hDr
  exact faceDom_of_dpv h hαx hAx hDr hj hwt hw (right_ne_zero_of_mul hGx)

/-- **(D1) for face `4` at generic `x`, DPV at `r = 2` with `G_{l_3} ≢ 0`.** -/
theorem exists_generic_faceFourDom_of_dpv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hG : clearedGradX (complementPoly Q) (lagW3 3) ≠ 0) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      FaceDom (complementPoly Q) x 4 :=
  exists_generic_faceDom_of_dpv h hr (by decide) (lagW3_ne_top4V_sb 3) insertNth_four_private hG

/-! ### Theorem C'' for DPV with (D1) for any face -/

/-- **DPV at `r ≥ 2` modulo FourFaceRatio and (D1) for some face `j ≠ 0`** (generalizes
`false_of_dpvR2_fourFaceRatio`, which uses face `1`). -/
theorem false_of_dpvR2_fourFaceRatio_faceDom [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h))
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (∃ j : Fin 5, j ≠ 0 ∧ FaceDom (complementPoly Q) x j) ∧
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q)) a →
        FourFaceRatio (complementPoly Q) x
          (homogPartBT a (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
            (pderiv top4V (complementPoly Q)))) a) :
    False := by
  classical
  obtain ⟨F₁, hF₁, hF₁x⟩ := hgen
  obtain ⟨hMA, hcons, hΔ, -, -, -, F₂, hF₂, hF₂x⟩ := dpv_polePath_hyps_generic h hr2
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hF₁ hF₂)
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨⟨j, hj, hdom⟩, hratio⟩ := hF₁x x hx.1
  obtain ⟨hαx, hAx, -, hDr, hinf⟩ := hF₂x x hx.2
  have hA_ne := pderiv_top4V_ne_zero_of_fullSupport (dpvCandR h).multiAffine
    (dpvCandR h).fullSupport
  have hexA : ∃ n : ℕ, homogPartBT n (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
      (pderiv top4V (complementPoly Q))) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero _ hA_ne)
  have hL : IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
      (pderiv top4V (complementPoly Q)) (Nat.find hexA) :=
    ⟨Nat.find_spec hexA, fun n hn ↦ by by_contra hne; exact Nat.find_min hexA hn hne⟩
  exact false_of_fourFaceRatio_faceDom hMA hcons hΔ hαx hAx hDr hinf hA_ne hL (hratio _ hL) hj hdom

/-- **DPV at `r = 2` with `G_{l_3} ≢ 0`, modulo FourFaceRatio only** (face `4`; the analogue of
`false_of_dpvR2_fourFaceRatio_of_gradL1`). -/
theorem false_of_dpvR2_fourFaceRatio_of_gradL3 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hG : clearedGradX (complementPoly Q) (lagW3 3) ≠ 0)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q)) a →
        FourFaceRatio (complementPoly Q) x
          (homogPartBT a (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
            (pderiv top4V (complementPoly Q)))) a) :
    False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := exists_generic_faceFourDom_of_dpv h hr hG
  obtain ⟨F₂, hF₂, hF₂x⟩ := hgen
  refine false_of_dpvR2_fourFaceRatio_faceDom h hr.ge
    ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun x hx ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  exact ⟨⟨4, by decide, hF₁x x hx.1⟩, hF₂x x hx.2⟩

/-! ### The Theta bridge and Theorem G for `S ∋ 3` -/

/-- **The Theta bridge for every cell `S ∋ 3`**: a DPV polynomial in the cell `S` with
`globalMinOrderBT = 2` does not exist if the Theta model of the tangent-cone data satisfies
`FourFaceRatio` at generic `x`. -/
theorem false_of_dpvR2_thetaFourFaceRatio_of_three_mem [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S) (h3 : 3 ∈ S) (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q)) a →
        (thetaDataOf (complementPoly Q) x).FourFaceRatio
          (homogPartBT a (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
            (pderiv top4V (complementPoly Q)))) a) :
    False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := hgen
  obtain ⟨F₂, hF₂, hF₂x⟩ := exists_generic_polePathVt_eq_thetaFace h hr.ge
  refine false_of_dpvR2_fourFaceRatio_of_gradL3 h hr ((hT 3).mpr h3)
    ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun x hx a ha ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hαx, hAx, -, -⟩ := hF₂x x hx.2
  exact (fourFaceRatio_iff_theta h hr.ge hαx hAx _ a).mpr (hF₁x x hx.1 a ha)

/-- **Every DPV cell `S ∋ 3` at `r = 2` lies on the hypersurface `gUniv = 0`.** A
`DoublePoleVanishData` polynomial `Q` with `W3SuppEq Q S`, `3 ∈ S` and `r = 2` does not exist if
the tangent-cone data `thetaDataOf R x` (`R = complementPoly Q`) satisfy `gUniv ≠ 0` at generic
`x`. -/
theorem false_of_dpvR2_gUniv_of_three_mem [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S) (h3 : 3 ∈ S) (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0) : False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := exists_generic_thetaDataOf_admissibleCell h hT hr
  obtain ⟨F₂, hF₂, hF₂x⟩ := hg
  refine false_of_dpvR2_thetaFourFaceRatio_of_three_mem h hT h3 hr
    ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun x hx a ha ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  exact (thetaDataOf (complementPoly Q) x).fourFaceRatio_of_gUniv_ne_zero
    (hF₁x x hx.1).toAdmissibleCore (hF₂x x hx.2)
    (leadAdmissible_of_isLeadingOrderBT (dpvCandR h).multiAffine ha)

/-- **The remaining hypothesis for a cell `S ∋ 3`, stated exactly**: the tangent-cone data at
every `x` off some nonzero polynomial satisfy `gUniv = 0`. -/
theorem dpvR2_gUniv_eq_zero_of_three_mem [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S) (h3 : 3 ∈ S) (hr : globalMinOrderBT (dpvCandR h) = 2)
    (F : MvPolynomial (Fin 4) K) (hF : F ≠ 0) :
    ∃ x : Fin 4 → K, eval x F ≠ 0 ∧ (thetaDataOf (complementPoly Q) x).gUniv = 0 := by
  by_contra hc
  push Not at hc
  exact false_of_dpvR2_gUniv_of_three_mem h hT h3 hr ⟨F, hF, hc⟩

/-- `r = 2` is preserved by `revDirPoly`. -/
theorem globalMinOrderBT_dpvCandR_revDirPoly [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr : globalMinOrderBT (dpvCandR h) = 2) :
    globalMinOrderBT (dpvCandR (doublePoleVanishData_revDirPoly h)) = 2 := by
  rw [globalMinOrderBT_congr (complementPoly_revDirPoly Q)
    (dpvCandR (doublePoleVanishData_revDirPoly h))
    (allDegCandidate_revDirPoly (dpvCandR h)), globalMinOrderBT_revDirPoly]
  exact hr

/-- **Every DPV cell `S ∋ 0` at `r = 2`, through `revDirPoly`.** `revDirPoly Q` lies in the cell
`S.image Fin.rev ∋ 3`; the hypothesis is on the tangent-cone data of
`complementPoly (revDirPoly Q)`. -/
theorem false_of_dpvR2_gUniv_rev_of_zero_mem [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S) (h0 : 0 ∈ S) (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly (revDirPoly Q)) x).gUniv ≠ 0) : False :=
  false_of_dpvR2_gUniv_of_three_mem (doublePoleVanishData_revDirPoly h) (w3SuppEq_revDirPoly hT)
    (Finset.mem_image.2 ⟨0, h0, by decide⟩) (globalMinOrderBT_dpvCandR_revDirPoly h hr) hg

/-! ### Named cells -/

/-- **DPV cell `{0,3}` at `r = 2` lies on `gUniv = 0`** (the `r = 2` slice of `O1DPVCell03A0`,
without its hypothesis that every `W₂` gradient of `complementPoly Q` vanishes). -/
theorem false_of_dpvR2_cell03A0_gUniv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0) : False :=
  false_of_dpvR2_gUniv_of_three_mem h hT (by decide) hr hg

/-- **DPV cell `{3}` at `r = 2` lies on `gUniv = 0`** (face `4`). -/
theorem false_of_dpvR2_cell3_gUniv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {3})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0) : False :=
  false_of_dpvR2_gUniv_of_three_mem h hT (by decide) hr hg

/-- **DPV cell `{0}` at `r = 2` lies on `gUniv = 0` for `revDirPoly Q`** (the `r = 2` slice of
`O1DPVCell0`; cell `{3}` after `revDirPoly`, face `4`). -/
theorem false_of_dpvR2_cell0_gUniv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly (revDirPoly Q)) x).gUniv ≠ 0) : False :=
  false_of_dpvR2_gUniv_rev_of_zero_mem h hT (by decide) hr hg

/-- **DPV cell `{1}` at `r = 2` lies on `gUniv = 0`** (the `r = 2` slice of `O1DPVCell1`, face
`1`). -/
theorem false_of_dpvR2_cell1_gUniv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0) : False :=
  false_of_dpvR2_gUniv_of_one_mem h hT (by decide) hr hg

/-! ### Summary: every DPV cell with nonempty `W₃` support at `r = 2` -/

/-- **Every DPV cell at `r = 2` is impossible off `gUniv = 0`.** For a `DoublePoleVanishData`
polynomial `Q` with nonempty `W₃` support `S` (this covers all seven open DPV cells of
`O1OpenAssembly` and their `revDirPoly` images) and `globalMinOrderBT = 2`: if the tangent-cone
data of both `complementPoly Q` and `complementPoly (revDirPoly Q)` satisfy `gUniv ≠ 0` at generic
`x`, then `False`. (Only one of the two hypotheses is used in each case: `Q` for `1 ∈ S` or
`3 ∈ S`, `revDirPoly Q` for `2 ∈ S` or `0 ∈ S`.) -/
theorem false_of_dpvR2_gUniv_of_nonempty [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S) (hS : S.Nonempty) (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0)
    (hg' : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly (revDirPoly Q)) x).gUniv ≠ 0) : False := by
  obtain ⟨q, hq⟩ := hS
  fin_cases q
  · exact false_of_dpvR2_gUniv_rev_of_zero_mem h hT hq hr hg'
  · exact false_of_dpvR2_gUniv_of_one_mem h hT hq hr hg
  · exact false_of_dpvR2_gUniv_rev_of_two_mem h hT hq hr hg'
  · exact false_of_dpvR2_gUniv_of_three_mem h hT hq hr hg

/-- **The `r = 2` slices of the seven open DPV cells of `O1OpenAssembly`, modulo `gUniv`.** For
a `DoublePoleVanishData` polynomial `Q` at `r = 2` in any of the cells `{0,3}`, `{1,2,3}`,
`{0,2}`, `{1,2}`, `{0,1}`, `{0}`, `{1}`, the tangent-cone data of `complementPoly Q` or of
`complementPoly (revDirPoly Q)` satisfy `gUniv = 0` on a Zariski-dense set of `x` (outside the
zero set of every nonzero polynomial `F`). -/
theorem dpvR2_openCell_gUniv_eq_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S)
    (hS : S = {0, 3} ∨ S = {1, 2, 3} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 1} ∨ S = {0} ∨ S = {1})
    (hr : globalMinOrderBT (dpvCandR h) = 2) :
    (∀ F : MvPolynomial (Fin 4) K, F ≠ 0 →
      ∃ x : Fin 4 → K, eval x F ≠ 0 ∧ (thetaDataOf (complementPoly Q) x).gUniv = 0) ∨
    (∀ F : MvPolynomial (Fin 4) K, F ≠ 0 →
      ∃ x : Fin 4 → K, eval x F ≠ 0 ∧
        (thetaDataOf (complementPoly (revDirPoly Q)) x).gUniv = 0) := by
  have hne : S.Nonempty := by
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  by_contra hc
  push Not at hc
  obtain ⟨⟨F, hF, hFx⟩, ⟨F', hF', hF'x⟩⟩ := hc
  exact false_of_dpvR2_gUniv_of_nonempty h hT hne hr ⟨F, hF, hFx⟩ ⟨F', hF', hF'x⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
