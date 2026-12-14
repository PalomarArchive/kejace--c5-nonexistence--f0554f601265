/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2TheoremG
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1R1N0

/-!
# Theorem G for every DPV cell at `r = 2`: the universal certificate at `η_c`

`World2S2FlatBotRevS2Ge2R2TheoremG` proves P2' (`FourFaceRatio`) for the DPV cell `{1,2,3}` off
the hypersurface `g' = 0`, with a certificate at the origin point `η*`. The CAS search of step
`s2-dpv-cells-theorem-g` (`scripts/cas/o1-dpv-cells-thmG/results/`, `common-point.md`,
`common-entries.txt`, `elim-common-S123.txt`) found one source point that works for every `W₃`
support `S` with Lean's rows `rowM`, `rowI`, `rowJ` unchanged:
`η_c`: `t = 1`, `η_{0} = 2`, `η_{[5]∖{0,1}} = 1`, `η_{[5]∖{2,3}} = 2`, all other coordinates `0`.
This file proves the resulting statement in Lean, for every cell at once.

Notation (all in the `drC` scale, `drC q r` the `X_{s_q} X_{l_r}` coefficient of `Dr`):
`w = α + 2 π(s₀)`, `Z_r = ζ(l_r) w + 2 drC 0 r`, `F_qr = drC q r · w − 2 drC 0 r · π(s_q)`,
`Q2w = w (D02 D10 + D10 D12 + D02 D20 + D12 D20 − D00 D22) − 2 π(s₁) D02 (D00 + D10 + D20)`,
`X = F22 (D20 Z2 − D10 Z1) + D00 Z1 (D20 π(s₁) − D10 π(s₂))`. With `D_qr = drC q r / α`
(the CAS scale) these are `α` times, resp. `α²` times, the CAS factors; the CAS factor `X` of
`common-point.md` is `−X / α²` here (checked with sympy).

## Results

* `ThetaData.AdmissibleCore`, `ThetaData.AdmissibleCell S`: the admissible family of
  `AdmissibleCell123` without, resp. with, the support field `ζ(l_q) ≠ 0 ↔ q ∈ S`;
  `thetaDataOf_admissibleCell`, `exists_generic_thetaDataOf_admissibleCell` for `W3SuppEq Q S`.
* Lemma O_c (`alpha_mul_thetaJac_sing`, `alpha_mul_thetaJac_edge`, `thetaJac_zero`): the
  entries at a point whose middle directions are supported on `s₀` and one `l_r`; at `η_c`
  (`midDir_starC_*`), `S(s, M) = α w_s² ∂Θ_s/∂η_M` is `−w Z_r` on an edge, `−e_s F_{q r_s}` on a
  singleton (`s ≥ 1`) and `−α e_0 drC q 0` (`s = 0`).
* `univ_ker_alg`: the elimination, as a statement about 15 linear equations over a field
  (pivots `w Z1`, `w Z2`, `w Z3`, `α D00`, `F30`, `w`, a `3 × 3` block with determinant `2 α X`,
  `F32`, a `4 × 4` block with determinant `−4 α² D00 F22 Q2w`, `w Z1`, `w Z2`). No `Matrix.det`
  expansion.
* `ThetaData.bMat_starC_ker`, `ThetaData.fourFaceRatio_of_gUniv_ne_zero` (Theorem G, universal).
* DPV corollaries: `false_of_dpvR2_gUniv_of_one_mem` (every cell `S ∋ 1`: 1, 01, 12, 13, 123,
  …), `false_of_dpvR2_gUniv_rev_of_two_mem` (every cell `S ∋ 2` through `revDirPoly`: 02, 23,
  …), and the named cells 12, 123, 02.

## Remaining hypothesis

For a DPV cell `S` with `1 ∈ S` (or `2 ∈ S`, through `revDirPoly`) at `r = 2`, the tangent-cone
data `thetaDataOf R x` (`R = complementPoly Q`, resp. of `revDirPoly Q`) satisfy `gUniv = 0` on a
Zariski-dense set of `x`: the tangent cone of `R` at generic `x` lies on the hypersurface
`w D00 Z1 Z2 Z3 F32 F30 F22 Q2w X = 0`, where `Z_q = 2 drC 0 q` for `q ∉ S`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV revDirPoly)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace
open IntegrableSystems.BHCC.GlobalO1Branch2W2.FourFace

variable {K : Type*} [Field K]

/-! ### Part 1: the admissible family for an arbitrary cell -/

/-- **The cell-independent admissibility constraints**: `AdmissibleCell123` without the field
`zeta_lagW3`. -/
structure ThetaData.AdmissibleCore (J : ThetaData K) (T : Finset (Fin 4))
    (A2Q A2R : Finset (Vertex 4)) : Prop where
  alpha_ne : J.α ≠ 0
  pi_bot : J.π bot4V = J.α
  pi_top : J.π top4V = 0
  zeta_bot : J.ζ bot4V = 0
  zeta_top : J.ζ top4V = J.α
  pi_singV : ∀ q : Fin 4, J.π (singV q) ≠ 0 ↔ q ∈ T
  pi_w2 : ∀ w : Vertex 4, Cube.weight w = 2 → (J.π w ≠ 0 ↔ vertexComplement w ∈ A2Q)
  pi_lagW3 : ∀ q : Fin 4, J.π (lagW3 q) = 0
  zeta_singV : ∀ q : Fin 4, J.ζ (singV q) = 0
  zeta_w2 : ∀ w : Vertex 4, Cube.weight w = 2 → (J.ζ w ≠ 0 ↔ w ∈ A2R)
  sum_pi_singV : ∑ q, J.π (singV q) ≠ 0
  sum_zeta_lagW3 : ∑ q, J.ζ (lagW3 q) ≠ 0
  R2_homog : J.R2.IsHomogeneous 2
  R2_multiAffine : ∀ v, J.R2.degreeOf v ≤ 1
  drPoly_ne : J.drPoly ≠ 0
  drPoly_bot : J.drPoly.degreeOf bot4V = 0
  drPoly_top : J.drPoly.degreeOf top4V = 0
  drPoly_pureW1 : layerRestrict 1 J.drPoly = 0
  drPoly_pureW3 : layerRestrict 3 J.drPoly = 0
  drPoly_layer : ∀ j : Fin 3,
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = j.val + 1), pderiv v J.drPoly = 0

/-- **Admissible Theta data for the cell `S`** (the `W₃` support of `ζ`), with `π`-support data `T`,
`A2Q` and `ζ`-support data `A2R`. For `S = {1,2,3}` this is `AdmissibleCell123`
(`AdmissibleCell123.toAdmissibleCell`). Cell `03A0` of the census is `S = {0,3}`, `A2R = ∅`. -/
structure ThetaData.AdmissibleCell (J : ThetaData K) (S T : Finset (Fin 4))
    (A2Q A2R : Finset (Vertex 4)) : Prop extends J.AdmissibleCore T A2Q A2R where
  zeta_lagW3 : ∀ q : Fin 4, J.ζ (lagW3 q) ≠ 0 ↔ q ∈ S

theorem ThetaData.AdmissibleCell123.toAdmissibleCell {J : ThetaData K} {T : Finset (Fin 4)}
    {A2Q A2R : Finset (Vertex 4)} (hJ : J.AdmissibleCell123 T A2Q A2R) :
    J.AdmissibleCell {1, 2, 3} T A2Q A2R :=
  { alpha_ne := hJ.alpha_ne, pi_bot := hJ.pi_bot, pi_top := hJ.pi_top, zeta_bot := hJ.zeta_bot,
    zeta_top := hJ.zeta_top, pi_singV := hJ.pi_singV, pi_w2 := hJ.pi_w2,
    pi_lagW3 := hJ.pi_lagW3, zeta_singV := hJ.zeta_singV, zeta_w2 := hJ.zeta_w2,
    sum_pi_singV := hJ.sum_pi_singV, sum_zeta_lagW3 := hJ.sum_zeta_lagW3,
    R2_homog := hJ.R2_homog, R2_multiAffine := hJ.R2_multiAffine, drPoly_ne := hJ.drPoly_ne,
    drPoly_bot := hJ.drPoly_bot, drPoly_top := hJ.drPoly_top,
    drPoly_pureW1 := hJ.drPoly_pureW1, drPoly_pureW3 := hJ.drPoly_pureW3,
    drPoly_layer := hJ.drPoly_layer,
    zeta_lagW3 := fun q ↦ (hJ.zeta_lagW3 q).trans (by revert q; decide) }

theorem thetaDataOf_admissibleCell [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S)
    (hr : globalMinOrderBT (dpvCandR h) = 2) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0)
    (hAx' : eval (x ∘ swapMid) (allDegA Q) ≠ 0)
    (hGR : ∀ v, clearedGradX (complementPoly Q) v ≠ 0 →
      eval x (clearedGradX (complementPoly Q) v) ≠ 0)
    (hGQ : ∀ v, clearedGradX Q v ≠ 0 → eval (x ∘ swapMid) (clearedGradX Q v) ≠ 0)
    (hWR : eval (midTriple x) (wronskian2 (complementPoly Q)) ≠ 0)
    (hWQ : eval (midTriple x ∘ Fin.rev) (wronskian2 Q) ≠ 0)
    (hDx : homogPartBT 2 (shiftPolyBT (midProf (midTriple x))
      (botTopDisc (complementPoly Q))) ≠ 0) :
    (thetaDataOf (complementPoly Q) x).AdmissibleCell S (dpvT Q) (dpvA2Q Q) (dpvA2R Q) := by
  have h' : DoublePoleVanishData (complementPoly Q) := doublePoleVanishData_complementPoly h
  have hr2 : 2 ≤ globalMinOrderBT (dpvCandR h) := hr.ge
  have hr2' : 2 ≤ globalMinOrderBT (dpvCandR h') := by
    rw [globalMinOrderBT_complementPoly (dpvCandR h) (dpvCandR h')]; exact hr2
  have hMAQ : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hMAR : IsMultiAffine (complementPoly Q) := (dpvCandR h).multiAffine
  have hαR : allDegAlpha (complementPoly Q) ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hΔR : allDegDisc (complementPoly Q) = 0 := allDegDisc_rev_aw3 h.hΔ
  have hmid' : midTriple (x ∘ swapMid) = midTriple x ∘ Fin.rev := midTriple_comp_swapMid x
  have hGRiff : ∀ v, eval x (clearedGradX (complementPoly Q) v) ≠ 0 ↔
      clearedGradX (complementPoly Q) v ≠ 0 := fun v ↦
    ⟨fun h0 hc ↦ h0 (by rw [hc, map_zero]), hGR v⟩
  have hGQiff : ∀ v, eval (x ∘ swapMid) (clearedGradX Q v) ≠ 0 ↔ clearedGradX Q v ≠ 0 :=
    fun v ↦ ⟨fun h0 hc ↦ h0 (by rw [hc, map_zero]), hGQ v⟩
  have hαQx' : eval (midTriple (x ∘ swapMid)) (allDegAlpha Q) ≠ 0 := by
    rw [hmid', ← eval_rename, ← allDegAlpha_complementPoly]
    exact hαx
  have hαx' : eval (midTriple (x ∘ swapMid))
      (allDegAlpha (complementPoly (complementPoly Q))) ≠ 0 := by
    rw [complementPoly_involutive]; exact hαQx'
  have hAx'' : eval (x ∘ swapMid) (allDegA (complementPoly (complementPoly Q))) ≠ 0 := by
    rw [complementPoly_involutive]; exact hAx'
  have hπζ : ∀ v, v ≠ bot4V → (thetaDataOf (complementPoly Q) x).π v =
      (thetaDataOf Q (x ∘ swapMid)).ζ (vertexComplement v) :=
    fun v hv ↦ thetaDataOf_pi_eq_zeta_complementPoly hMAQ x (x ∘ swapMid) hmid' hv
  have hζQ : ∀ w, (thetaDataOf Q (x ∘ swapMid)).ζ w ≠ 0 ↔
      eval (x ∘ swapMid) (clearedGradX Q w) ≠ 0 := fun w ↦ by
    have := thetaDataOf_zeta_ne_zero_iff h' hr2' hαx' hAx'' w
    rwa [complementPoly_involutive] at this
  have hζQ1 : ∀ q, (thetaDataOf Q (x ∘ swapMid)).ζ (singV q) = 0 := fun q ↦ by
    have := thetaDataOf_zeta_singV h' hr2' hαx' hAx'' q
    rwa [complementPoly_involutive] at this
  have hsumQ : ∑ q, (thetaDataOf Q (x ∘ swapMid)).ζ (lagW3 q) =
      eval (midTriple (x ∘ swapMid)) (wronskian2 Q) /
        eval (midTriple (x ∘ swapMid)) (allDegAlpha Q) := by
    have := thetaDataOf_sum_zeta_lagW3 h' hr2' hαx' hAx''
    rwa [complementPoly_involutive] at this
  have hDr := drPoly_thetaDataOf h hr2 hαx
  have hw2 : ∀ w : Vertex 4, Cube.weight w = 2 →
      w ≠ bot4V ∧ Cube.weight (vertexComplement w) = 2 := by decide
  have hs1 : ∀ q : Fin 4, singV q ≠ bot4V := by decide
  have hs3 : ∀ q : Fin 4, lagW3 q ≠ bot4V := by decide
  exact
    { alpha_ne := by rw [thetaDataOf_alpha hMAR]; exact hαx
      pi_bot := thetaDataOf_pi_bot _ _
      pi_top := thetaDataOf_pi_top hMAR x
      zeta_bot := thetaDataOf_zeta_bot hMAR x
      zeta_top := thetaDataOf_zeta_top _ _
      pi_singV := fun q ↦ by
        rw [hπζ _ (hs1 q), vertexComplement_singV, hζQ, hGQiff, mem_dpvT]
      pi_w2 := fun w hw ↦ by
        rw [hπζ _ (hw2 w hw).1, hζQ, hGQiff, mem_dpvA2Q, and_iff_right (hw2 w hw).2]
      pi_lagW3 := fun q ↦ by
        rw [hπζ _ (hs3 q), vertexComplement_lagW3, hζQ1]
      zeta_singV := thetaDataOf_zeta_singV h hr2 hαx hAx
      zeta_w2 := fun w hw ↦ by
        rw [thetaDataOf_zeta_ne_zero_iff h hr2 hαx hAx, hGRiff, dpvA2R, mem_dpvA2Q,
          and_iff_right hw]
      zeta_lagW3 := fun q ↦ by
        rw [thetaDataOf_zeta_ne_zero_iff h hr2 hαx hAx, hGRiff, hT q]
      sum_pi_singV := by
        rw [Finset.sum_congr rfl fun q _ ↦ hπζ (singV q) (hs1 q)]
        simp only [vertexComplement_singV]
        rw [hsumQ, hmid']
        exact div_ne_zero hWQ (hmid' ▸ hαQx')
      sum_zeta_lagW3 := by
        rw [thetaDataOf_sum_zeta_lagW3 h hr2 hαx hAx]
        exact div_ne_zero hWR hαx
      R2_homog := homogPartBT_isHomogeneous 2 _
      R2_multiAffine := fun v ↦ (degreeOf_homogPartBT_le 2 v _).trans
        ((IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.degreeOf_shiftPolyBT_le _ v _).trans
          (hMAR v))
      drPoly_ne := by rw [hDr]; exact hDx
      drPoly_bot := by
        rw [hDr]
        exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le 2 bot4V _).trans_eq
          (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMAR).1))
      drPoly_top := by
        rw [hDr]
        exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le 2 top4V _).trans_eq
          (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMAR).2))
      drPoly_pureW1 := by
        rw [hDr]; exact pureW1_homogPartBT_eq_zero_of_doublePoleVanishData h (midTriple x) 2
      drPoly_pureW3 := by
        rw [hDr]; exact pureW3_homogPartBT_eq_zero_of_doublePoleVanishData h (midTriple x) 2
      drPoly_layer := fun j ↦ by
        rw [hDr]
        have := homogPartBT_globalMinOrder_layer_deriv_zero (dpvCandR h) hαR hΔR j (midTriple x)
        rwa [hr] at this }

/-- **Admissibility of the extracted data at generic `x`.** For a `DoublePoleVanishData`
polynomial `Q` in the cell `S` at `r = 2`, there is a nonzero polynomial `F` such that at
every `x` with `F(x) ≠ 0` the tangent-cone data `thetaDataOf R x` are admissible, with `T`, `A2Q`,
`A2R` the gradient supports of `Q` and `R`. -/
theorem exists_generic_thetaDataOf_admissibleCell [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S)
    (hr : globalMinOrderBT (dpvCandR h) = 2) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).AdmissibleCell S (dpvT Q) (dpvA2Q Q) (dpvA2R Q) := by
  classical
  have h' : DoublePoleVanishData (complementPoly Q) := doublePoleVanishData_complementPoly h
  have hαR : allDegAlpha (complementPoly Q) ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hAR : allDegA (complementPoly Q) ≠ 0 := dpv_allDegA_ne_zero h
  have hAQ : allDegA Q ≠ 0 := by
    have := dpv_allDegA_ne_zero h'; rwa [complementPoly_involutive] at this
  obtain ⟨D, hD, hDm⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder (dpvCandR h)
  have hsucc : Function.Injective (Fin.succ : Fin 3 → Fin 4) := Fin.succ_injective _
  set GR := ∏ v ∈ Finset.univ.filter (fun v ↦ clearedGradX (complementPoly Q) v ≠ 0),
    clearedGradX (complementPoly Q) v with hGRdef
  set GQ := ∏ v ∈ Finset.univ.filter (fun v ↦ clearedGradX Q v ≠ 0),
    rename swapMid (clearedGradX Q v) with hGQdef
  have hGR0 : GR ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hGQ0 : GQ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv ↦
    rename_ne_zero_of_injective_ta swapMid_injective (Finset.mem_filter.mp hv).2
  refine ⟨rename Fin.succ (allDegAlpha (complementPoly Q)) * allDegA (complementPoly Q) *
      rename swapMid (allDegA Q) * GR * GQ *
      rename Fin.succ (wronskian2 (complementPoly Q)) *
      rename Fin.succ (rename Fin.rev (wronskian2 Q)) * rename Fin.succ D, ?_, fun x hx ↦ ?_⟩
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (rename_ne_zero_of_injective_ta hsucc hαR) hAR)
      (rename_ne_zero_of_injective_ta swapMid_injective hAQ)) hGR0) hGQ0)
      (rename_ne_zero_of_injective_ta hsucc h.hW2R))
      (rename_ne_zero_of_injective_ta hsucc
        (rename_ne_zero_of_injective_ta Fin.rev_injective h.hW2Q)))
      (rename_ne_zero_of_injective_ta hsucc hD)
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hx, hDx⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hx, hWQ⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hx, hWR⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hx, hGQx⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hx, hGRx⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hx, hAx'⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hαx, hAx⟩ := hx
  rw [eval_rename, hmx] at hαx hWR hDx
  rw [eval_rename, eval_rename, hmx] at hWQ
  rw [eval_rename] at hAx'
  rw [hGRdef, map_prod] at hGRx
  rw [hGQdef, map_prod] at hGQx
  refine thetaDataOf_admissibleCell h hT hr hαx hAx hAx'
    (fun v hv ↦ Finset.prod_ne_zero_iff.mp hGRx v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
    (fun v hv ↦ by
      have := Finset.prod_ne_zero_iff.mp hGQx v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      rwa [eval_rename] at this)
    hWR hWQ ?_
  have := hDm (midTriple x) hDx
  rwa [hr] at this

/-! ### Derived constraints -/

/-! ### Part 2: Lemma O_c, the entries at a point with two-point middle directions -/

/-- The vector `A e_{s₀} + E e_{l_r}` on `Vertex 4`. -/
def zTwo (A E : K) (r : Fin 4) : Vertex 4 → K := fun v ↦
  (if v = singV 0 then A else 0) + (if v = lagW3 r then E else 0)

theorem sum_mul_zTwo (f : Vertex 4 → K) (A E : K) (r : Fin 4) :
    ∑ v, f v * zTwo A E r v = f (singV 0) * A + f (lagW3 r) * E := by
  simp [zTwo, mul_add, Finset.sum_add_distrib]

theorem sum_zTwo_mul (f : Vertex 4 → K) (A E : K) (r : Fin 4) :
    ∑ v, zTwo A E r v * f v = A * f (singV 0) + E * f (lagW3 r) := by
  rw [Finset.sum_congr rfl fun v _ ↦ mul_comm _ _, sum_mul_zTwo]
  ring

theorem linFormT_zTwo (c : Vertex 4 → K) (A E : K) (r : Fin 4) :
    linFormT c (zTwo A E r) = c (singV 0) * A + c (lagW3 r) * E :=
  sum_mul_zTwo c A E r

/-- The derivative of a quadric at a two-point vector. -/
theorem eval_pderiv_zTwo {F : MvPolynomial (Vertex 4) K} (hF : F.IsHomogeneous 2) (u : Vertex 4)
    (A E : K) (r : Fin 4) :
    eval (zTwo A E r) (pderiv u F) =
      F.coeff (Finsupp.single (singV 0) 1 + Finsupp.single u 1) *
          (((Finsupp.single (singV 0) 1 u : ℕ) : K) + 1) * A +
        F.coeff (Finsupp.single (lagW3 r) 1 + Finsupp.single u 1) *
          (((Finsupp.single (lagW3 r) 1 u : ℕ) : K) + 1) * E := by
  rw [eval_of_isHomogeneous_one hF.pderiv, sum_mul_zTwo]
  simp only [coeff_pderiv]

/-- A coefficient of a polynomial without a layer-`k` part vanishes on two layer-`k` variables. -/
theorem coeff_eq_zero_of_layerRestrict {D : MvPolynomial (Vertex 4) K} {k : ℕ}
    (hD : layerRestrict k D = 0) {u u' : Vertex 4} (hu : Cube.weight u = k)
    (hu' : Cube.weight u' = k) :
    D.coeff (Finsupp.single u 1 + Finsupp.single u' 1) = 0 := by
  have h := coeff_layerRestrict k D (Finsupp.single u 1 + Finsupp.single u' 1)
  have hsupp : ∀ v ∈ (Finsupp.single u 1 + Finsupp.single u' 1).support, Cube.weight v = k := by
    intro v hv
    rcases Finset.mem_union.1 (Finsupp.support_add hv) with h1 | h1
    · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h1
      by_contra hne
      exact h1 (ite_eq_right_iff.2 fun h ↦ absurd (h ▸ hu) hne)
    · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h1
      by_contra hne
      exact h1 (ite_eq_right_iff.2 fun h ↦ absurd (h ▸ hu') hne)
  rw [hD, ite_eq_left hsupp] at h
  simpa using h.symm

theorem weight_singV (q : Fin 4) : Cube.weight (singV q) = 1 := by revert q; decide

theorem lagW3_ne_singV : ∀ (r q : Fin 4), lagW3 r ≠ singV q := by decide

theorem singV_ne_lagW3 : ∀ (q r : Fin 4), singV q ≠ lagW3 r := by decide

namespace ThetaData

variable (J : ThetaData K) {T : Finset (Fin 4)} {A2Q A2R : Finset (Vertex 4)}

theorem drPoly_isHomogeneous_core (hJ : J.AdmissibleCore T A2Q A2R) :
    J.drPoly.IsHomogeneous 2 :=
  (hJ.R2_homog.C_mul J.α).sub ((linPolyT_isHomogeneous J.π).mul (linPolyT_isHomogeneous J.ζ))

theorem eval_pderiv_singV_zTwo (hJ : J.AdmissibleCore T A2Q A2R) (q : Fin 4) (A E : K)
    (r : Fin 4) :
    eval (zTwo A E r) (pderiv (singV q) J.drPoly) = E * J.drC q r := by
  rw [eval_pderiv_zTwo (J.drPoly_isHomogeneous_core hJ),
    coeff_eq_zero_of_layerRestrict hJ.drPoly_pureW1 (weight_singV 0) (weight_singV q),
    Finsupp.single_eq_of_ne (lagW3_ne_singV r q).symm, add_comm (Finsupp.single (lagW3 r) 1)]
  simp only [drC, Nat.cast_zero, zero_add, mul_one, zero_mul]
  ring

theorem eval_pderiv_lagW3_zTwo (hJ : J.AdmissibleCore T A2Q A2R) (r' : Fin 4) (A E : K)
    (r : Fin 4) :
    eval (zTwo A E r) (pderiv (lagW3 r') J.drPoly) = A * J.drC 0 r' := by
  rw [eval_pderiv_zTwo (J.drPoly_isHomogeneous_core hJ),
    coeff_eq_zero_of_layerRestrict hJ.drPoly_pureW3 (weight_lagW3 r) (weight_lagW3 r'),
    Finsupp.single_eq_of_ne (singV_ne_lagW3 0 r').symm]
  simp only [drC, Nat.cast_zero, zero_add, mul_one, zero_mul]
  ring

theorem eval_drPoly_zTwo [CharZero K] (hJ : J.AdmissibleCore T A2Q A2R) (A E : K) (r : Fin 4) :
    eval (zTwo A E r) J.drPoly = A * E * J.drC 0 r := by
  have heul := congrArg (MvPolynomial.eval (zTwo A E r))
    (J.drPoly_isHomogeneous_core hJ).sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, Nat.cast_ofNat, map_ofNat] at heul
  rw [sum_zTwo_mul (fun v ↦ eval (zTwo A E r) (pderiv v J.drPoly)),
    J.eval_pderiv_singV_zTwo hJ, J.eval_pderiv_lagW3_zTwo hJ] at heul
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  linear_combination -heul

/-- **The entries in a coordinate containing `s` vanish** (any source point). -/
theorem thetaJac_zero (y : PoleSrc → K) (s : Fin 5) {M : Vertex 5} (hM : M s = true) :
    eval y (J.thetaJac s (some M)) = 0 := by
  rw [thetaJac_eq, map_mul, map_sub, map_mul, map_mul, eval_pderiv_wP, eval_pderiv_nP]
  simp only [eval_pderiv_zP]
  rw [sum_ind_eq_zero _ s hM, sum_ind_eq_zero _ s hM]
  ring

/-- **Lemma O, general form** (at `t = 1`): with `W = w_s`, `z = z_s`,
`α · denP² ∂Θ_s/∂η_{ins(s,0,u)} = −denP'_s² (W² ζ_u + W ∂_u Dr(z) − π_u Dr(z))`. -/
theorem alpha_mul_thetaJac (y : PoleSrc → K) (hy : y none = 1) (s : Fin 5) {u : Vertex 4}
    (hu : ¬(u = bot4V ∨ u = top4V)) :
    J.α * eval y (J.thetaJac s (some (Fin.insertNth s false u))) =
      -(eval y (J.denP' s)) ^ 2 * ((eval y (J.wP s)) ^ 2 * J.ζ u +
        eval y (J.wP s) * eval (midDir (srcEta y) s) (pderiv u J.drPoly) -
        J.π u * eval (midDir (srcEta y) s) J.drPoly) := by
  rw [thetaJac_eq, map_mul, map_sub, map_mul, map_mul, eval_pderiv_wP, eval_pderiv_nP]
  simp only [eval_pderiv_zP]
  rw [sum_ind_eq_self _ s hu, sum_ind_eq_self _ s hu, map_neg, map_pow, eval_pderiv_drPoly,
    ThetaData.eval_drPoly, J.eval_nP, J.eval_wP, ThetaData.w, hy]
  ring

theorem eval_wP_zTwo (hJ : J.AdmissibleCore T A2Q A2R) (y : PoleSrc → K) (hy : y none = 1)
    (s : Fin 5) {A E : K} {r : Fin 4} (hz : midDir (srcEta y) s = zTwo A E r) :
    eval y (J.wP s) = J.α + A * J.π (singV 0) := by
  rw [J.eval_wP, ThetaData.w, hy, hz, linFormT_zTwo, hJ.pi_lagW3]
  ring

/-- **Lemma O_c, singleton entries.** -/
theorem alpha_mul_thetaJac_sing [CharZero K] (hJ : J.AdmissibleCore T A2Q A2R)
    (y : PoleSrc → K) (hy : y none = 1) {s : Fin 5} {A E : K} {r : Fin 4}
    (hz : midDir (srcEta y) s = zTwo A E r) (q : Fin 4) :
    J.α * eval y (J.thetaJac s (some (Fin.insertNth s false (singV q)))) =
      -(eval y (J.denP' s)) ^ 2 * ((J.α + A * J.π (singV 0)) * (E * J.drC q r) -
        J.π (singV q) * (A * E * J.drC 0 r)) := by
  rw [J.alpha_mul_thetaJac y hy s (by revert q; decide), J.eval_wP_zTwo hJ y hy s hz, hz,
    J.eval_pderiv_singV_zTwo hJ, J.eval_drPoly_zTwo hJ, hJ.zeta_singV]
  ring

/-- **Lemma O_c, edge entries.** -/
theorem alpha_mul_thetaJac_edge [CharZero K] (hJ : J.AdmissibleCore T A2Q A2R)
    (y : PoleSrc → K) (hy : y none = 1) {s : Fin 5} {A E : K} {r : Fin 4}
    (hz : midDir (srcEta y) s = zTwo A E r) (r' : Fin 4) :
    J.α * eval y (J.thetaJac s (some (Fin.insertNth s false (lagW3 r')))) =
      -(eval y (J.denP' s)) ^ 2 * ((J.α + A * J.π (singV 0)) ^ 2 * J.ζ (lagW3 r') +
        (J.α + A * J.π (singV 0)) * (A * J.drC 0 r')) := by
  rw [J.alpha_mul_thetaJac y hy s (by revert r'; decide), J.eval_wP_zTwo hJ y hy s hz, hz,
    J.eval_pderiv_lagW3_zTwo hJ, J.eval_drPoly_zTwo hJ, hJ.pi_lagW3]
  ring

end ThetaData

/-! #### The point `η_c` -/

/-- The values of `η_c` as natural numbers: `η_{0} = 2`, `η_{[5]∖{0,1}} = 1`,
`η_{[5]∖{2,3}} = 2`, all other coordinates `0`. -/
def yNatC (M : Vertex 5) : ℕ :=
  if M = sing5 0 then 2 else if M = edge5 0 1 then 1 else if M = edge5 2 3 then 2 else 0

/-- **The universal certificate point `η_c`**: `t = 1`, `η_{0} = 2`, `η_{[5]∖{0,1}} = 1`,
`η_{[5]∖{2,3}} = 2`, all other coordinates `0`. -/
def ystarC : PoleSrc → K
  | none => 1
  | some M => (yNatC M : K)

/-- `zTwo` with natural-number entries. -/
def zTwoN (A E : ℕ) (r : Fin 4) (v : Vertex 4) : ℕ :=
  (if v = singV 0 then A else 0) + (if v = lagW3 r then E else 0)

theorem midDir_ystarC_of {s : Fin 5} {A E : ℕ} {r : Fin 4}
    (ht : ∀ v : Vertex 4,
      (if v = bot4V ∨ v = top4V then 0 else yNatC (Fin.insertNth s false v)) = zTwoN A E r v) :
    midDir (srcEta (ystarC (K := K))) s = zTwo (A : K) (E : K) r := by
  funext v
  have h := congrArg (Nat.cast : ℕ → K) (ht v)
  unfold midDir srcEta ystarC
  rw [apply_ite (fun n : ℕ ↦ (n : K)), Nat.cast_zero] at h
  rw [h, zTwoN, zTwo, Nat.cast_add, apply_ite (fun n : ℕ ↦ (n : K)),
    apply_ite (fun n : ℕ ↦ (n : K)), Nat.cast_zero]

theorem midDir_starC0 : midDir (srcEta (ystarC (K := K))) 0 = zTwo 0 1 0 := by
  simpa using midDir_ystarC_of (K := K) (s := 0) (A := 0) (E := 1) (r := 0) (by decide)

theorem midDir_starC1 : midDir (srcEta (ystarC (K := K))) 1 = zTwo 2 1 0 := by
  simpa using midDir_ystarC_of (K := K) (s := 1) (A := 2) (E := 1) (r := 0) (by decide)

theorem midDir_starC2 : midDir (srcEta (ystarC (K := K))) 2 = zTwo 2 2 2 := by
  simpa using midDir_ystarC_of (K := K) (s := 2) (A := 2) (E := 2) (r := 2) (by decide)

theorem midDir_starC3 : midDir (srcEta (ystarC (K := K))) 3 = zTwo 2 2 2 := by
  simpa using midDir_ystarC_of (K := K) (s := 3) (A := 2) (E := 2) (r := 2) (by decide)

theorem midDir_starC4 : midDir (srcEta (ystarC (K := K))) 4 = zTwo 2 0 0 := by
  simpa using midDir_ystarC_of (K := K) (s := 4) (A := 2) (E := 0) (r := 0) (by decide)

theorem ystarC_none : ystarC (K := K) none = 1 := rfl


/-! ### Part 3: the elimination (a statement about `15` linear equations over a field) -/

/-- **The kernel certificate at `η_c`, as linear algebra.** The equations are the rows of `bMat`
at `η_c` in the normalization `S(s, M) = α w_s² ∂Θ_s/∂η_M` (`p₀` eliminated through
`w = α + 2 p₀`), the unknowns are `denP'_s² · b^i_s`. The elimination uses the pivots `w Z1`,
`w Z2`, `w Z3`, `α D00`, `F30`, `w`, the `3 × 3` block `(b12, b13, b20)` with determinant
`2 α X`, `F32`, the `4 × 4` block `(b40, b41, b42, b34)` with determinant `−4 α² D00 F22 Q2w`,
and `w Z1`, `w Z2` (the roadmap of `elim-common-S123.txt`, reordered). -/
theorem univ_ker_alg {K : Type*} [Field K] [CharZero K]
    (a w p1 p2 p3 z1 z2 z3 D00 D01 D02 D03 D10 D12 D20 D22 D30 D32
      b12 b13 b14 b20 b21 b23 b24 b30 b31 b32 b34 b40 b41 b42 b43 : K)
    (e0 : (-w*(2*D01 + w*z1)) * b12 + (w*(2*D01 + w*z1)) * b21 = 0)
    (e1 : (-w*(2*D01 + w*z1)) * b13 + (w*(2*D02 + w*z2)) * b31 = 0)
    (e2 : (-w*(2*D01 + w*z1)) * b14 + (w*(2*D03 + w*z3)) * b41 = 0)
    (e3 : (-w*(2*D02 + w*z2)) * b23 + (w*(2*D02 + w*z2)) * b32 = 0)
    (e4 : (-w*(2*D02 + w*z2)) * b24 + (w*(2*D03 + w*z3)) * b42 = 0)
    (e5 : (-w*(2*D03 + w*z3)) * b34 + (w*(2*D03 + w*z3)) * b43 = 0)
    (e6 : (2*(2*D02*p3 - D32*w)) * b12 + (2*(2*D02*p3 - D32*w)) * b13 + (D30*a) * b20 + (-2*D00*p3 + D30*w) * b21 + (-2*(2*D02*p3 - D32*w)) * b23 = 0)
    (e7 : (2*(2*D02*p3 - D32*w)) * b12 + (2*(2*D02*p3 - D32*w)) * b13 + (D30*a) * b30 + (-2*D00*p3 + D30*w) * b31 + (-2*(2*D02*p3 - D32*w)) * b32 = 0)
    (e8 : (2*(2*D02*p2 - D22*w)) * b12 + (D20*a) * b20 + (-2*D00*p2 + D20*w) * b21 = 0)
    (e9 : (2*(2*D02*p2 - D22*w)) * b12 + (D20*a) * b40 + (-2*D00*p2 + D20*w) * b41 + (-2*(2*D02*p2 - D22*w)) * b42 = 0)
    (e10 : (2*(2*D02*p2 - D22*w)) * b13 + (D10*a) * b30 + (-2*D00*p1 + D10*w) * b31 = 0)
    (e11 : (2*(2*D02*p2 - D22*w)) * b13 + (D10*a) * b40 + (-2*D00*p1 + D10*w) * b41 + (-2*(2*D02*p2 - D22*w)) * b43 = 0)
    (e12 : (-D00*a) * b20 + (2*(2*D02*p1 - D12*w)) * b23 + (D00*a) * b30 + (-2*(2*D02*p1 - D12*w)) * b32 = 0)
    (e13 : (-D00*a) * b20 + (2*(2*D02*p1 - D12*w)) * b23 + (D00*a) * b40 + (-2*(2*D02*p1 - D12*w)) * b42 + (-2*(2*D02*p1 - D12*w)) * b43 = 0)
    (e14 : (-2*D02*a) * b12 + (-2*D02*a) * b13 + (D00*a) * b41 + (2*D02*a) * b42 + (2*D02*a) * b43 = 0)
    (ha : a ≠ 0) (hw : w ≠ 0) (hZ1 : 2*D01 + w*z1 ≠ 0) (hZ2 : 2*D02 + w*z2 ≠ 0)
    (hZ3 : 2*D03 + w*z3 ≠ 0) (h00 : D00 ≠ 0) (hF30 : -2*D00*p3 + D30*w ≠ 0) (hF32 : -2*D02*p3 + D32*w ≠ 0)
    (hF22 : -2*D02*p2 + D22*w ≠ 0)
    (hX : D00*(2*D01 + w*z1)*(-D10*p2 + D20*p1) + (-2*D02*p2 + D22*w)*(-D10*(2*D01 + w*z1) + D20*(2*D02 + w*z2)) ≠ 0)
    (hQ : -2*D02*p1*(D00 + D10 + D20) + w*(-D00*D22 + D02*D10 + D02*D20 + D10*D12 + D12*D20) ≠ 0) :
    b12 = 0 ∧ b13 = 0 ∧ b14 = 0 ∧ b20 = 0 ∧ b21 = 0 ∧ b23 = 0 ∧ b24 = 0 ∧ b30 = 0 ∧ b31 = 0 ∧ b32 = 0 ∧ b34 = 0 ∧ b40 = 0 ∧ b41 = 0 ∧ b42 = 0 ∧ b43 = 0 := by
  have c0 : ∀ {c t : K}, c ≠ 0 → c * t = 0 → t = 0 := fun hc h ↦ (mul_eq_zero.1 h).resolve_left hc
  have k1 : -b12 + b21 = 0 := c0 (mul_ne_zero hw hZ1) (by
    linear_combination (1) * e0)
  have k2 : -b23 + b32 = 0 := c0 (mul_ne_zero hw hZ2) (by
    linear_combination (1) * e3)
  have k3 : -b34 + b43 = 0 := c0 (mul_ne_zero hw hZ3) (by
    linear_combination (1) * e5)
  have k4 : -b20 + b30 = 0 := c0 (mul_ne_zero ha h00) (by
    linear_combination (1) * e12 + (2*(2*D02*p1 - D12*w)) * k2)
  have k5 : -b12 + b31 = 0 := c0 hF30 (by
    linear_combination (-1) * e6 + (1) * e7 + (-D30*a) * k4 + (-2*D00*p3 + D30*w) * k1 + (2*(2*D02*p3 - D32*w)) * k2)
  have k6 : b12*(2*D02 + w*z2) - b13*(2*D01 + w*z1) = 0 := c0 hw (by
    linear_combination (1) * e1 + (-w*(2*D02 + w*z2)) * k5)
  have hb12 : b12 = 0 := c0 (mul_ne_zero (mul_ne_zero two_ne_zero ha) hX) (by
    linear_combination (D10*a*(2*D01 + w*z1)) * e8 + (D10*a*(2*D01 + w*z1)*(2*D00*p2 - D20*w)) * k1 + (-D20*a*(2*D01 + w*z1)) * e10 + (D10*D20*a^2*(2*D01 + w*z1)) * k4 + (-D20*a*(2*D01 + w*z1)*(2*D00*p1 - D10*w)) * k5 + (-2*D20*a*(2*D02*p2 - D22*w)) * k6)
  have hb13 : b13 = 0 := c0 (mul_ne_zero (mul_ne_zero two_ne_zero ha) hX) (by
    linear_combination (D10*a*(2*D02 + w*z2)) * e8 + (D10*a*(2*D02 + w*z2)*(2*D00*p2 - D20*w)) * k1 + (-D20*a*(2*D02 + w*z2)) * e10 + (D10*D20*a^2*(2*D02 + w*z2)) * k4 + (-D20*a*(2*D02 + w*z2)*(2*D00*p1 - D10*w)) * k5 + (-2*a*(-D00*D10*p2 + D00*D20*p1 + 2*D02*D10*p2 - D10*D22*w)) * k6)
  have hb20 : b20 = 0 := c0 (mul_ne_zero (mul_ne_zero two_ne_zero ha) hX) (by
    linear_combination (4*D00*D01*p1 + 2*D00*p1*w*z1 - 2*D01*D10*w - 8*D02^2*p2 + 4*D02*D22*w - 4*D02*p2*w*z2 - D10*w^2*z1 + 2*D22*w^2*z2) * e8 + ((2*D00*p2 - D20*w)*(4*D00*D01*p1 + 2*D00*p1*w*z1 - 2*D01*D10*w - 8*D02^2*p2 + 4*D02*D22*w - 4*D02*p2*w*z2 - D10*w^2*z1 + 2*D22*w^2*z2)) * k1 + (-(2*D01 + w*z1)*(2*D00*p2 - 4*D02*p2 - D20*w + 2*D22*w)) * e10 + (D10*a*(2*D01 + w*z1)*(2*D00*p2 - 4*D02*p2 - D20*w + 2*D22*w)) * k4 + (-(2*D01 + w*z1)*(2*D00*p1 - D10*w)*(2*D00*p2 - 4*D02*p2 - D20*w + 2*D22*w)) * k5 + (-2*(2*D02*p2 - D22*w)*(2*D00*p2 - 4*D02*p2 - D20*w + 2*D22*w)) * k6)
  have hb21 : b21 = 0 := by
    linear_combination (1) * k1 + (1) * hb12
  have hb31 : b31 = 0 := by
    linear_combination (1) * k5 + (1) * hb12
  have hb30 : b30 = 0 := by
    linear_combination (1) * k4 + (1) * hb20
  have hb23 : b23 = 0 := c0 (mul_ne_zero two_ne_zero hF32) (by
    linear_combination (1) * e6 + (-2*(2*D02*p3 - D32*w)) * hb12 + (-2*(2*D02*p3 - D32*w)) * hb13 + (-D30*a) * hb20 + (2*D00*p3 - D30*w) * hb21)
  have hb32 : b32 = 0 := by
    linear_combination (1) * k2 + (1) * hb23
  have hb40 : b40 = 0 := c0 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (pow_ne_zero 2 ha)) h00) hF22) hQ) (by
    linear_combination (4*D00*a*(2*D02*p1 - D12*w)*(2*D02*p2 - D22*w)) * e9 + (8*a*(2*D02*p1 - D12*w)*(2*D02*p2 - D22*w)*(2*D00*D02*p1 + D00*D22*w - D02*D10*w - D02*D20*w)) * hb12 + (4*D00*a*(2*D02*p1 - D12*w)*(2*D02*p2 - D22*w)) * e11 + (8*a*(2*D02*p1 - D12*w)*(2*D02*p2 - D22*w)*(2*D00*D02*p1 + D00*D22*w - D02*D10*w - D02*D20*w)) * hb13 + (4*a*(2*D02*p2 - D22*w)*(2*D00*D02*p1 + D00*D22*w - D02*D10*w - D02*D20*w)) * e13 + (4*D00*a^2*(2*D02*p2 - D22*w)*(2*D00*D02*p1 + D00*D22*w - D02*D10*w - D02*D20*w)) * hb20 + (-8*a*(2*D02*p1 - D12*w)*(2*D02*p2 - D22*w)*(2*D00*D02*p1 + D00*D22*w - D02*D10*w - D02*D20*w)) * hb23 + (4*(2*D02*p1 - D12*w)*(2*D02*p2 - D22*w)*(2*D00*p1 + 2*D00*p2 - D10*w - D20*w)) * e14)
  have hb41 : b41 = 0 := c0 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (pow_ne_zero 2 ha)) h00) hF22) hQ) (by
    linear_combination (-4*D00*D02*a^2*(2*D02*p2 - D22*w)) * e9 + (8*D02*a^2*(D10 + D20)*(2*D02*p1 - D12*w)*(2*D02*p2 - D22*w)) * hb12 + (-4*D00*D02*a^2*(2*D02*p2 - D22*w)) * e11 + (8*D02*a^2*(D10 + D20)*(2*D02*p1 - D12*w)*(2*D02*p2 - D22*w)) * hb13 + (4*D02*a^2*(D10 + D20)*(2*D02*p2 - D22*w)) * e13 + (4*D00*D02*a^3*(D10 + D20)*(2*D02*p2 - D22*w)) * hb20 + (-8*D02*a^2*(D10 + D20)*(2*D02*p1 - D12*w)*(2*D02*p2 - D22*w)) * hb23 + (4*a*(2*D02*p2 - D22*w)*(-2*D00*D02*p2 + D00*D22*w + 2*D02*D10*p1 + 2*D02*D20*p1 - D10*D12*w - D12*D20*w)) * e14)
  have hb42 : b42 = 0 := c0 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (pow_ne_zero 2 ha)) h00) hF22) hQ) (by
    linear_combination (-2*D00*a^2*(2*D00*D02*p1 - 2*D00*D02*p2 + D00*D22*w + 2*D02*D10*p1 - D02*D10*w - D10*D12*w)) * e9 + (4*D00*a^2*(4*D00*D02^2*p1*p2 - 2*D00*D02*D22*p1*w + 2*D00*D02*D22*p2*w - D00*D22^2*w^2 - 2*D02^2*D10*p2*w + 4*D02^2*D20*p1^2 - 2*D02^2*D20*p2*w - 2*D02*D10*D22*p1*w + D02*D10*D22*w^2 - 2*D02*D12*D20*p1*w + D02*D20*D22*w^2 + D10*D12*D22*w^2)) * hb12 + (2*D00*a^2*(2*D00*D02*p2 + 2*D02*D20*p1 - D02*D20*w - D12*D20*w)) * e11 + (4*D00*a^2*(2*D02*p1 - D12*w)*(-2*D02*D10*p2 + 2*D02*D20*p1 - 2*D02*D20*p2 + D20*D22*w)) * hb13 + (2*D00*a^2*(-2*D02*D10*p2 + 2*D02*D20*p1 - 2*D02*D20*p2 + D20*D22*w)) * e13 + (2*D00^2*a^3*(-2*D02*D10*p2 + 2*D02*D20*p1 - 2*D02*D20*p2 + D20*D22*w)) * hb20 + (-4*D00*a^2*(2*D02*p1 - D12*w)*(-2*D02*D10*p2 + 2*D02*D20*p1 - 2*D02*D20*p2 + D20*D22*w)) * hb23 + (2*D00*a*(4*D00*D02*p2^2 - 2*D00*D22*p2*w - 4*D02*D10*p1*p2 + 4*D02*D20*p1^2 - 2*D02*D20*p2*w + 2*D10*D12*p2*w - 2*D12*D20*p1*w + D20*D22*w^2)) * e14)
  have hb34 : b34 = 0 := c0 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (pow_ne_zero 2 ha)) h00) hF22) hQ) (by
    linear_combination (2*D00*a^2*(2*D00*D02*p1 + 2*D02*D10*p1 - D02*D10*w - D10*D12*w)) * e9 + (-4*D00*a^2*(2*D02*p1 - D12*w)*(2*D02*D20*p1 - D10*D22*w)) * hb12 + (-2*D00*a^2*(D00*D22*w + 2*D02*D20*p1 - D02*D20*w - D12*D20*w)) * e11 + (-4*D00*a^2*(-4*D00*D02^2*p1*p2 + 2*D00*D02*D22*p1*w - 2*D00*D02*D22*p2*w + D00*D22^2*w^2 - 4*D02^2*D10*p1*p2 + 2*D02^2*D10*p2*w + 4*D02^2*D20*p1^2 - 4*D02^2*D20*p1*p2 + 2*D02^2*D20*p2*w + 2*D02*D10*D12*p2*w - D02*D10*D22*w^2 - 2*D02*D12*D20*p1*w + 2*D02*D12*D20*p2*w + 2*D02*D20*D22*p1*w - D02*D20*D22*w^2 - D12*D20*D22*w^2)) * hb13 + (-4*D00*a^2*(2*D02*p2 - D22*w)*(2*D00*D02*p1 + D00*D22*w + 2*D02*D10*p1 - D02*D10*w + 2*D02*D20*p1 - D02*D20*w - D10*D12*w - D12*D20*w)) * k3 + (-2*D00*a^2*(2*D02*D20*p1 - D10*D22*w)) * e13 + (-2*D00^2*a^3*(2*D02*D20*p1 - D10*D22*w)) * hb20 + (4*D00*a^2*(2*D02*p1 - D12*w)*(2*D02*D20*p1 - D10*D22*w)) * hb23 + (-2*D00*a*(-4*D00*D02*p1*p2 + 2*D00*D22*p1*w - 4*D02*D10*p1*p2 + 2*D02*D10*p2*w + 4*D02*D20*p1^2 + 2*D10*D12*p2*w - D10*D22*w^2 - 2*D12*D20*p1*w)) * e14)
  have hb43 : b43 = 0 := by
    linear_combination (1) * k3 + (1) * hb34
  have hb14 : b14 = 0 := c0 (mul_ne_zero hw hZ1) (by
    linear_combination (-1) * e2 + (w*(2*D03 + w*z3)) * hb41)
  have hb24 : b24 = 0 := c0 (mul_ne_zero hw hZ2) (by
    linear_combination (-1) * e4 + (w*(2*D03 + w*z3)) * hb42)
  exact ⟨hb12, hb13, hb14, hb20, hb21, hb23, hb24, hb30, hb31, hb32, hb34, hb40, hb41, hb42, hb43⟩

/-! ### Part 4: the kernel of `bMat` at `η_c` -/

namespace ThetaData

variable (J : ThetaData K) {T : Finset (Fin 4)} {A2Q A2R : Finset (Vertex 4)}

/-- `w = α + 2 π(s₀)`: the value of `w_s` at `η_c` for `s ≥ 1`. -/
def wU : K := J.α + 2 * J.π (singV 0)

/-- `Z_r = ζ(l_r) w + 2 drC 0 r` (the edge pivot; `= 2 drC 0 r` when `r ∉ S`). -/
def ZU (r : Fin 4) : K := J.ζ (lagW3 r) * J.wU + 2 * J.drC 0 r

/-- `F_qr = drC q r · w − 2 drC 0 r · π(s_q)`. -/
def FU (q r : Fin 4) : K := J.drC q r * J.wU - 2 * J.drC 0 r * J.π (singV q)

/-- `Q2w = w Q2 − 2 π(s₁) D02 (D00 + D10 + D20)` (Theorem G's `Q2`, deformed). -/
def Q2wU : K :=
  J.wU * (J.drC 0 2 * J.drC 1 0 + J.drC 1 0 * J.drC 1 2 + J.drC 0 2 * J.drC 2 0 +
      J.drC 1 2 * J.drC 2 0 - J.drC 0 0 * J.drC 2 2) -
    2 * J.π (singV 1) * J.drC 0 2 * (J.drC 0 0 + J.drC 1 0 + J.drC 2 0)

/-- `X = F22 (D20 Z2 − D10 Z1) + D00 Z1 (D20 π(s₁) − D10 π(s₂))` (the CAS factor `X` is `−X/α²`). -/
def XU : K :=
  J.FU 2 2 * (J.drC 2 0 * J.ZU 2 - J.drC 1 0 * J.ZU 1) +
    J.drC 0 0 * J.ZU 1 * (J.drC 2 0 * J.π (singV 1) - J.drC 1 0 * J.π (singV 2))

/-- **The universal certificate polynomial** `gUniv = w D00 Z1 Z2 Z3 F32 F30 F22 Q2w X` (in the
`drC` scale). For a cell `S`, `Z_q = 2 drC 0 q` when `q ∉ S`. -/
def gUniv : K :=
  J.wU * J.drC 0 0 * J.ZU 1 * J.ZU 2 * J.ZU 3 * J.FU 3 2 * J.FU 3 0 * J.FU 2 2 * J.Q2wU * J.XU

theorem eval_wP_starC_ne (hJ : J.AdmissibleCore T A2Q A2R) (hw : J.wU ≠ 0) (s : Fin 5) :
    eval (ystarC (K := K)) (J.wP s) ≠ 0 := by
  have h0 := J.eval_wP_zTwo hJ ystarC rfl 0 midDir_starC0
  have h1 := J.eval_wP_zTwo hJ ystarC rfl 1 midDir_starC1
  have h2 := J.eval_wP_zTwo hJ ystarC rfl 2 midDir_starC2
  have h3 := J.eval_wP_zTwo hJ ystarC rfl 3 midDir_starC3
  have h4 := J.eval_wP_zTwo hJ ystarC rfl 4 midDir_starC4
  rw [zero_mul, add_zero] at h0
  rcases (by decide : ∀ s : Fin 5, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) s with
    rfl | rfl | rfl | rfl | rfl
  · rw [h0]; exact hJ.alpha_ne
  · rw [h1]; exact hw
  · rw [h2]; exact hw
  · rw [h3]; exact hw
  · rw [h4]; exact hw

theorem eval_denP'_starC_ne (hJ : J.AdmissibleCore T A2Q A2R) (hw : J.wU ≠ 0) (s : Fin 5) :
    eval (ystarC (K := K)) (J.denP' s) ≠ 0 := by
  rw [denP', map_prod]
  exact Finset.prod_ne_zero_iff.2 fun s' _ ↦ J.eval_wP_starC_ne hJ hw s'

/-- **The kernel of `bMat` at `η_c` is trivial** when `gUniv ≠ 0` (any cell: no `zeta_lagW3`
field is used). -/
theorem bMat_starC_ker [CharZero K] (hJ : J.AdmissibleCore T A2Q A2R) (hg : J.gUniv ≠ 0)
    (x : Fin 15 → K) (hx : Matrix.mulVec (J.bMat.map (eval ystarC)) x = 0) : x = 0 := by
  have hα := hJ.alpha_ne
  have hg' := hg
  simp only [gUniv, mul_ne_zero_iff] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, h00⟩, hZ1⟩, hZ2⟩, hZ3⟩, hF32⟩, hF30⟩, hF22⟩, hQ⟩, hX⟩ := hg'
  set b : Fin 5 → Fin 5 → K := fun f s ↦ ∑ c, if colF c = f ∧ colS c = s then x c else 0 with hbdef
  have hxb : ∀ c, x c = b (colF c) (colS c) := by
    intro c
    simp only [hbdef]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact absurd (col_unique _ _ h1 h2) hne
    · simp
  have hb10 : b 1 0 = 0 := Finset.sum_eq_zero fun c _ ↦ by
    rw [ite_eq_right_iff]; exact fun h ↦ absurd h (no_col_10 c)
  have hbd : ∀ i, b i i = 0 := fun i ↦ Finset.sum_eq_zero fun c _ ↦ by
    rw [ite_eq_right_iff]; exact fun h ↦ absurd h (no_col_diag c i)
  have hx' : ∀ c, x c = b (colF c) (colS c) - (if colS c = 0 then b 1 0 else 0) := by
    intro c
    rw [hb10, ite_self, sub_zero]
    exact hxb c
  have hrow : ∀ r : Fin 15, ∑ s, b (rowI r) s * eval ystarC (J.thetaJac s (some (rowM r))) =
      ∑ s, b (rowJ r) s * eval ystarC (J.thetaJac s (some (rowM r))) := by
    intro r
    obtain ⟨-, -, hi, hj⟩ := rowData_spec r
    have h := congrFun hx r
    have hsum : ∀ c, (J.bMat.map (eval ystarC)) r c * x c =
        indK (colF c) (rowI r) * eval ystarC (J.thetaJac (colS c) (some (rowM r))) *
            (b (colF c) (colS c) - if colS c = 0 then b 1 0 else 0) -
          indK (colF c) (rowJ r) * eval ystarC (J.thetaJac (colS c) (some (rowM r))) *
            (b (colF c) (colS c) - if colS c = 0 then b 1 0 else 0) := by
      intro c
      rw [← hx' c]
      simp only [Matrix.map_apply, bMat, map_mul, eval_C]
      ring
    simp only [Matrix.mulVec, dotProduct, hsum, Finset.sum_sub_distrib, Pi.zero_apply] at h
    rw [sum_col (fun s ↦ eval ystarC (J.thetaJac s (some (rowM r)))) b hbd _ hi,
      sum_col (fun s ↦ eval ystarC (J.thetaJac s (some (rowM r)))) b hbd _ hj] at h
    linear_combination h
  have t0e12 : J.α * eval ystarC (J.thetaJac 0 (some (edge5 1 2))) = 0 := by
    rw [J.thetaJac_zero _ 0 (by decide), mul_zero]
  have t1e12 := J.alpha_mul_thetaJac_edge hJ ystarC rfl midDir_starC1 1
  rw [show (Fin.insertNth 1 false (lagW3 1) : Vertex 5) = edge5 1 2 by decide] at t1e12
  have t2e12 := J.alpha_mul_thetaJac_edge hJ ystarC rfl midDir_starC2 1
  rw [show (Fin.insertNth 2 false (lagW3 1) : Vertex 5) = edge5 1 2 by decide] at t2e12
  have t3e12 : J.α * eval ystarC (J.thetaJac 3 (some (edge5 1 2))) = 0 := by
    rw [J.thetaJac_zero _ 3 (by decide), mul_zero]
  have t4e12 : J.α * eval ystarC (J.thetaJac 4 (some (edge5 1 2))) = 0 := by
    rw [J.thetaJac_zero _ 4 (by decide), mul_zero]
  have t0e13 : J.α * eval ystarC (J.thetaJac 0 (some (edge5 1 3))) = 0 := by
    rw [J.thetaJac_zero _ 0 (by decide), mul_zero]
  have t1e13 := J.alpha_mul_thetaJac_edge hJ ystarC rfl midDir_starC1 2
  rw [show (Fin.insertNth 1 false (lagW3 2) : Vertex 5) = edge5 1 3 by decide] at t1e13
  have t2e13 : J.α * eval ystarC (J.thetaJac 2 (some (edge5 1 3))) = 0 := by
    rw [J.thetaJac_zero _ 2 (by decide), mul_zero]
  have t3e13 := J.alpha_mul_thetaJac_edge hJ ystarC rfl midDir_starC3 1
  rw [show (Fin.insertNth 3 false (lagW3 1) : Vertex 5) = edge5 1 3 by decide] at t3e13
  have t4e13 : J.α * eval ystarC (J.thetaJac 4 (some (edge5 1 3))) = 0 := by
    rw [J.thetaJac_zero _ 4 (by decide), mul_zero]
  have t0e14 : J.α * eval ystarC (J.thetaJac 0 (some (edge5 1 4))) = 0 := by
    rw [J.thetaJac_zero _ 0 (by decide), mul_zero]
  have t1e14 := J.alpha_mul_thetaJac_edge hJ ystarC rfl midDir_starC1 3
  rw [show (Fin.insertNth 1 false (lagW3 3) : Vertex 5) = edge5 1 4 by decide] at t1e14
  have t2e14 : J.α * eval ystarC (J.thetaJac 2 (some (edge5 1 4))) = 0 := by
    rw [J.thetaJac_zero _ 2 (by decide), mul_zero]
  have t3e14 : J.α * eval ystarC (J.thetaJac 3 (some (edge5 1 4))) = 0 := by
    rw [J.thetaJac_zero _ 3 (by decide), mul_zero]
  have t4e14 := J.alpha_mul_thetaJac_edge hJ ystarC rfl midDir_starC4 1
  rw [show (Fin.insertNth 4 false (lagW3 1) : Vertex 5) = edge5 1 4 by decide] at t4e14
  have t0e23 : J.α * eval ystarC (J.thetaJac 0 (some (edge5 2 3))) = 0 := by
    rw [J.thetaJac_zero _ 0 (by decide), mul_zero]
  have t1e23 : J.α * eval ystarC (J.thetaJac 1 (some (edge5 2 3))) = 0 := by
    rw [J.thetaJac_zero _ 1 (by decide), mul_zero]
  have t2e23 := J.alpha_mul_thetaJac_edge hJ ystarC rfl midDir_starC2 2
  rw [show (Fin.insertNth 2 false (lagW3 2) : Vertex 5) = edge5 2 3 by decide] at t2e23
  have t3e23 := J.alpha_mul_thetaJac_edge hJ ystarC rfl midDir_starC3 2
  rw [show (Fin.insertNth 3 false (lagW3 2) : Vertex 5) = edge5 2 3 by decide] at t3e23
  have t4e23 : J.α * eval ystarC (J.thetaJac 4 (some (edge5 2 3))) = 0 := by
    rw [J.thetaJac_zero _ 4 (by decide), mul_zero]
  have t0e24 : J.α * eval ystarC (J.thetaJac 0 (some (edge5 2 4))) = 0 := by
    rw [J.thetaJac_zero _ 0 (by decide), mul_zero]
  have t1e24 : J.α * eval ystarC (J.thetaJac 1 (some (edge5 2 4))) = 0 := by
    rw [J.thetaJac_zero _ 1 (by decide), mul_zero]
  have t2e24 := J.alpha_mul_thetaJac_edge hJ ystarC rfl midDir_starC2 3
  rw [show (Fin.insertNth 2 false (lagW3 3) : Vertex 5) = edge5 2 4 by decide] at t2e24
  have t3e24 : J.α * eval ystarC (J.thetaJac 3 (some (edge5 2 4))) = 0 := by
    rw [J.thetaJac_zero _ 3 (by decide), mul_zero]
  have t4e24 := J.alpha_mul_thetaJac_edge hJ ystarC rfl midDir_starC4 2
  rw [show (Fin.insertNth 4 false (lagW3 2) : Vertex 5) = edge5 2 4 by decide] at t4e24
  have t0e34 : J.α * eval ystarC (J.thetaJac 0 (some (edge5 3 4))) = 0 := by
    rw [J.thetaJac_zero _ 0 (by decide), mul_zero]
  have t1e34 : J.α * eval ystarC (J.thetaJac 1 (some (edge5 3 4))) = 0 := by
    rw [J.thetaJac_zero _ 1 (by decide), mul_zero]
  have t2e34 : J.α * eval ystarC (J.thetaJac 2 (some (edge5 3 4))) = 0 := by
    rw [J.thetaJac_zero _ 2 (by decide), mul_zero]
  have t3e34 := J.alpha_mul_thetaJac_edge hJ ystarC rfl midDir_starC3 3
  rw [show (Fin.insertNth 3 false (lagW3 3) : Vertex 5) = edge5 3 4 by decide] at t3e34
  have t4e34 := J.alpha_mul_thetaJac_edge hJ ystarC rfl midDir_starC4 3
  rw [show (Fin.insertNth 4 false (lagW3 3) : Vertex 5) = edge5 3 4 by decide] at t4e34
  have t0s4 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC0 3
  rw [show (Fin.insertNth 0 false (singV 3) : Vertex 5) = sing5 4 by decide] at t0s4
  have t1s4 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC1 3
  rw [show (Fin.insertNth 1 false (singV 3) : Vertex 5) = sing5 4 by decide] at t1s4
  have t2s4 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC2 3
  rw [show (Fin.insertNth 2 false (singV 3) : Vertex 5) = sing5 4 by decide] at t2s4
  have t3s4 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC3 3
  rw [show (Fin.insertNth 3 false (singV 3) : Vertex 5) = sing5 4 by decide] at t3s4
  have t4s4 : J.α * eval ystarC (J.thetaJac 4 (some (sing5 4))) = 0 := by
    rw [J.thetaJac_zero _ 4 (by decide), mul_zero]
  have t0s3 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC0 2
  rw [show (Fin.insertNth 0 false (singV 2) : Vertex 5) = sing5 3 by decide] at t0s3
  have t1s3 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC1 2
  rw [show (Fin.insertNth 1 false (singV 2) : Vertex 5) = sing5 3 by decide] at t1s3
  have t2s3 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC2 2
  rw [show (Fin.insertNth 2 false (singV 2) : Vertex 5) = sing5 3 by decide] at t2s3
  have t3s3 : J.α * eval ystarC (J.thetaJac 3 (some (sing5 3))) = 0 := by
    rw [J.thetaJac_zero _ 3 (by decide), mul_zero]
  have t4s3 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC4 3
  rw [show (Fin.insertNth 4 false (singV 3) : Vertex 5) = sing5 3 by decide] at t4s3
  have t0s2 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC0 1
  rw [show (Fin.insertNth 0 false (singV 1) : Vertex 5) = sing5 2 by decide] at t0s2
  have t1s2 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC1 1
  rw [show (Fin.insertNth 1 false (singV 1) : Vertex 5) = sing5 2 by decide] at t1s2
  have t2s2 : J.α * eval ystarC (J.thetaJac 2 (some (sing5 2))) = 0 := by
    rw [J.thetaJac_zero _ 2 (by decide), mul_zero]
  have t3s2 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC3 2
  rw [show (Fin.insertNth 3 false (singV 2) : Vertex 5) = sing5 2 by decide] at t3s2
  have t4s2 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC4 2
  rw [show (Fin.insertNth 4 false (singV 2) : Vertex 5) = sing5 2 by decide] at t4s2
  have t0s1 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC0 0
  rw [show (Fin.insertNth 0 false (singV 0) : Vertex 5) = sing5 1 by decide] at t0s1
  have t1s1 : J.α * eval ystarC (J.thetaJac 1 (some (sing5 1))) = 0 := by
    rw [J.thetaJac_zero _ 1 (by decide), mul_zero]
  have t2s1 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC2 1
  rw [show (Fin.insertNth 2 false (singV 1) : Vertex 5) = sing5 1 by decide] at t2s1
  have t3s1 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC3 1
  rw [show (Fin.insertNth 3 false (singV 1) : Vertex 5) = sing5 1 by decide] at t3s1
  have t4s1 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC4 1
  rw [show (Fin.insertNth 4 false (singV 1) : Vertex 5) = sing5 1 by decide] at t4s1
  have t0s0 : J.α * eval ystarC (J.thetaJac 0 (some (sing5 0))) = 0 := by
    rw [J.thetaJac_zero _ 0 (by decide), mul_zero]
  have t1s0 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC1 0
  rw [show (Fin.insertNth 1 false (singV 0) : Vertex 5) = sing5 0 by decide] at t1s0
  have t2s0 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC2 0
  rw [show (Fin.insertNth 2 false (singV 0) : Vertex 5) = sing5 0 by decide] at t2s0
  have t3s0 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC3 0
  rw [show (Fin.insertNth 3 false (singV 0) : Vertex 5) = sing5 0 by decide] at t3s0
  have t4s0 := J.alpha_mul_thetaJac_sing hJ ystarC rfl midDir_starC4 0
  rw [show (Fin.insertNth 4 false (singV 0) : Vertex 5) = sing5 0 by decide] at t4s0
  have h0 : ∑ s, b 1 s * eval ystarC (J.thetaJac s (some (edge5 1 2))) =
      ∑ s, b 2 s * eval ystarC (J.thetaJac s (some (edge5 1 2))) := hrow 0
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 1, hbd 2, hb10] at h0
  have h1 : ∑ s, b 1 s * eval ystarC (J.thetaJac s (some (edge5 1 3))) =
      ∑ s, b 3 s * eval ystarC (J.thetaJac s (some (edge5 1 3))) := hrow 1
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 1, hbd 3, hb10] at h1
  have h2 : ∑ s, b 1 s * eval ystarC (J.thetaJac s (some (edge5 1 4))) =
      ∑ s, b 4 s * eval ystarC (J.thetaJac s (some (edge5 1 4))) := hrow 2
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 1, hbd 4, hb10] at h2
  have h3 : ∑ s, b 2 s * eval ystarC (J.thetaJac s (some (edge5 2 3))) =
      ∑ s, b 3 s * eval ystarC (J.thetaJac s (some (edge5 2 3))) := hrow 3
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 2, hbd 3] at h3
  have h4 : ∑ s, b 2 s * eval ystarC (J.thetaJac s (some (edge5 2 4))) =
      ∑ s, b 4 s * eval ystarC (J.thetaJac s (some (edge5 2 4))) := hrow 4
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 2, hbd 4] at h4
  have h5 : ∑ s, b 3 s * eval ystarC (J.thetaJac s (some (edge5 3 4))) =
      ∑ s, b 4 s * eval ystarC (J.thetaJac s (some (edge5 3 4))) := hrow 5
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 3, hbd 4] at h5
  have h6 : ∑ s, b 1 s * eval ystarC (J.thetaJac s (some (sing5 4))) =
      ∑ s, b 2 s * eval ystarC (J.thetaJac s (some (sing5 4))) := hrow 6
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 1, hbd 2, hb10] at h6
  have h7 : ∑ s, b 1 s * eval ystarC (J.thetaJac s (some (sing5 4))) =
      ∑ s, b 3 s * eval ystarC (J.thetaJac s (some (sing5 4))) := hrow 7
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 1, hbd 3, hb10] at h7
  have h8 : ∑ s, b 1 s * eval ystarC (J.thetaJac s (some (sing5 3))) =
      ∑ s, b 2 s * eval ystarC (J.thetaJac s (some (sing5 3))) := hrow 8
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 1, hbd 2, hb10] at h8
  have h9 : ∑ s, b 1 s * eval ystarC (J.thetaJac s (some (sing5 3))) =
      ∑ s, b 4 s * eval ystarC (J.thetaJac s (some (sing5 3))) := hrow 9
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 1, hbd 4, hb10] at h9
  have h10 : ∑ s, b 1 s * eval ystarC (J.thetaJac s (some (sing5 2))) =
      ∑ s, b 3 s * eval ystarC (J.thetaJac s (some (sing5 2))) := hrow 10
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 1, hbd 3, hb10] at h10
  have h11 : ∑ s, b 1 s * eval ystarC (J.thetaJac s (some (sing5 2))) =
      ∑ s, b 4 s * eval ystarC (J.thetaJac s (some (sing5 2))) := hrow 11
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 1, hbd 4, hb10] at h11
  have h12 : ∑ s, b 2 s * eval ystarC (J.thetaJac s (some (sing5 1))) =
      ∑ s, b 3 s * eval ystarC (J.thetaJac s (some (sing5 1))) := hrow 12
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 2, hbd 3] at h12
  have h13 : ∑ s, b 2 s * eval ystarC (J.thetaJac s (some (sing5 1))) =
      ∑ s, b 4 s * eval ystarC (J.thetaJac s (some (sing5 1))) := hrow 13
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 2, hbd 4] at h13
  have h14 : ∑ s, b 1 s * eval ystarC (J.thetaJac s (some (sing5 0))) =
      ∑ s, b 4 s * eval ystarC (J.thetaJac s (some (sing5 0))) := hrow 14
  rw [Fin.sum_univ_five, Fin.sum_univ_five, hbd 1, hbd 4, hb10] at h14
  obtain ⟨hb12, hb13, hb14, hb20, hb21, hb23, hb24, hb30, hb31, hb32, hb34, hb40, hb41, hb42, hb43⟩ := univ_ker_alg J.α (J.α + 2 * J.π (singV 0)) (J.π (singV 1)) (J.π (singV 2)) (J.π (singV 3))
    (J.ζ (lagW3 1)) (J.ζ (lagW3 2)) (J.ζ (lagW3 3)) (J.drC 0 0) (J.drC 0 1) (J.drC 0 2) (J.drC 0 3)
    (J.drC 1 0) (J.drC 1 2) (J.drC 2 0) (J.drC 2 2) (J.drC 3 0) (J.drC 3 2)
    (eval (ystarC (K := K)) (J.denP' 2) ^ 2 * b 1 2)
    (eval (ystarC (K := K)) (J.denP' 3) ^ 2 * b 1 3)
    (eval (ystarC (K := K)) (J.denP' 4) ^ 2 * b 1 4)
    (eval (ystarC (K := K)) (J.denP' 0) ^ 2 * b 2 0)
    (eval (ystarC (K := K)) (J.denP' 1) ^ 2 * b 2 1)
    (eval (ystarC (K := K)) (J.denP' 3) ^ 2 * b 2 3)
    (eval (ystarC (K := K)) (J.denP' 4) ^ 2 * b 2 4)
    (eval (ystarC (K := K)) (J.denP' 0) ^ 2 * b 3 0)
    (eval (ystarC (K := K)) (J.denP' 1) ^ 2 * b 3 1)
    (eval (ystarC (K := K)) (J.denP' 2) ^ 2 * b 3 2)
    (eval (ystarC (K := K)) (J.denP' 4) ^ 2 * b 3 4)
    (eval (ystarC (K := K)) (J.denP' 0) ^ 2 * b 4 0)
    (eval (ystarC (K := K)) (J.denP' 1) ^ 2 * b 4 1)
    (eval (ystarC (K := K)) (J.denP' 2) ^ 2 * b 4 2)
    (eval (ystarC (K := K)) (J.denP' 3) ^ 2 * b 4 3)
    (by linear_combination J.α * h0 + (-b 1 2) * t2e12 + (-b 1 3) * t3e12 + (-b 1 4) * t4e12 + b 2 0 * t0e12 + b 2 1 * t1e12 + b 2 3 * t3e12 + b 2 4 * t4e12)
    (by linear_combination J.α * h1 + (-b 1 2) * t2e13 + (-b 1 3) * t3e13 + (-b 1 4) * t4e13 + b 3 0 * t0e13 + b 3 1 * t1e13 + b 3 2 * t2e13 + b 3 4 * t4e13)
    (by linear_combination J.α * h2 + (-b 1 2) * t2e14 + (-b 1 3) * t3e14 + (-b 1 4) * t4e14 + b 4 0 * t0e14 + b 4 1 * t1e14 + b 4 2 * t2e14 + b 4 3 * t3e14)
    (by linear_combination J.α * h3 + (-b 2 0) * t0e23 + (-b 2 1) * t1e23 + (-b 2 3) * t3e23 + (-b 2 4) * t4e23 + b 3 0 * t0e23 + b 3 1 * t1e23 + b 3 2 * t2e23 + b 3 4 * t4e23)
    (by linear_combination J.α * h4 + (-b 2 0) * t0e24 + (-b 2 1) * t1e24 + (-b 2 3) * t3e24 + (-b 2 4) * t4e24 + b 4 0 * t0e24 + b 4 1 * t1e24 + b 4 2 * t2e24 + b 4 3 * t3e24)
    (by linear_combination J.α * h5 + (-b 3 0) * t0e34 + (-b 3 1) * t1e34 + (-b 3 2) * t2e34 + (-b 3 4) * t4e34 + b 4 0 * t0e34 + b 4 1 * t1e34 + b 4 2 * t2e34 + b 4 3 * t3e34)
    (by linear_combination J.α * h6 + (-b 1 2) * t2s4 + (-b 1 3) * t3s4 + (-b 1 4) * t4s4 + b 2 0 * t0s4 + b 2 1 * t1s4 + b 2 3 * t3s4 + b 2 4 * t4s4)
    (by linear_combination J.α * h7 + (-b 1 2) * t2s4 + (-b 1 3) * t3s4 + (-b 1 4) * t4s4 + b 3 0 * t0s4 + b 3 1 * t1s4 + b 3 2 * t2s4 + b 3 4 * t4s4)
    (by linear_combination J.α * h8 + (-b 1 2) * t2s3 + (-b 1 3) * t3s3 + (-b 1 4) * t4s3 + b 2 0 * t0s3 + b 2 1 * t1s3 + b 2 3 * t3s3 + b 2 4 * t4s3)
    (by linear_combination J.α * h9 + (-b 1 2) * t2s3 + (-b 1 3) * t3s3 + (-b 1 4) * t4s3 + b 4 0 * t0s3 + b 4 1 * t1s3 + b 4 2 * t2s3 + b 4 3 * t3s3)
    (by linear_combination J.α * h10 + (-b 1 2) * t2s2 + (-b 1 3) * t3s2 + (-b 1 4) * t4s2 + b 3 0 * t0s2 + b 3 1 * t1s2 + b 3 2 * t2s2 + b 3 4 * t4s2)
    (by linear_combination J.α * h11 + (-b 1 2) * t2s2 + (-b 1 3) * t3s2 + (-b 1 4) * t4s2 + b 4 0 * t0s2 + b 4 1 * t1s2 + b 4 2 * t2s2 + b 4 3 * t3s2)
    (by linear_combination J.α * h12 + (-b 2 0) * t0s1 + (-b 2 1) * t1s1 + (-b 2 3) * t3s1 + (-b 2 4) * t4s1 + b 3 0 * t0s1 + b 3 1 * t1s1 + b 3 2 * t2s1 + b 3 4 * t4s1)
    (by linear_combination J.α * h13 + (-b 2 0) * t0s1 + (-b 2 1) * t1s1 + (-b 2 3) * t3s1 + (-b 2 4) * t4s1 + b 4 0 * t0s1 + b 4 1 * t1s1 + b 4 2 * t2s1 + b 4 3 * t3s1)
    (by linear_combination J.α * h14 + (-b 1 2) * t2s0 + (-b 1 3) * t3s0 + (-b 1 4) * t4s0 + b 4 0 * t0s0 + b 4 1 * t1s0 + b 4 2 * t2s0 + b 4 3 * t3s0)
    hα hw (fun h0 ↦ hZ1 (by unfold ZU wU; linear_combination h0)) (fun h0 ↦ hZ2 (by unfold ZU wU; linear_combination h0)) (fun h0 ↦ hZ3 (by unfold ZU wU; linear_combination h0)) h00 (fun h0 ↦ hF30 (by unfold FU wU; linear_combination h0)) (fun h0 ↦ hF32 (by unfold FU wU; linear_combination h0)) (fun h0 ↦ hF22 (by unfold FU wU; linear_combination h0)) (fun h0 ↦ hX (by unfold XU FU ZU wU; linear_combination h0)) (fun h0 ↦ hQ (by unfold Q2wU wU; linear_combination h0))
  have hz : ∀ {s : Fin 5} {t : K}, eval (ystarC (K := K)) (J.denP' s) ^ 2 * t = 0 → t = 0 :=
    fun h ↦ (mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 (J.eval_denP'_starC_ne hJ hw _))
  funext c
  rw [hxb c, Pi.zero_apply]
  fin_cases c
  exacts [hz hb12, hz hb13, hz hb14, hz hb20, hz hb21, hz hb23, hz hb24, hz hb30, hz hb31, hz hb32, hz hb34, hz hb40, hz hb41, hz hb42, hz hb43]

end ThetaData

/-! ### Part 5: Theorem G, universal form -/

namespace ThetaData

variable (J : ThetaData K) {T : Finset (Fin 4)} {A2Q A2R : Finset (Vertex 4)}

/-- **The certificate determinant does not vanish identically**: `denP · det bMat ≠ 0` (its value
at `η_c` is `∏_s w_s(η_c) · det bMat(η_c) ≠ 0`). -/
theorem denP_mul_det_ne_zero_univ [CharZero K] (hJ : J.AdmissibleCore T A2Q A2R)
    (hg : J.gUniv ≠ 0) : J.denP * J.bMat.det ≠ 0 := by
  have hw : J.wU ≠ 0 := by
    intro h0
    apply hg
    simp only [gUniv, h0, zero_mul]
  intro h
  have h1 := congrArg (eval ystarC) h
  rw [map_mul, map_zero, RingHom.map_det, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · rw [denP, map_prod] at h1
    exact Finset.prod_ne_zero_iff.2 (fun s _ ↦ J.eval_wP_starC_ne hJ hw s) h1
  · obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    exact hx0 (J.bMat_starC_ker hJ hg x hx)

/-- **Theorem G, universal form.** Over a field of characteristic `0`, a Theta datum satisfying the
cell-independent admissibility constraints (`AdmissibleCore`; any `W₃` support of `ζ`, any `T`,
`A2Q`, `A2R`) with `gUniv = w D00 Z1 Z2 Z3 F32 F30 F22 Q2w X ≠ 0` satisfies `FourFaceRatio L a`
for every `LeadAdmissible L a`. -/
theorem fourFaceRatio_of_gUniv_ne_zero [CharZero K] (hJ : J.AdmissibleCore T A2Q A2R)
    (hg : J.gUniv ≠ 0) {L : MvPolynomial (Vertex 4) K} {a : ℕ} (hL : LeadAdmissible L a) :
    J.FourFaceRatio L a :=
  J.fourFaceRatio_of_genericSharedCrit hJ.alpha_ne
    (J.genericSharedCrit_of_ne_zero (J.denP_mul_det_ne_zero_univ hJ hg)) hL

end ThetaData

/-! ### Part 6: the DPV corollaries -/

/-- **The Theta bridge for every cell `S ∋ 1`** (`false_of_dpvR2_cell123_thetaFourFaceRatio` with
`hT` used only for `G_{l_1} ≠ 0`): a DPV polynomial in the cell `S` with `globalMinOrderBT = 2`
does not exist if the Theta model of the tangent-cone data satisfies `FourFaceRatio` at generic
`x`. -/
theorem false_of_dpvR2_thetaFourFaceRatio_of_one_mem [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S) (h1 : 1 ∈ S) (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q)) a →
        (thetaDataOf (complementPoly Q) x).FourFaceRatio
          (homogPartBT a (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
            (pderiv top4V (complementPoly Q)))) a) :
    False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := hgen
  obtain ⟨F₂, hF₂, hF₂x⟩ := exists_generic_polePathVt_eq_thetaFace h hr.ge
  refine false_of_dpvR2_fourFaceRatio_of_gradL1 h hr ((hT 1).mpr h1)
    ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun x hx a ha ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hαx, hAx, -, -⟩ := hF₂x x hx.2
  exact (fourFaceRatio_iff_theta h hr.ge hαx hAx _ a).mpr (hF₁x x hx.1 a ha)

/-- **Every DPV cell `S ∋ 1` at `r = 2` lies on the hypersurface `gUniv = 0`.** A
`DoublePoleVanishData` polynomial `Q` with `W3SuppEq Q S`, `1 ∈ S` and `r = 2` does not exist if
the tangent-cone data `thetaDataOf R x` (`R = complementPoly Q`) satisfy `gUniv ≠ 0` at generic
`x`. -/
theorem false_of_dpvR2_gUniv_of_one_mem [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S) (h1 : 1 ∈ S) (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0) : False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := exists_generic_thetaDataOf_admissibleCell h hT hr
  obtain ⟨F₂, hF₂, hF₂x⟩ := hg
  refine false_of_dpvR2_thetaFourFaceRatio_of_one_mem h hT h1 hr
    ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun x hx a ha ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  exact (thetaDataOf (complementPoly Q) x).fourFaceRatio_of_gUniv_ne_zero
    (hF₁x x hx.1).toAdmissibleCore (hF₂x x hx.2)
    (leadAdmissible_of_isLeadingOrderBT (dpvCandR h).multiAffine ha)

/-- **The remaining hypothesis for a cell `S ∋ 1`, stated exactly**: the tangent-cone data at
every `x` off some nonzero polynomial satisfy `gUniv = 0`. -/
theorem dpvR2_gUniv_eq_zero_of_one_mem [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S) (h1 : 1 ∈ S) (hr : globalMinOrderBT (dpvCandR h) = 2)
    (F : MvPolynomial (Fin 4) K) (hF : F ≠ 0) :
    ∃ x : Fin 4 → K, eval x F ≠ 0 ∧ (thetaDataOf (complementPoly Q) x).gUniv = 0 := by
  by_contra hc
  push Not at hc
  exact false_of_dpvR2_gUniv_of_one_mem h hT h1 hr ⟨F, hF, hc⟩

/-- **Every DPV cell `S ∋ 2` at `r = 2`, through `revDirPoly`.** `revDirPoly Q` lies in the cell
`S.image Fin.rev ∋ 1`; the hypothesis is on the tangent-cone data of `complementPoly (revDirPoly Q)`. -/
theorem false_of_dpvR2_gUniv_rev_of_two_mem [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Fin 4)} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q S) (h2 : 2 ∈ S) (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly (revDirPoly Q)) x).gUniv ≠ 0) : False := by
  have h' := doublePoleVanishData_revDirPoly h
  have h1 : (1 : Fin 4) ∈ S.image Fin.rev := Finset.mem_image.2 ⟨2, h2, by decide⟩
  have hr' : globalMinOrderBT (dpvCandR h') = 2 := by
    rw [globalMinOrderBT_congr (complementPoly_revDirPoly Q) (dpvCandR h')
      (allDegCandidate_revDirPoly (dpvCandR h)), globalMinOrderBT_revDirPoly]
    exact hr
  exact false_of_dpvR2_gUniv_of_one_mem h' (w3SuppEq_revDirPoly hT) h1 hr' hg

/-- **DPV cell `{1,2}` at `r = 2` lies on `gUniv = 0`.** -/
theorem false_of_dpvR2_cell12_gUniv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0) : False :=
  false_of_dpvR2_gUniv_of_one_mem h hT (by decide) hr hg

/-- **DPV cell `{1,2,3}` at `r = 2` lies on `gUniv = 0`** (a second certificate next to
`false_of_dpvR2_cell123_gPrime`). -/
theorem false_of_dpvR2_cell123_gUniv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0) : False :=
  false_of_dpvR2_gUniv_of_one_mem h hT (by decide) hr hg

/-- **DPV cell `{0,1}` at `r = 2` lies on `gUniv = 0`.** -/
theorem false_of_dpvR2_cell01_gUniv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 1})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).gUniv ≠ 0) : False :=
  false_of_dpvR2_gUniv_of_one_mem h hT (by decide) hr hg

/-- **DPV cell `{0,2}` at `r = 2` lies on `gUniv = 0` for `revDirPoly Q`** (cell `{1,3}` after
`revDirPoly`). -/
theorem false_of_dpvR2_cell02_gUniv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 2})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hg : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly (revDirPoly Q)) x).gUniv ≠ 0) : False :=
  false_of_dpvR2_gUniv_rev_of_two_mem h hT (by decide) hr hg

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
