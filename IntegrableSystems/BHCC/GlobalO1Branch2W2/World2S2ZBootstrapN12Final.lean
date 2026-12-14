/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapN12Prime
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapN12Closure

/-!
# Unconditional N12 Closure for the `Sing {1}` `{c0, c1, g1}` VAN Class

This module completes Step 7b of the N12 bootstrap:
1. Face-1 nonlinear L3 helper nonvanishing on `Δ₂₃` (`pair = 1`) and `Δ₃₄` (`pair = 2`)
   for the N12 gradient `n12Nu c g` (`n12_geo_face1_hatA_nonzero`), using a single explicit
   17-entry symmetric right inverse `n12Face1Lift` of `tauMat (fun _ ↦ n12Nu c g) 1`.
2. Extraction of the normalized lower gradients `normC Q x 0 = -c`, `normC Q x 1 = c`,
   `normG Q x 0 = 0`, `normG Q x 1 = g` directly from `hG`.
3. Assembly of usability on `{1, 2, 3, 4}` via `n12_anchor_unit_one` (`G 1 ≠ 0`),
   `n12_link12_nonzero` (`LINK(12)`), and `n12_geo_face1_hatA_nonzero` (`LINK(23)` & `LINK(34)`),
   fed into `n12_false_of_usable` to yield the unconditional contradiction
   `n12_false_unconditional`.
-/

@[expose] public section

set_option maxHeartbeats 800000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ

open MvPolynomial Matrix
open IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.RegCascade hiding act pull
open UnitLinks
open Bootstrap

variable {K : Type*} [Field K]

/-! ### Face-1 Symmetric L3 Helper Nonvanishing on `Δ₂₃` and `Δ₃₄` -/

/-- Codes for the symmetric upper profile on helper face `1` (`Δ₂₃` and `Δ₃₄`). -/
def geoFace1UpperCode (pair : Fin 3) (r : Fin 15) : Option (InitialVertex 4 ⊕ Fin 5) :=
  let S := Fin.insertNth (1 : Fin 5) true (v4Low r)
  if h : weight S < 4 then some (Sum.inl (deltaRep pair.succ ⟨S, h⟩))
  else if weight S = 4 then some (Sum.inr (geoFaceRep pair (missCoord S)))
  else none

private theorem geoFace1UpperCode_project (pair : Fin 3) (hp : pair = 1 ∨ pair = 2)
    (r : Fin 15) :
    geoFace1UpperCode pair r = geoFace1UpperCode pair (sigmaRows pair (sigmaProject pair r)) := by
  have hinj : Function.Injective (fun s : Option (InitialVertex 4 ⊕ Fin 5) ↦
      (s.map (Sum.elim some (fun _ ↦ none)),
        s.map (Sum.elim (fun _ ↦ none) some))) := by
    intro a b hab
    rcases a with _ | (a | a) <;> rcases b with _ | (b | b) <;> simp at hab ⊢
    · exact hab
    · exact hab
  apply hinj
  apply Prod.ext
  · rcases hp with rfl | rfl <;> revert r <;> decide
  · rcases hp with rfl | rfl <;> revert r <;> decide

private theorem geoSeries_upper1_code [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (pair : Fin 3) (r : Fin 15) :
    geoSeries pair (regUpSer Q (baseInit x) 1 (v4Low r)) =
      (geoFace1UpperCode pair r).elim 0 (Sum.elim
        (fun M ↦ geoSeries pair (regPath (baseInit x) M))
        (fun m ↦ -geoSeries pair (regSB Q (baseInit x) m) *
          geoSeries pair (regInv Q (baseInit x) m))) := by
  unfold regUpSer geoFace1UpperCode
  dsimp only
  split_ifs with hw hw4
  · simp only [Option.elim_some, Sum.elim_inl]
    exact (geoSeries_regPath_delta x pair _).symm
  · simp only [map_mul, map_neg, Option.elim_some, Sum.elim_inr, geoFaceRep]
    split_ifs with hm
    · rw [hm, geoSeries_lowerB_pair hMA x pair, geoSeries_inverse_pair hMA hA pair]
    · rfl
  · simp

/-- Eleven independent output series of the nonlinear face-1 restricted upper map. -/
def geoFace1RestrictedF (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (pair : Fin 3)
    (r : Fin 11) : Ser (Fin 19) K :=
  geoSeries pair (regF Q (baseInit x) (upperPoint Q x) 1 (sigmaRows pair r))

private theorem geoFace1RestrictedF_image [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (pair : Fin 3) (hp : pair = 1 ∨ pair = 2) (r : Fin 15) :
    geoSeries pair (regF Q (baseInit x) (upperPoint Q x) 1 r) =
      geoFace1RestrictedF Q x pair (sigmaProject pair r) := by
  unfold geoFace1RestrictedF regF
  simp only [map_sub, geoSeries, PowerSeries.mapAlgHom_apply, PowerSeries.map_C,
    geoDirectionMap]
  change geoSeries pair (regUpSer Q (baseInit x) 1 (v4Low r)) - _ =
    geoSeries pair (regUpSer Q (baseInit x) 1 (v4Low (sigmaRows pair (sigmaProject pair r)))) - _
  rw [geoSeries_upper1_code hMA hA, geoSeries_upper1_code hMA hA,
    geoFace1UpperCode_project pair hp, geo_upperPoint_project]

/-- The face-1 restricted differential in the nineteen independent Delta directions. -/
def geoFace1RestrictedM (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (pair : Fin 3)
    (r : Fin 11) (j : Fin 19) : K :=
  ∑ S : Vertex 5, regM Q (baseInit x) 1 (sigmaRows pair r) S *
    if geoDirectionIndex pair S = j then 1 else 0

private theorem geoFace1RestrictedM_linForm [Infinite K] (Q : MvPolynomial (Vertex 4) K)
    (x : Fin 4 → K) (pair : Fin 3) (r : Fin 11) :
    geoDirectionMap pair (linForm (regM Q (baseInit x) 1 (sigmaRows pair r))) =
      linForm (geoFace1RestrictedM Q x pair r) := by
  apply MvPolynomial.funext
  intro w
  rw [geoDirectionMap, eval_rename, RegCascade.eval_linForm, RegCascade.eval_linForm]
  simp only [geoFace1RestrictedM, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  simp [Function.comp_apply, mul_ite, ite_mul]

private theorem geoFace1RestrictedM_act [Infinite K] (Q : MvPolynomial (Vertex 4) K)
    (x : Fin 4 → K) (pair : Fin 3) (w : Fin 19 → K) (r : Fin 11) :
    RegCascade.act (geoFace1RestrictedM Q x pair) w r =
      RegCascade.act (regM Q (baseInit x) 1) (fun S ↦ w (geoDirectionIndex pair S))
        (sigmaRows pair r) := by
  have he := congrArg (eval w) (geoFace1RestrictedM_linForm Q x pair r)
  simpa only [geoDirectionMap, eval_rename, RegCascade.eval_linForm, RegCascade.act,
    Function.comp_apply] using he.symm

private theorem constantCoeff_geoFace1RestrictedF [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K}
    (hreg : ∀ m, eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0)
    (hU : ∀ i, S2T.upLimB (baseInit x) (lowVal Q (baseInit x)) i = upperPoint Q x)
    (pair : Fin 3) (r : Fin 11) :
    PowerSeries.constantCoeff (geoFace1RestrictedF Q x pair r) = 0 := by
  rw [geoFace1RestrictedF, constantCoeff_geoSeries, constantCoeff_regF hreg hU, map_zero]

private theorem coeff_one_geoFace1RestrictedF [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K}
    (hreg : ∀ m, eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0)
    (pair : Fin 3) (r : Fin 11) :
    PowerSeries.coeff 1 (geoFace1RestrictedF Q x pair r) =
      linForm (geoFace1RestrictedM Q x pair r) := by
  rw [geoFace1RestrictedF, coeff_geoSeries, coeff_one_regF hreg, geoFace1RestrictedM_linForm]

private theorem geoFace1RestrictedF_aeval [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (pair : Fin 3) (hp : pair = 1 ∨ pair = 2) (P : MvPolynomial (Fin 15) K) :
    geoSeries pair (aeval (regF Q (baseInit x) (upperPoint Q x) 1) P) =
      aeval (geoFace1RestrictedF Q x pair) (rename (sigmaProject pair) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp' hq' => simp only [map_add, hp', hq']
  | mul_X p r ih =>
    simp only [map_mul, aeval_X, rename_X, ih]
    rw [geoFace1RestrictedF_image hMA hA pair hp]

/-! ### Explicit Symmetric Right Inverse of Face 1 on `n12Nu c g` -/

/-- A 17-entry right inverse of `tauMat (fun _ ↦ n12Nu c g) 1` that simultaneously respects
both `Δ₂₃` (`pair = 1`) and `Δ₃₄` (`pair = 2`) symmetry. -/
def n12Face1Lift (c g : K) (y : Fin 15 → K) : Fin 26 → K :=
  sparseVec [
    (2, y 0),
    (3, (y 11 + c * y 0 - g * y 5) / c),
    (4, (y 11 + c * y 0 - g * y 5) / c),
    (5, (y 11 + c * y 0 - g * y 5) / c),
    (6, y 1),
    (10, y 2), (11, y 3), (12, y 4),
    (16, y 10), (17, y 9), (18, y 8),
    (19, (y 14 - c * y 0) / g),
    (20, (y 13 - c * y 0) / g),
    (21, (y 12 - c * y 0) / g),
    (22, y 7), (23, y 6), (24, y 5)]

private theorem n12Face1Lift_delta (c g : K) (pair : Fin 3) (hp : pair = 1 ∨ pair = 2)
    (w : Fin 11 → K) :
    DeltaDirection pair.succ (n12Face1Lift c g (sigmaEmbed pair w)) := by
  intro col
  rcases hp with rfl | rfl <;> fin_cases col <;>
    simp [n12Face1Lift, sigmaEmbed, sparseVec, deltaColumn, deltaVertex, swapVertex,
      Equiv.swap_apply_def, v5Init, v5InitIdx]

private theorem n12F1_col_2 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 2 = U 0 + U 11 * (-c) + U 12 * c + U 13 * c + U 14 * c := by
  rw [s03Col_eq_evalCol U _ 1 2 [(0, none), (11, some 1), (12, some 2), (13, some 2), (14, some 2)]
    (by decide)]
  simp [n12Nu, s03EvalCol, add_assoc]

private theorem n12F1_col_3 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 3 = U 11 * c := by
  rw [s03Col_eq_evalCol U _ 1 3 [(11, some 2), (13, some 3), (14, some 3)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_4 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 4 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 4 [(11, some 3), (12, some 3), (14, some 4)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_5 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 5 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 5 [(11, some 4), (12, some 4), (13, some 4)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_6 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 6 = U 1 := by
  rw [s03Col_eq_evalCol U _ 1 6 [(1, none), (12, some 10), (13, some 10), (14, some 10)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_10 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 10 = U 2 := by
  rw [s03Col_eq_evalCol U _ 1 10 [(2, none), (11, some 10), (13, some 7), (14, some 7)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_11 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 11 = U 3 := by
  rw [s03Col_eq_evalCol U _ 1 11 [(3, none), (11, some 9), (12, some 7), (14, some 6)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_12 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 12 = U 4 := by
  rw [s03Col_eq_evalCol U _ 1 12 [(4, none), (11, some 8), (12, some 6), (13, some 6)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_16 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 16 = U 10 := by
  rw [s03Col_eq_evalCol U _ 1 16 [(10, none), (13, some 14), (14, some 14)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_17 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 17 = U 9 := by
  rw [s03Col_eq_evalCol U _ 1 17 [(9, none), (12, some 14), (14, some 13)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_18 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 18 = U 8 := by
  rw [s03Col_eq_evalCol U _ 1 18 [(8, none), (12, some 13), (13, some 13)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_19 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 19 = U 14 * g := by
  rw [s03Col_eq_evalCol U _ 1 19 [(14, some 12)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_20 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 20 = U 13 * g := by
  rw [s03Col_eq_evalCol U _ 1 20 [(13, some 12)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_21 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 21 = U 12 * g := by
  rw [s03Col_eq_evalCol U _ 1 21 [(12, some 12)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_22 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 22 = U 7 := by
  rw [s03Col_eq_evalCol U _ 1 22 [(7, none), (11, some 14), (14, some 11)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_23 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 23 = U 6 := by
  rw [s03Col_eq_evalCol U _ 1 23 [(6, none), (11, some 13), (13, some 11)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12F1_col_24 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 24 = U 5 + U 11 * g := by
  rw [s03Col_eq_evalCol U _ 1 24 [(5, none), (11, some 12), (12, some 11)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12Face1Lift_pair (c g : K) (hc : c ≠ 0) (hg : g ≠ 0) (U y : Fin 15 → K) :
    s03Pair U (n12Nu c g) 1 (n12Face1Lift c g y) = ∑ r : Fin 15, U r * y r := by
  rw [n12Face1Lift, s03Pair_sparseVec]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    n12F1_col_2, n12F1_col_3, n12F1_col_4, n12F1_col_5, n12F1_col_6,
    n12F1_col_10, n12F1_col_11, n12F1_col_12, n12F1_col_16, n12F1_col_17, n12F1_col_18,
    n12F1_col_19, n12F1_col_20, n12F1_col_21, n12F1_col_22, n12F1_col_23, n12F1_col_24]
  simp [Fin.sum_univ_succ]
  field_simp [hc, hg]
  ring

private theorem n12Face1Lift_image (c g : K) (hc : c ≠ 0) (hg : g ≠ 0) (y : Fin 15 → K) :
    tauMat (fun _ ↦ n12Nu c g) 1 *ᵥ n12Face1Lift c g y = y := by
  classical
  funext r
  have hh := n12Face1Lift_pair c g hc hg (Pi.single r 1) y
  rw [s03Pair_eq_dot] at hh
  simpa [Pi.single_apply] using hh

private theorem n12_geoFace1RestrictedM_onto [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {c g : K}
    (hG1 : ∀ η, restrictV4 (tauUp Q (baseInit x) η 1) =
      tauMat (fun _ ↦ n12Nu c g) 1 *ᵥ restrictV5 η)
    (hc : c ≠ 0) (hg : g ≠ 0) (pair : Fin 3) (hp : pair = 1 ∨ pair = 2) :
    Function.Surjective (RegCascade.act (geoFace1RestrictedM Q x pair)) := by
  intro w
  let z : Fin 19 → K :=
    fun j ↦ n12Face1Lift c g (sigmaEmbed pair w) (delta19Rep pair j)
  have hz : restrictV5 (fun S ↦ z (geoDirectionIndex pair S)) =
      n12Face1Lift c g (sigmaEmbed pair w) := by
    funext col
    simp only [restrictV5, z, geoDirectionIndex, v5InitIdx_v5Init, Option.getD_some,
      delta19Rep_index]
    exact n12Face1Lift_delta c g pair hp w col
  refine ⟨z, ?_⟩
  funext r
  rw [geoFace1RestrictedM_act]
  have hh := hG1 (fun S ↦ z (geoDirectionIndex pair S))
  rw [hz, n12Face1Lift_image c g hc hg] at hh
  have he := congrFun (act_regM Q (baseInit x) 1 (fun S ↦ z (geoDirectionIndex pair S)))
    (sigmaRows pair r)
  rw [hh] at he
  exact he.trans (by rw [sigmaEmbed_project, sigmaProject_rows])

/-- Nonlinear L3 helper nonvanishing on `Δ₂₃` (`pair = 1`) and `Δ₃₄` (`pair = 2`) for the N12
gradient `n12Nu c g`, using upper face `1` as the helper. -/
theorem n12_geo_face1_hatA_nonzero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {c g : K}
    (hG1 : ∀ η, restrictV4 (tauUp Q (baseInit x) η 1) =
      tauMat (fun _ ↦ n12Nu c g) 1 *ᵥ restrictV5 η)
    (hc : c ≠ 0) (hg : g ≠ 0) (pair : Fin 3) (hp : pair = 1 ∨ pair = 2) :
    deltaMap pair.succ (hatA Q 1) ≠ 0 := by
  have hreg (m : Fin 5) : eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0 := by
    rw [(eval_layB_A_B hMA x m).1]
    exact hA
  have hU := upLimB_layB_eq_layU hMA hΔ hα hA
  let μ := geoSeries pair (chartMu Q (baseInit x) 1)
  have hμ : μ ≠ 0 := by
    intro hz
    have he := congrArg PowerSeries.constantCoeff hz
    change PowerSeries.constantCoeff (geoSeries pair (chartMu Q (baseInit x) 1)) = 0 at he
    rw [constantCoeff_geoSeries, constantCoeff_chartMu hMA] at he
    have he' := congrArg (eval (0 : Fin 19 → K)) he
    have hzA : eval x (allDegA Q) ^ 4 = 0 := by
      simpa only [geoDirectionMap, rename_C, eval_C, map_zero] using he'
    exact pow_ne_zero 4 hA hzA
  apply cleared_nonzero_of_onto
    ((geoSeries pair).toRingHom.comp (taylor (baseInit x)).toRingHom)
    (deltaMap pair.succ (hatA Q 1)) μ hμ (geoFace1RestrictedF Q x pair)
    (constantCoeff_geoFace1RestrictedF hreg hU pair) (geoFace1RestrictedM Q x pair)
    (coeff_one_geoFace1RestrictedF hreg pair) (n12_geoFace1RestrictedM_onto hG1 hc hg pair hp)
    (geoSigmaA_ne_zero hMA hA pair)
  change geoSeries pair (taylor (baseInit x) (deltaMap pair.succ (hatA Q 1))) = _
  rw [geoSeries_taylor_delta, (layered_taylor_clearing hMA hA hU).1 1, map_mul,
    geoFace1RestrictedF_aeval hMA hA pair hp]
  rfl

/-! ### Normalized Lower Gradients and Usability Assembly -/

private theorem tauW3Col_one_injective : Function.Injective (tauW3Col (1 : Fin 5)) := by
  decide

/-- Extract the exact normalized lower-gradient entries `(c0, c1, g0, g1) = (-c, c, 0, g)`
from the linearized N12 hypothesis `hG`. -/
theorem n12_norms_of_hG {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {c g : K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ n12Nu c g) i *ᵥ restrictV5 η) :
    normC Q x 0 = -c ∧ normC Q x 1 = c ∧ normG Q x 0 = 0 ∧ normG Q x 1 = g := by
  classical
  have hlow (r : Fin 15) : lowGrad Q (baseInit x) 1 r = n12Nu c g r := by
    let v : Fin 26 → K := Pi.single (tauW3Col 1 r) 1
    have h0 := (tauUp_eq_tauMat Q (baseInit x) (embedV5 v) 0).symm.trans (hG (embedV5 v) 0)
    rw [restrictV5_embedV5] at h0
    have hrow := congrFun h0 ⟨(0 : Fin 4).val + 11, by omega⟩
    rw [tauMat_mulVec_w3, tauMat_mulVec_w3] at hrow
    have hsuc : (0 : Fin 5).succAbove (0 : Fin 4) = 1 := by decide
    rw [hsuc] at hrow
    have hsum (f : Fin 15 → K) :
        ∑ s : Fin 15, f s * v (tauW3Col 1 s) = f r := by
      rw [Finset.sum_eq_single r]
      · simp [v]
      · intro s _ hsr
        have hne : tauW3Col 1 s ≠ tauW3Col 1 r := fun heq ↦ hsr (tauW3Col_one_injective heq)
        simp [v, Pi.single_eq_of_ne hne]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    simpa only [hsum] using hrow
  have hnorm (r : Fin 15) :
      -eval (splitProfX Q x) (pderiv (v4Low r) Q) / eval x (allDegA Q) = n12Nu c g r := by
    rw [← lowGrad_layB_eq hMA hΔ hα hA 1 r]
    exact hlow r
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := hnorm 1
    rw [show v4Low (1 : Fin 15) = singV 0 by decide] at h1
    simpa [normC, n12Nu] using h1
  · have h2 := hnorm 2
    rw [show v4Low (2 : Fin 15) = singV 1 by decide] at h2
    simpa [normC, n12Nu] using h2
  · have h11 := hnorm 11
    rw [show v4Low (11 : Fin 15) = lagW3 0 by decide] at h11
    simpa [normG, n12Nu] using h11
  · have h12 := hnorm 12
    rw [show v4Low (12 : Fin 15) = lagW3 1 by decide] at h12
    simpa [normG, n12Nu] using h12

private theorem pull_ne_zero_onto_n12 {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ]
    {M : σ → τ → K} (honto : Function.Surjective (RegCascade.act M))
    {P : MvPolynomial σ K} (hP : P ≠ 0) : RegCascade.pull M P ≠ 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_rightInv M honto
  have hcoeff (v j : σ) : ∑ c, M v c * N c j = (Pi.single j (1 : K) : σ → K) v := by
    simpa [RegCascade.act, Pi.single_apply] using congrFun (hN (Pi.single j 1)) v
  have hcomp : (RegCascade.pull N).comp (RegCascade.pull M) =
      AlgHom.id K (MvPolynomial σ K) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, RegCascade.pull, aeval_X, AlgHom.id_apply]
    simp only [linForm, map_sum, map_mul, aeval_C, aeval_X,
      MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, C (∑ c, M v c * N c j) * X j := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [map_sum, map_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = X v := by simp [hcoeff, Pi.single_apply]
  intro hz
  apply hP
  have he := DFunLike.congr_fun hcomp P
  simpa [hz] using he.symm

private theorem usable_n12_of_links {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ]
    (M : Fin 5 → σ → τ → K) {L : MvPolynomial σ K} (hL : L ≠ 0)
    (honto : Function.Surjective (RegCascade.act (M 1)))
    (γ : Fin 5 → K) (hγ1 : γ 1 ≠ 0)
    (h12 : γ 1 = γ 2) (h23 : γ 2 = γ 3) (h34 : γ 3 = γ 4)
    (hbridge : ∀ d ∈ ({1, 2, 3, 4} : Finset (Fin 5)),
      C (γ 1) * RegCascade.pull (M d) L = C (γ d) * RegCascade.pull (M 1) L) :
    ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 5)), RegCascade.pull (M i) L ≠ 0 := by
  have hγC : (C (γ 1) : MvPolynomial τ K) ≠ 0 := by
    intro hz
    have h := congrArg (eval (0 : τ → K)) hz
    exact hγ1 (by simpa only [eval_C, map_zero] using h)
  have h1 : RegCascade.pull (M 1) L ≠ 0 := pull_ne_zero_onto_n12 honto hL
  have hγeq : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 5)), γ i = γ 1 := by
    intro i hi
    fin_cases i
    · simp at hi
    · rfl
    · exact h12.symm
    · exact h23.symm.trans h12.symm
    · exact h34.symm.trans (h23.symm.trans h12.symm)
  intro i hi hz
  have hi' := hbridge i hi
  rw [hγeq i hi, hz, mul_zero] at hi'
  exact mul_ne_zero hγC h1 hi'.symm

/-- **Unconditional N12 Closure Theorem**: the `Sing {1}` `{c0, c1, g1}` VAN class
(`n12Nu c g` with `c ≠ 0, g ≠ 0`) is contradictory, with zero unproved usability or VAN
hypotheses. -/
theorem n12_false_unconditional [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (c g : K) (hc : c ≠ 0) (hg : g ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ n12Nu c g) i *ᵥ restrictV5 η) : False := by
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hCQ.multiAffine
  have hI := hCQ.irreducible
  obtain ⟨hc0_eq, hc1_eq, hg0_eq, hg1_eq⟩ := n12_norms_of_hG hMA h.hΔ hα hA hG
  have hc0 : normC Q x 0 ≠ 0 := by rw [hc0_eq]; exact neg_ne_zero.mpr hc
  have hc1 : normC Q x 1 ≠ 0 := by rw [hc1_eq]; exact hc
  have hg1 : normG Q x 1 ≠ 0 := by rw [hg1_eq]; exact hg
  have hminor : normC Q x 1 * normG Q x 1 - normC Q x 0 * normG Q x 0 ≠ 0 := by
    rw [hc0_eq, hc1_eq, hg0_eq, hg1_eq]
    simpa only [mul_zero, sub_zero] using mul_ne_zero hc hg
  have ht : top4V ∈ Q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, h.hQ.degreeOf_eq_one top4V]
    exact one_ne_zero
  obtain ⟨N, D, G, -, -, hfacA, hfacB⟩ :=
    cleared_reduced hMA hCQ.consistent (hatA_ne_zero hMA hI ht 0)
  let γ : Fin 5 → K := fun i ↦ eval (baseInit x) (G i)
  have hγ1 : γ 1 ≠ 0 :=
    n12_anchor_unit_one hMA hI h.hΔ hα hA hc1 hg1 (hfacA 1) (hfacB 1)
  have h12 : γ 1 = γ 2 :=
    gamma_link hfacA hfacB x 1 ⟨1, n12_link12_nonzero h hα hA hc0 hc1 hg1 hminor⟩
  have h23 : γ 2 = γ 3 :=
    gamma_link hfacA hfacB x 2
      ⟨1, Or.inl (n12_geo_face1_hatA_nonzero hMA h.hΔ hα hA (fun η ↦ hG η 1) hc hg 1 (Or.inl rfl))⟩
  have h34 : γ 3 = γ 4 :=
    gamma_link hfacA hfacB x 3
      ⟨1, Or.inl (n12_geo_face1_hatA_nonzero hMA h.hΔ hα hA (fun η ↦ hG η 1) hc hg 2 (Or.inr rfl))⟩
  have honto : Function.Surjective (RegCascade.act (regM Q (baseInit x) 1)) :=
    regM_onto hG (n12_onto c g hc hg)
  obtain ⟨-, -, -, -, -, hF0, hF1, -⟩ := sing_reg_setup h hα hA
  have hU := upLimB_layB_eq_layU hMA h.hΔ hα hA
  obtain ⟨hclearA, hclearB⟩ := layered_taylor_clearing hMA hA hU
  have huse (P : MvPolynomial (Fin 15) K) (H : Fin 5 → InitRing K)
      (hclear : ∀ i, taylor (baseInit x) (H i) = chartMu Q (baseInit x) i *
        aeval (regF Q (baseInit x) (upperPoint Q x) i) P)
      (hfactor : ∀ d, H d * G 1 = H 1 * G d)
      (n : ℕ) (hPn : P ∈ idealOfVars (Fin 15) K ^ n)
      (hL : homogeneousComponent n P ≠ 0) :
      ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 5)),
        RegCascade.pull (regM Q (baseInit x) i) (homogeneousComponent n P) ≠ 0 := by
    refine usable_n12_of_links (regM Q (baseInit x)) hL honto γ hγ1 h12 h23 h34 ?_
    intro d _
    have he := congrArg (taylor (baseInit x)) (hfactor d)
    rw [map_mul, map_mul, hclear d, hclear 1] at he
    exact transfer_of_series_cross _ hF0 _ hF1 (fun i ↦ taylor (baseInit x) (G i))
      (chartMu Q (baseInit x)) γ ((eval x (allDegA Q)) ^ 4) (pow_ne_zero 4 hA)
      (fun i ↦ constantCoeff_taylor _ _) (constantCoeff_chartMu hMA x) hPn 1 d he
  exact n12_false_of_usable h hα hA c g hc hg hG
    (huse (centerA Q x) (hatA Q) hclearA (fun d ↦ by rw [hfacA d, hfacA 1]; ring))
    (huse (centerB Q x) (hatB Q) hclearB (fun d ↦ by rw [hfacB d, hfacB 1]; ring))

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ
