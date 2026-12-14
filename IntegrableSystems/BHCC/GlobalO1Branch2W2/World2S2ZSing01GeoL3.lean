/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksFinal
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01GCore

/-! # Three nonlinear helper bridges for singular support `{0,1}` -/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open MvPolynomial IntegrableSystems.Cube Matrix
open Function hiding eval
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2 IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
variable {K : Type*} [Field K]

/-- A right inverse for face zero, with four private triples and eleven direct values.
Only the nonzero coefficient `g0` is inverted. -/
def sing01L3Lift (c0 a3 a4 a5 g0 g1 : K) (y : Fin 15 → K) : Fin 26 → K :=
  sparseVec [
    (1, y 0), (6, y 1), (7, y 2), (8, y 3), (9, y 4),
    (16, y 10), (17, y 9), (18, y 8), (19, y 7), (20, y 6), (21, y 5),
    (22, (y 14 - (c0 * y 0 + a5 * y 1 + a4 * y 2 + a3 * y 3 + g1 * y 7)) / g0),
    (23, (y 13 - (c0 * y 0 + a5 * y 1 + a4 * y 2 + a3 * y 4 + g1 * y 6)) / g0),
    (24, (y 12 - (c0 * y 0 + a5 * y 1 + a4 * y 3 + a3 * y 4 + g1 * y 5)) / g0),
    (25, (y 11 - (c0 * y 0 + a5 * y 2 + a4 * y 3 + a3 * y 4 + g1 * y 5)) / g0)]

/-- Symmetric target directions have symmetric preimages under the explicit lift. -/
theorem sing01L3Lift_delta (c0 a3 a4 a5 g0 g1 : K) (pair : Fin 3) (w : Fin 11 → K) :
    DeltaDirection pair.succ (sing01L3Lift c0 a3 a4 a5 g0 g1 (sigmaEmbed pair w)) := by
  intro col
  fin_cases pair <;> fin_cases col <;>
    simp [sing01L3Lift, sigmaEmbed, sparseVec, deltaColumn, deltaVertex, swapVertex,
      Equiv.swap_apply_def, v5Init, v5InitIdx]

/-- The exact column certificate, with all twelve parameters arbitrary. -/
theorem sing01L3Lift_pair (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 : K) (hg0 : g0 ≠ 0)
    (U y : Fin 15 → K) :
    s03Pair U (s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1) 0
      (sing01L3Lift c0 a3 a4 a5 g0 g1 y) = ∑ r : Fin 15, U r * y r := by
  rw [sing01L3Lift, s03Pair_sparseVec]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    s01ColN_0_1, s01ColN_0_6, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9,
    s01ColN_0_16, s01ColN_0_17, s01ColN_0_18, s01ColN_0_19, s01ColN_0_20,
    s01ColN_0_21, s01ColN_0_22, s01ColN_0_23, s01ColN_0_24, s01ColN_0_25]
  simp [Fin.sum_univ_succ]
  field_simp [hg0]
  ring

/-- Matrix form of the exact right inverse. -/
theorem sing01L3Lift_image (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 : K) (hg0 : g0 ≠ 0)
    (y : Fin 15 → K) :
    tauMat (fun _ ↦ s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1) 0 *ᵥ
      sing01L3Lift c0 a3 a4 a5 g0 g1 y = y := by
  classical
  funext r
  have hh := sing01L3Lift_pair c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 hg0
    (Pi.single r 1) y
  rw [s03Pair_eq_dot] at hh
  simpa [Pi.single_apply] using hh

variable [Infinite K]

/-- The restricted first-order map is onto in nineteen source directions. -/
theorem sing01_geoRestrictedM_onto {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 : K}
    (hG : ∀ η, restrictV4 (tauUp Q (baseInit x) η 0) =
      tauMat (fun _ ↦ s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1) 0 *ᵥ restrictV5 η)
    (hg0 : g0 ≠ 0) (pair : Fin 3) :
    Function.Surjective (RegCascade.act (geoRestrictedM Q x pair)) := by
  intro w
  let z : Fin 19 → K :=
    fun j ↦ sing01L3Lift c0 a3 a4 a5 g0 g1 (sigmaEmbed pair w) (delta19Rep pair j)
  have hz : restrictV5 (fun S ↦ z (geoDirectionIndex pair S)) =
      sing01L3Lift c0 a3 a4 a5 g0 g1 (sigmaEmbed pair w) := by
    funext col
    simp only [restrictV5, z, geoDirectionIndex, v5InitIdx_v5Init, Option.getD_some,
      delta19Rep_index]
    exact sing01L3Lift_delta c0 a3 a4 a5 g0 g1 pair w col
  refine ⟨z, ?_⟩
  funext r
  rw [geoRestrictedM_act]
  have hh := hG (fun S ↦ z (geoDirectionIndex pair S))
  rw [hz, sing01L3Lift_image c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 hg0] at hh
  have he := congrFun (act_regM Q (baseInit x) 0 (fun S ↦ z (geoDirectionIndex pair S)))
    (sigmaRows pair r)
  rw [hh] at he
  exact he.trans (by rw [sigmaEmbed_project, sigmaProject_rows])

/-- The nonlinear cleared helper is nonzero on each of the three symmetric loci. -/
theorem sing01_geo_l3_hatA_nonzero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 : K}
    (hG : ∀ η, restrictV4 (tauUp Q (baseInit x) η 0) =
      tauMat (fun _ ↦ s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1) 0 *ᵥ restrictV5 η)
    (hg0 : g0 ≠ 0) (pair : Fin 3) : deltaMap pair.succ (hatA Q 0) ≠ 0 := by
  have hreg (m : Fin 5) : eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0 := by
    rw [(eval_layB_A_B hMA x m).1]
    exact hA
  have hU := upLimB_layB_eq_layU hMA hΔ hα hA
  let μ := geoSeries pair (chartMu Q (baseInit x) 0)
  have hμ : μ ≠ 0 := by
    intro hz
    have he := congrArg PowerSeries.constantCoeff hz
    change PowerSeries.constantCoeff (geoSeries pair (chartMu Q (baseInit x) 0)) = 0 at he
    rw [constantCoeff_geoSeries, constantCoeff_chartMu hMA] at he
    have he' := congrArg (eval (0 : Fin 19 → K)) he
    have hzA : eval x (allDegA Q) ^ 4 = 0 := by
      simpa only [geoDirectionMap, rename_C, eval_C, map_zero] using he'
    exact pow_ne_zero 4 hA hzA
  apply cleared_nonzero_of_onto
    ((geoSeries pair).toRingHom.comp (taylor (baseInit x)).toRingHom)
    (deltaMap pair.succ (hatA Q 0)) μ hμ (geoRestrictedF Q x pair)
    (constantCoeff_geoRestrictedF hreg hU pair) (geoRestrictedM Q x pair)
    (coeff_one_geoRestrictedF hreg pair) (sing01_geoRestrictedM_onto hG hg0 pair)
    (geoSigmaA_ne_zero hMA hA pair)
  change geoSeries pair (taylor (baseInit x) (deltaMap pair.succ (hatA Q 0))) = _
  rw [geoSeries_taylor_delta, (layered_taylor_clearing hMA hA hU).1 0, map_mul,
    geoRestrictedF_aeval hMA hA]
  rfl


end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
