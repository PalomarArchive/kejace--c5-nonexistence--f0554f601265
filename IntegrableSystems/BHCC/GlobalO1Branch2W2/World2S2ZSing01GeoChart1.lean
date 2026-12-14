/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksFinal

/-! # Regular anchor charts for the singular support `{0,1}` -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open MvPolynomial IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2 IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
variable {K : Type*} [Field K] [Infinite K]

/-- Face one has one private slot of index zero and three of index one. -/
theorem sing01_eval_initChartDen_one_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 ≠ 0) (hg1 : normG Q x 1 ≠ 0) :
    eval (baseInit x) (initChartDen Q 1) ≠ 0 := by
  rw [initChartDen, map_mul, map_prod, map_prod]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro q _
    rw [eval_lowerA4_derivative hMA, (eval_layB_A_B hMA x _).1]
    exact hA
  · apply Finset.prod_ne_zero_iff.mpr
    intro q _
    rw [eval_initPrivateDisc, eval_privateDisc_layered hMA hΔ hα hA]
    apply mul_ne_zero _ (pow_ne_zero 2 hA)
    apply neg_ne_zero.mpr
    fin_cases q
    · exact hg0
    · exact hg1
    · exact hg1
    · exact hg1

/-- The backward denominators at the face-one layered target are `-g_slot*A`. -/
theorem sing01_eval_targetLayered_one_solveDen {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 ≠ 0) (hg1 : normG Q x 1 ≠ 0) (q : Fin 4) :
    eval (chartForwardPoint Q 1 (baseInit x)) (chartSolveDen Q 1 q) =
      -normG Q x (lagIndex ((1 : Fin 5).succAbove q) 1) * eval x (allDegA Q) := by
  have hy := sing01_eval_initChartDen_one_ne_zero hMA hΔ hα hA hg0 hg1
  have he := congrArg (initAtPoint Q 1 (baseInit x) hy)
    (chartLocalForward_den_mul hMA 1 q)
  rw [map_mul, initAtPoint_forward, initAtPoint_algebraMap, initAtPoint_algebraMap,
    eval_lowerA4_derivative hMA, (eval_layB_A_B hMA x _).1, eval_initPrivateDisc,
    eval_privateDisc_layered hMA hΔ hα hA] at he
  apply mul_right_cancel₀ hA
  linear_combination he

/-- Coprimality on the full retained target ring makes any regular anchor a unit. -/
theorem sing01_anchor_unit_of_regular {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hI : Irreducible Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (face : Fin 5) (hy : eval (baseInit x) (initChartDen Q face) ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : hatA Q face = G face * D) (hfacB : hatB Q face = -G face * N) :
    eval (baseInit x) (G face) ≠ 0 := by
  have hw := eval_chartForwardPoint_den_ne_zero hMA face (baseInit x) hy
  have hden : targetChartDen Q face ≠ 0 := by
    intro hz
    exact hw (by rw [hz, map_zero])
  have hp : pderiv top4V Q ≠ 0 := by
    intro hz
    have he := (eval_layB_A_B hMA x (0 : Fin 5)).1
    rw [hz, map_zero] at he
    exact hA he.symm
  have hdA := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hdB := degreeOf_killVarBT_self top4V Q
  let A := regPsi (0 : Vertex 4 → K) (pderiv top4V Q)
  let B := regPsi (0 : Vertex 4 → K) (killVarBT top4V Q)
  have hraw : A ≠ 0 := by
    intro hz
    have he := congrArg (regIota (0 : Vertex 4 → K)) hz
    rw [regIota_regPsi _ hdA, map_zero] at he
    exact hp he
  have hrename : (rename Sum.inl A : ChartRing K) ≠ 0 := by
    simpa only [map_zero] using (rename_injective Sum.inl Sum.inl_injective).ne hraw
  have hinj : Function.Injective (algebraMap (ChartRing K) (TargetChartLocal Q face)) :=
    IsLocalization.injective (TargetChartLocal Q face)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hden)
  have hlocal : algebraMap (ChartRing K) (TargetChartLocal Q face) (rename Sum.inl A) ≠ 0 := by
    simpa only [map_zero] using hinj.ne hrename
  have hcop : IsRelPrime
      (algebraMap (ChartRing K) (TargetChartLocal Q face) (rename Sum.inl A))
      (algebraMap (ChartRing K) (TargetChartLocal Q face) (rename Sum.inl B)) :=
    isRelPrime_localize (Submonoid.powers (targetChartDen Q face)) hlocal
      (isRelPrime_chart_target hraw
        (isRelPrime_regPsi (0 : Vertex 4 → K) hdA hdB
          (isRelPrime_pderiv_killVarBT (hMA top4V) hI hp)))
  obtain ⟨hcA, hcB⟩ := chartLocalInverse_upper_clearing hMA face
  rw [chartTargetProfile_aeval] at hcA hcB
  have hv := unit_of_coprime_chart (chartLocalInverse Q face).toRingHom
    (targetAtPoint Q face (chartForwardPoint Q face (baseInit x)) hw)
    hfacA hfacB hcA hcB (chartLocalInverse_upper_scale_isUnit hMA face) hcop
  have he := RingHom.congr_fun (targetAtPoint_comp_inverse hMA face (baseInit x) hy) (G face)
  change targetAtPoint Q face _ hw (chartLocalInverse Q face (G face)) =
    eval (baseInit x) (G face) at he
  exact he ▸ hv

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
