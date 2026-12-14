module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreBridge
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01GeoChart1

/-! The genuine localized chart at face two, its anchor unit, and Taylor data.

The pair-34 helper remains explicit in the final constructor below. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open UnitLinks
variable {K : Type*} [Field K] [Infinite K]

/-- The four private slopes at face two use only g1 and g2. -/
theorem eval_initChartDen_two_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (hg2 : normG Q x 2 ≠ 0) :
    eval (baseInit x) (initChartDen Q 2) ≠ 0 := by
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
    · exact hg1
    · exact hg1
    · exact hg2
    · exact hg2

/-- Coprimality in the localized chart makes the actual face-two common factor a unit. -/
theorem anchor_unit_two {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hI : Irreducible Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (hg2 : normG Q x 2 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : hatA Q 2 = G 2 * D) (hfacB : hatB Q 2 = -G 2 * N) :
    eval (baseInit x) (G 2) ≠ 0 :=
  sing01_anchor_unit_of_regular hMA hI hA 2
    (eval_initChartDen_two_ne_zero hMA hΔ hα hA hg1 hg2) hfacA hfacB

/-- Construct every field of AnchorTwoData except the still explicit pair-34 helper.
 The reduced factors, local anchor unit, pair-01 helper, and Taylor scale are concrete. -/
theorem anchor_two_data_of_helper34 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (hg2 : normG Q x 2 ≠ 0)
    (h34 : ∃ d, deltaMap 3 (hatA Q d) ≠ 0 ∨ deltaMap 3 (hatB Q d) ≠ 0) :
    Nonempty (AnchorTwoData Q x) := by
  have hcan := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have ht : top4V ∈ Q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, h.hQ.degreeOf_eq_one top4V]
    exact Nat.one_ne_zero
  have hA0 := hatA_ne_zero hcan.multiAffine hcan.irreducible ht (0 : Fin 5)
  obtain ⟨N, D, G, hD, hcop, hfacA, hfacB⟩ :=
    cleared_reduced hcan.multiAffine hcan.consistent hA0
  have hanchor := anchor_unit_two hcan.multiAffine hcan.irreducible h.hΔ
    hα hA hg1 hg2 (hfacA 2) (hfacB 2)
  have hU := upLimB_layB_eq_layU hcan.multiAffine h.hΔ hα hA
  obtain ⟨hclearA, hclearB⟩ := layered_taylor_clearing hcan.multiAffine hA hU
  exact ⟨{
    N := N
    D := D
    G := G
    μ := chartMu Q (baseInit x)
    m0 := eval x (allDegA Q) ^ 4
    denominator_ne_zero := hD
    reduced := hcop
    factorA := hfacA
    factorB := hfacB
    scale_ne_zero := pow_ne_zero 4 hA
    scale_zero := constantCoeff_chartMu hcan.multiAffine x
    anchor_unit := hanchor
    clearA := hclearA
    clearB := hclearB
    helper01 := ⟨2, Or.inl (delta01_hatA2_ne_zero h hα hA hg2)⟩
    helper34 := h34 }⟩

#print axioms eval_initChartDen_two_ne_zero
#print axioms anchor_unit_two
#print axioms anchor_two_data_of_helper34
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
