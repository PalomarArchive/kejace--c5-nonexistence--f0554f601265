module

public import IntegrableSystems.BHCC.Quadric.QuadricDefs
public import IntegrableSystems.BHCC.Quadric.GenericFaceRegularity
public import IntegrableSystems.BHCC.Quadric.EqualGradConjugacy
public import IntegrableSystems.BHCC.Quadric.ZeroLayer
public import IntegrableSystems.BHCC.Quadric.Discriminant
public import IntegrableSystems.BHCC.Quadric.SplitLayer
public import IntegrableSystems.BHCC.Quadric.OneStep

/-!
# Assembly of the symmetry-free quadratic O1 classification

This module assembles the complete ordinary (CAS-free) structural reduction of
irreducible, full-support, multiaffine quadrics on the ordered four-cube satisfying
original `Consistent5`, parameterized explicitly by the two certificate-backed
interfaces from `QuadricDefs`:

* `QuadricRegConstRootHyp K` (`RQ`)
* `QuadricTwoStepHyp K` (`TWO`)

Main exported theorems:
* `affine_of_consistent5_quadric_of_inputs`: every `QuadricCandidate P` over an
  algebraically closed field of characteristic zero is affine (`P.totalDegree ≤ 1`).
* `not_isBHCCPoly_of_quadric_of_inputs`: no polynomial of total degree at most two
  satisfies `IsBHCCPoly` over an algebraically closed field of characteristic zero
  (using `IsBHCCPoly.multiaffine` to discharge multiaffinity automatically).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial

variable {K : Type*} [Field K]

/-- If `α = 0`, then both `β` and `γ` are nonzero (applying `ZeroLayer.layerA_ne_zero` to
`P` and `P^ρ`), so the layer discriminant `Δ = α δ - β γ = -β γ` is nonzero. -/
theorem layerDisc_ne_zero_of_layerAlpha_eq_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : QuadricCandidate P) (hα : layerAlpha P = 0) :
    layerDisc P ≠ 0 := by
  have hA : layerA P ≠ 0 := layerA_ne_zero h
  have hRev : QuadricCandidate (complementPoly P) := quadricCandidate_complementPoly h
  have hA' : layerA (complementPoly P) ≠ 0 := layerA_ne_zero hRev
  have hγ : layerGamma P ≠ 0 := by
    intro h0
    apply hA
    simp [layerA, hα, h0]
  have hβ : layerBeta P ≠ 0 := by
    intro h0
    apply hA'
    simp [layerA, layerAlpha_complementPoly, hα, layerGamma_complementPoly, h0]
  rw [layerDisc, hα, map_zero, zero_mul, zero_sub, neg_ne_zero]
  exact mul_ne_zero hβ hγ

private theorem affine_of_pair [IsAlgClosed K] [CharZero K]
    (hRQ : QuadricRegConstRootHyp K) {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hpair : HasRegularPropGradPair P) : IsAffine P := by
  obtain ⟨Q, hQcand, hQroot, hQaff⟩ := exists_regularConstantRoot_conjugate h hpair
  exact hQaff (hRQ Q hQcand hQroot)

private theorem affine_of_pair_or_rev [IsAlgClosed K] [CharZero K]
    (hRQ : QuadricRegConstRootHyp K) {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P)
    (hpair : HasRegularPropGradPair P ∨ HasRegularPropGradPair (complementPoly P)) :
    IsAffine P := by
  rcases hpair with hp | hp
  · exact affine_of_pair hRQ h hp
  · exact (isAffine_complementPoly_iff P).mp
      (affine_of_pair hRQ (quadricCandidate_complementPoly h) hp)

/-- Complete symmetry-free quadratic O1 classification, conditional only on the two
explicit certificate-backed inputs `QuadricRegConstRootHyp K` (`RQ`) and
`QuadricTwoStepHyp K` (`TWO`). -/
theorem affine_of_consistent5_quadric_of_inputs [IsAlgClosed K] [CharZero K]
    (hRQ : QuadricRegConstRootHyp K)
    (hTWO : QuadricTwoStepHyp K)
    {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) : IsAffine P := by
  have hRev : QuadricCandidate (complementPoly P) := quadricCandidate_complementPoly h
  by_cases hΔ : layerDisc P = 0
  · have hα : layerAlpha P ≠ 0 := fun h0 ↦ layerDisc_ne_zero_of_layerAlpha_eq_zero h h0 hΔ
    let s : K := (layerAlpha P)⁻¹
    have hs : s ≠ 0 := inv_ne_zero hα
    let Q : MvPolynomial (Vertex 4) K := C s * P
    have hQ : QuadricCandidate Q := quadricCandidate_C_mul hs h
    have hQRev : QuadricCandidate (complementPoly Q) := quadricCandidate_complementPoly hQ
    have hQα : layerAlpha Q = 1 := by
      simp [Q, s, layerAlpha_C_mul, inv_mul_cancel₀ hα]
    have hQΔ : layerDisc Q = 0 := by
      simp [Q, layerDisc_C_mul, hΔ]
    have hQAff : IsAffine Q := by
      rcases split_layer_alternative hQ hQRev.consistent hQα hQΔ with
        hp | hp | ⟨a, b, c, d, h1 | h1⟩ | ⟨a, b, c, h2 | h2⟩
      · exact affine_of_pair hRQ hQ hp
      · exact (isAffine_complementPoly_iff Q).mp (affine_of_pair hRQ hQRev hp)
      · exact False.elim (not_isOneStepLayerForm hQ hQRev.consistent h1)
      · have hcQ : Consistent5 (polyFn (complementPoly (complementPoly Q))) := by
          simpa only [complementPoly_involutive] using hQ.consistent
        exact False.elim (not_isOneStepLayerForm hQRev hcQ h1)
      · exact affine_of_pair hRQ hQ (hTWO Q a b c hQ.isQuadric hQ.consistent h2)
      · exact (isAffine_complementPoly_iff Q).mp
          (affine_of_pair hRQ hQRev
            (hTWO (complementPoly Q) a b c hQRev.isQuadric hQRev.consistent h2))
    exact (isAffine_C_mul_iff hs P).mp hQAff
  · exact affine_of_pair_or_rev hRQ h
      (exists_regularPropGradPair_of_layerDisc_ne_zero h hRev.consistent hΔ)

/-- No polynomial of total degree at most two satisfies `IsBHCCPoly` over an algebraically
closed field of characteristic zero (conditional on `RQ` and `TWO`). Multiaffinity and
full support are discharged automatically via `IsBHCCPoly.multiaffine` and
`IsBHCCPoly.degreeOf_eq_one`. -/
theorem not_isBHCCPoly_of_quadric_of_inputs [IsAlgClosed K] [CharZero K]
    (hRQ : QuadricRegConstRootHyp K)
    (hTWO : QuadricTwoStepHyp K)
    {P : MvPolynomial (Vertex 4) K}
    (hdeg : P.totalDegree ≤ 2) : ¬ IsBHCCPoly P := by
  intro hbhcc
  have hCand : QuadricCandidate P :=
    { irreducible := irreducible_of_absIrreducible_of_isAlgClosed hbhcc.1
      fullSupport := fun v ↦
        mem_vars_iff_degreeOf_ne_zero.mpr (by rw [hbhcc.degreeOf_eq_one v]; exact one_ne_zero)
      multiAffine := hbhcc.multiaffine
      degLeTwo := hdeg
      consistent := by
        obtain ⟨_, _, _, hc, _, _⟩ := hbhcc
        exact hc }
  have hAff : IsAffine P := affine_of_consistent5_quadric_of_inputs hRQ hTWO hCand
  obtain ⟨c, l, hcl⟩ := exists_affinePoly4_of_isAffine hAff
  exact not_isBHCCPoly_of_affine c l hcl hbhcc

end IntegrableSystems.BHCC.Quadric
