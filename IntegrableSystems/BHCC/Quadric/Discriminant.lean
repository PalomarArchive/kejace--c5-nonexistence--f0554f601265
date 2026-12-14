module

public import IntegrableSystems.BHCC.Quadric.DiscriminantFirstJet
public import IntegrableSystems.BHCC.Quadric.DiscriminantConst
public import IntegrableSystems.BHCC.Quadric.DiscriminantLinear
public import IntegrableSystems.BHCC.Quadric.DiscriminantIrred
public import IntegrableSystems.BHCC.Quadric.DiscriminantSquare
public import IntegrableSystems.BHCC.Quadric.DiscriminantZeroDistinct
public import IntegrableSystems.BHCC.Quadric.DiscriminantDistinct

/-!
# Nonzero Hamming-Layer Discriminant Branch for Quadratic O1 Classification

Combines all degree and factorization sub-branches for a consistent multiaffine quadric `P`
on the 4-cube with nonzero Hamming-layer discriminant `layerDisc P ≠ 0` over an algebraically
closed field of characteristic zero:

- `deg (layerDisc P) = 0`: `DiscriminantConst.exists_regularPropGradPair_of_layerDisc_deg_zero`
- `deg (layerDisc P) = 1`: excluded by `DiscriminantLinear.false_of_layerDisc_deg_one`
- `deg (layerDisc P) = 2`, irreducible: excluded by
  `DiscriminantIrred.false_of_layerDisc_deg_two_irreducible`
- `deg (layerDisc P) = 2`, square `C c * L ^ 2`:
  `DiscriminantSquare.exists_regularPropGradPair_of_layerDisc_square`
- `deg (layerDisc P) = 2`, distinct linear factors `L * M`:
  - `layerAlpha P = 0`:
    `DiscriminantZeroDistinct.exists_regularPropGradPair_of_alpha_zero_distinct`
  - `layerAlpha P ≠ 0`: excluded by
    `DiscriminantDistinct.false_of_alpha_ne_zero_distinct`
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open MvPolynomial

/-- **Main DOM Theorem (Nonzero Layer Discriminant):**
Every `QuadricCandidate P` over an algebraically closed field of characteristic zero satisfying
reverse `Consistent5` and `layerDisc P ≠ 0` admits a regular consecutive layered pair with
proportional gradients (in `P` or its complement `complementPoly P`). -/
theorem exists_regularPropGradPair_of_layerDisc_ne_zero
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Cube.Vertex 4) K}
    (h : QuadricCandidate P)
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hΔ : layerDisc P ≠ 0) :
    HasRegularPropGradPair P ∨ HasRegularPropGradPair (complementPoly P) := by
  have hQ : IsQuadric P := h.isQuadric
  have hc : Consistent5 (polyFn P) := h.consistent
  have hdeg_le : (layerDisc P).totalDegree ≤ 2 := totalDegree_layerDisc_le hQ
  interval_cases hdeg : (layerDisc P).totalDegree
  · exact Or.inl (exists_regularPropGradPair_of_layerDisc_deg_zero hQ hc hΔ hdeg)
  · exact False.elim (false_of_layerDisc_deg_one hQ hc hcRev hdeg)
  · rcases factor_totalDegree_two hdeg with
      hirr | ⟨c, L, hc0, hLdeg, hdisc⟩ | ⟨L, M, hLdeg, hMdeg, hLM, hdisc⟩
    · exact False.elim (false_of_layerDisc_deg_two_irreducible hQ hc hdeg hirr)
    · exact Or.inl (exists_regularPropGradPair_of_layerDisc_square hQ hc hc0 hLdeg hdisc)
    · by_cases hα : layerAlpha P = 0
      · exact Or.inl
          (exists_regularPropGradPair_of_alpha_zero_distinct hQ hc hcRev hα hLdeg hMdeg hLM hdisc)
      · exact False.elim
          (false_of_alpha_ne_zero_distinct hQ hc hcRev hα hLdeg hMdeg hLM hdisc)

end IntegrableSystems.BHCC.Quadric
