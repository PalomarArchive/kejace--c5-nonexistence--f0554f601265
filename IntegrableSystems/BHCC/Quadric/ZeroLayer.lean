module

public import IntegrableSystems.BHCC.Quadric.ZeroLayerDivisor
public import IntegrableSystems.BHCC.Quadric.ZeroLayerPole
public import IntegrableSystems.BHCC.Quadric.ZeroLayerFinal

/-!
# Zero-Layer Exclusion (`Z0 + Z1 + Z2`) for Quadratic O1 Classification

Combines:
- **Z0** (`ZeroLayerDivisor.lean`): `layerA P = 0 ∧ (∀ n, rCoeff P n = 0) → False`
- **Z1** (`ZeroLayerPole.lean`): `layerA P = 0 ∧ layerB P ≠ 0 ∧ (∃ n, rCoeff P n ≠ 0) → False`
- **Z2** (`ZeroLayerFullTriple.lean` + `ZeroLayerFinal.lean`): `layerPoly P = 0 → False`

into the exported theorem `layerA_ne_zero`: over any characteristic-zero field `K`, an
irreducible, full-support, consistent multiaffine quadric `P` satisfies `layerA P ≠ 0`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial

/-- **Zero-layer exclusion (`Z0 + Z1 + Z2`)**: over any field `K` of characteristic zero,
an irreducible, full-support, consistent multiaffine quadric `P` has `layerA P ≠ 0`. -/
theorem layerA_ne_zero {K : Type*} [Field K] [CharZero K]
    {P : MvPolynomial (Cube.Vertex 4) K} (h : QuadricCandidate P) :
    layerA P ≠ 0 := by
  intro hA
  by_cases hB : layerB P = 0
  · apply layerPoly_ne_zero h
    rw [layerPoly_eq_A_B h.isQuadric, hA, hB, map_zero, zero_mul, add_zero]
  · by_cases hr : ∃ n : Fin 4, rCoeff P n ≠ 0
    · exact zeroLayer_B_ne_zero_false h hA hB hr
    · push Not at hr
      exact zeroLayer_r_eq_zero_false h hA hr

end IntegrableSystems.BHCC.Quadric
