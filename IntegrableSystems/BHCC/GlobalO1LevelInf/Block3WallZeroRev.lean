module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3WallZero
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LevelInfHypRevTypes
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaTripleNV

/-!
# `HypTripleNV` gives `HypTripleNVLow` (`Block3WallZeroRev`)

Direction reversal maps `T₀ = {x₀₁₀₀ = x₀₀₁₀ = x₀₀₀₁}` to `{x₁₀₀₀ = x₀₁₀₀ = x₀₀₁₀}` and `lagW3 0` to
`lagW3 3`. So the first half of lane L9's `HypTripleNV` (module `LeafAlphaTripleNV`), applied to
`revDirPoly P`, is `HypTripleNVLow` for `P`. With `Block3WallZero`:
`hypBlock3WallZero_of_tripleNV : HypN3SharedNV K → HypTripleNV K → HypBlock3WallZero K`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1

noncomputable section

variable {K : Type*} [Field K]

/-- The collapse `{x₁₀₀₀ = x₀₁₀₀ = x₀₀₁₀}` with representative `x₀₀₁₀`. -/
private def tripleCollapseLowRev (v : NonTop4) : NonTop4 :=
  revNonTop4 (tripleCollapse (revNonTop4 v))

private theorem tripleCollapse_comp_rev :
    tripleCollapse ∘ revNonTop4 = revNonTop4 ∘ tripleCollapseLowRev := by
  funext v; simp only [Function.comp_apply, tripleCollapseLowRev, revNonTop4_involutive]

private theorem tripleCollapseLowRev_comp :
    tripleCollapseLowRev ∘ tripleCollapseLow = tripleCollapseLowRev := by
  funext v; revert v; decide

private theorem revNonTop4_w3Sub0 : revNonTop4 (w3Sub 0) = lag3 3 := by decide

/-- `HypTripleNV` (first half, for `revDirPoly P`) gives `HypTripleNVLow`. -/
theorem hypTripleNVLow_of_hypTripleNV (hT : HypTripleNV K) : HypTripleNVLow K := by
  intro P h h0
  have hQ := (hT _ (GlobalO1Branch2.allDegCandidate_revDirPoly h)).1
  rw [wronskianSub_revDirPoly, rename_rename, tripleCollapse_comp_rev, ← rename_rename,
    revNonTop4_w3Sub0] at hQ
  exact hQ (by rw [rename_eq_zero_of_comp_eq tripleCollapseLowRev_comp h0, map_zero])

/-- **`HypBlock3WallZero` from `HypN3SharedNV` and lane L9's `HypTripleNV`.** -/
theorem hypBlock3WallZero_of_tripleNV [Infinite K] (hN3 : HypN3SharedNV K) (hT : HypTripleNV K) :
    HypBlock3WallZero K :=
  hypBlock3WallZero_of_hyps hN3 (hypTripleNVLow_of_hypTripleNV hT)

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
