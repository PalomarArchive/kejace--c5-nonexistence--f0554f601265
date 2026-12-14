module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3Nonvanish

/-!
# Self-pair Wronskian nonvanishing for all four complementary slots (`LevelInfHypPairTypes`)

`Block3Nonvanish.not_wronskianZeroOnPair_N3` proves that `W_{lagW3 3}(P)` does not vanish
identically on `N₃ = {w₀₁ = w₀₂}`. Here that single instance is moved, by one application of the
`Q₅` propagation lemma `wronskian_zero_propagate_pair` (with `r₁ = 4`), to the three other
self-pair hyperplanes whose shared index is the smallest of the three indices involved:

* `not_wronskianZeroOnPair_w12_w13`: `W_{lagW3 0}(P) ≢ 0` on `{w₁₂ = w₁₃}`;
* `not_wronskianZeroOnPair_w02_w03`: `W_{lagW3 1}(P) ≢ 0` on `{w₀₂ = w₀₃}`;
* `not_wronskianZeroOnPair_w01_w03`: `W_{lagW3 2}(P) ≢ 0` on `{w₀₁ = w₀₃}`.

In each case the slot is the weight-3 vertex missing the index that does not occur in the pair.
Placing the target hyperplane in the lower face `4` of `Q₅` (whose local coordinates are the
`Q₅` coordinates `0, 1, 2, 3`) and the missing index as `r₂`, the lower face `r₂` sees the pair as
`N₃` in its own coordinates and the slot as `lagW3 3`. The case `topASub P ≡ 0` on the target
hyperplane is moved to `invertPoly P` exactly as in `not_wronskianZeroOnPair_N3`.

Nothing is assumed beyond `AllDegCandidate P` over an infinite field.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section LevelInfHypPairTypes

variable {K : Type*} [Field K]

/-- One propagation step from `N₃` (in lower face `r₂`) to a pair in lower face `r₁`, including the
`invertPoly` case. -/
private theorem not_wronskianZeroOnPair_of_N3_propagate [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) {p q₁ q₂ r₁ r₂ : Fin 5}
    (hpq1 : p ≠ q₁) (hpq2 : p ≠ q₂) (hq : q₁ ≠ q₂) (hr : r₁ ≠ r₂)
    (hdisj : ({p, q₁, q₂, r₁, r₂} : Finset (Fin 5)).card = 5)
    {u₁ u₂ : NonTop4} (hne : u₁ ≠ u₂)
    (hu1 : lowerInitSub r₁ u₁ = w2Init p q₁ hpq1) (hu2 : lowerInitSub r₁ u₂ = w2Init p q₂ hpq2)
    (hv1 : lowerInitSub r₂ (w2Sub 0 1 (by decide)) = w2Init p q₁ hpq1)
    (hv2 : lowerInitSub r₂ (w2Sub 0 2 (by decide)) = w2Init p q₂ hpq2)
    (hslot2 : dIdx r₂ r₁ = 3)
    (hs1 : (⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ : NonTop4) ≠ u₁)
    (hs2 : (⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ : NonTop4) ≠ u₂) :
    ¬ WronskianZeroOnPair P u₁ u₂ ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ := by
  have key : ∀ Q : MvPolynomial (Vertex 4) K, AllDegCandidate Q →
      rename (pairCollapse4 u₁ u₂) (topASub Q) ≠ 0 →
      ¬ WronskianZeroOnPair Q u₁ u₂ ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ := by
    intro Q hQ hA hW
    have h3 := wronskian_zero_propagate_pair hQ hpq1 hpq2 hq hr hdisj hu1 hu2 hv1 hv2 hA hW
    have h3' : WronskianZeroOnPair Q (w2Sub 0 1 (by decide)) (w2Sub 0 2 (by decide))
        ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by
      have e : (⟨lagW3 (dIdx r₂ r₁), lagW3_ne_top4V _⟩ : NonTop4) = ⟨lagW3 3, lagW3_ne_top4V 3⟩ :=
        Subtype.ext (by rw [hslot2])
      rwa [e] at h3
    exact not_wronskianZeroOnPair_N3 hQ h3'
  intro hW
  rcases not_topABSub_both_zero_on_pair h hne with hA | hB
  · exact key P h hA hW
  · exact key (invertPoly P) (allDegCandidate_invertPoly h)
      (rename_pairCollapse4_topASub_invertPoly_ne h.multiAffine hB)
      ((wronskianZeroOnPair_invertPoly_iff h.multiAffine hs1 hs2).mpr hW)

/-- `W_{lagW3 0}(P)` does not vanish identically on `{w₁₂ = w₁₃}`. -/
theorem not_wronskianZeroOnPair_w12_w13 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    ¬ WronskianZeroOnPair P (w2Sub 1 2 (by decide)) (w2Sub 1 3 (by decide))
      ⟨lagW3 0, lagW3_ne_top4V 0⟩ :=
  not_wronskianZeroOnPair_of_N3_propagate (p := 1) (q₁ := 2) (q₂ := 3) (r₁ := 4) (r₂ := 0) h
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `W_{lagW3 1}(P)` does not vanish identically on `{w₀₂ = w₀₃}`. -/
theorem not_wronskianZeroOnPair_w02_w03 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    ¬ WronskianZeroOnPair P (w2Sub 0 2 (by decide)) (w2Sub 0 3 (by decide))
      ⟨lagW3 1, lagW3_ne_top4V 1⟩ :=
  not_wronskianZeroOnPair_of_N3_propagate (p := 0) (q₁ := 2) (q₂ := 3) (r₁ := 4) (r₂ := 1) h
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `W_{lagW3 2}(P)` does not vanish identically on `{w₀₁ = w₀₃}`. -/
theorem not_wronskianZeroOnPair_w01_w03 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    ¬ WronskianZeroOnPair P (w2Sub 0 1 (by decide)) (w2Sub 0 3 (by decide))
      ⟨lagW3 2, lagW3_ne_top4V 2⟩ :=
  not_wronskianZeroOnPair_of_N3_propagate (p := 0) (q₁ := 1) (q₂ := 3) (r₁ := 4) (r₂ := 2) h
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end LevelInfHypPairTypes

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
