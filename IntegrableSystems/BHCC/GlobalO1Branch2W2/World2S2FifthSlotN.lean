module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthSlotW2

/-!
# World II: slot independence and the weight-3 gradient at regular layered zeros (lane L7i)

A bridge from the slot statements of `World2S2FifthSlotW2` to the facet-case invariants
`clearedGradX`, `clearedGradY` (the set `N(Q) = {n : clearedGradY Q (lagW3 n) ≠ 0}`).

* `eval_splitProfX_pderiv_lagW3_eq_zero_of_topSlotPropAt`: if the top solve on the profile
  `(x 0, x 1, x 2)` does not depend on slot `m`, then `∂P/∂X_{lagW3 m}` vanishes at the layered zero
  `(x₀, x₁, x₂, x₃, x₄)`.
* `clearedGradY_lagW3_eq_zero_of_topSlotPropAt`: slot independence at every triple gives
  `clearedGradY P (lagW3 m) = 0`.
* `weight2_stars_of_clearedGradY_one_ne_zero`, `weight2_stars_of_clearedGradY_two_ne_zero`: in
  World II with `splitRegPoly P ≠ 0` and `clearedGradY P (lagW3 1) ≠ 0` (resp. `lagW3 2`), the
  vector `G = DA bot · DB − DB bot · DA` vanishes on a star of weight-2 vertices at every generic
  pole point. For the stratum `(1,1)` with `n₀ ∈ {1, 2}`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section SlotGrad

variable {K : Type*} [Field K]

private theorem topProfile_update_w3_fn (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z : K) (n : Fin 4)
    (c : K) :
    topProfile x₀ x₁ x₂ (update y n c) z = update (topProfile x₀ x₁ x₂ y z) (lagW3 n) c := by
  funext v
  by_cases hv : v = lagW3 n
  · subst hv
    have hw : Cube.weight (lagW3 n) = 3 := by revert n; decide
    simp [topProfile, hw, lagW3Idx_lagW3]
  · rw [update_of_ne hv]
    unfold topProfile
    by_cases hw : Cube.weight v = 3
    · have hne : lagW3Idx v ≠ n := fun h ↦ hv (by rw [← h, lagW3_lagW3Idx hw])
      simp [hw, update_of_ne hne]
    · simp [hw]

/-- **Slot independence kills the slot derivative at a regular layered zero.** -/
theorem eval_splitProfX_pderiv_lagW3_eq_zero_of_topSlotPropAt {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hreg : IsSplitRegular P x)
    (m : Fin 4) (h : TopSlotPropAt P (x 0) (x 1) (x 2) m) :
    eval (splitProfX P x) (pderiv (lagW3 m) P) = 0 := by
  classical
  set z : K := x4Val P x with hz
  set y₀ : Fin 4 → K := fun _ ↦ x 3 with hy₀
  have hX : splitProfX P x = topProfile (x 0) (x 1) (x 2) y₀ z := by
    rw [splitProfX_eq_weightFin5, hy₀, topProfile_diag]
  have hzero : z * eval y₀ (topA P (x 0) (x 1) (x 2)) + eval y₀ (topB P (x 0) (x 1) (x 2)) = 0 := by
    rw [← eval_topProfile_eq hMA, ← hX]
    exact eval_splitProfX_eq_zero hMA hΔ hreg.1
  have hAne : eval y₀ (topA P (x 0) (x 1) (x 2)) ≠ 0 := by
    rw [hy₀, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1]
    have hx : (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x := by
      funext i; fin_cases i <;> rfl
    rw [hx]
    exact hreg.2.2.1
  have hval (c : K) : eval (update (splitProfX P x) (lagW3 m) c) P = 0 := by
    rw [hX, ← topProfile_update_w3_fn, eval_topProfile_eq hMA]
    have hs := h y₀ c
    have hprod : eval y₀ (topA P (x 0) (x 1) (x 2)) *
        (z * eval (update y₀ m c) (topA P (x 0) (x 1) (x 2)) +
          eval (update y₀ m c) (topB P (x 0) (x 1) (x 2))) = 0 := by
      linear_combination hs + eval (update y₀ m c) (topA P (x 0) (x 1) (x 2)) * hzero
    exact (mul_eq_zero.mp hprod).resolve_left hAne
  have h1 := eval_update_of_degreeOf_le_one (hMA (lagW3 m)) (splitProfX P x) 1
  rw [hval 1, hval 0] at h1
  linear_combination -h1

/-- Slot independence at every triple gives `clearedGradX P (lagW3 m) = 0`. -/
theorem clearedGradX_lagW3_eq_zero_of_topSlotPropAt [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0) (m : Fin 4)
    (h : ∀ p q r : K, TopSlotPropAt P p q r m) : clearedGradX P (lagW3 m) = 0 :=
  (clearedGradX_eq_zero_iff_eval_split hreg (lagW3 m)).mpr fun x hx ↦
    eval_splitProfX_pderiv_lagW3_eq_zero_of_topSlotPropAt hMA hΔ hx m (h _ _ _)

/-- Slot independence at every triple gives `clearedGradY P (lagW3 m) = 0`: slot `m` is not in
`N(P)`. -/
theorem clearedGradY_lagW3_eq_zero_of_topSlotPropAt [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0) (m : Fin 4)
    (h : ∀ p q r : K, TopSlotPropAt P p q r m) : clearedGradY P (lagW3 m) = 0 :=
  clearedGradY_eq_zero_of_clearedGradX_eq_zero
    (clearedGradX_lagW3_eq_zero_of_topSlotPropAt hMA hΔ hreg m h)

/-- **Slot 1 alive.** In World II with `splitRegPoly P ≠ 0` and `clearedGradY P (lagW3 1) ≠ 0`:
`G` vanishes on the weight-2 vertices through `1` at every generic pole point, or on the weight-2
vertices through `3` at every generic pole point. -/
theorem weight2_stars_of_clearedGradY_one_ne_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hreg : splitRegPoly P ≠ 0) (hN : clearedGradY P (lagW3 1) ≠ 0) :
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 1 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 3 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0 :=
  (topSlotPropAt_one_all_or_weight2_support hMA hcross hΔ hW0R).resolve_left fun hT ↦
    hN (clearedGradY_lagW3_eq_zero_of_topSlotPropAt hMA hΔ hreg 1 hT)

/-- **Slot 2 alive.** In World II with `splitRegPoly P ≠ 0` and `clearedGradY P (lagW3 2) ≠ 0`:
`G` vanishes on the weight-2 vertices through `2` at every generic pole point, or on the weight-2
vertices through `0` at every generic pole point. -/
theorem weight2_stars_of_clearedGradY_two_ne_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hreg : splitRegPoly P ≠ 0) (hN : clearedGradY P (lagW3 2) ≠ 0) :
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 2 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 0 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0 :=
  (topSlotPropAt_two_all_or_weight2_support hMA hcross hΔ hW0R).resolve_left fun hT ↦
    hN (clearedGradY_lagW3_eq_zero_of_topSlotPropAt hMA hΔ hreg 2 hT)

end SlotGrad

end IntegrableSystems.BHCC.GlobalO1Branch2W2
