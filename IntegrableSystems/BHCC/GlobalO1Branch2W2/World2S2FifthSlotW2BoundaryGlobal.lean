module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthSlotW2Boundary
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthSlotN

/-!
# World II: the boundary slots 0 and 3 in global form (lane L7i)

Density forms of `topSlotPropAt_zero_of_weight2` and `topSlotPropAt_three_of_weight2` over the
generic pole family, and their consequences for the facet invariants.

* `topSlotPropAt_zero_all_or_weight2_support`: the top solve on every profile does not depend on
  slot `0`, or at every generic pole point `G = DA bot · DB − DB bot · DA` vanishes on the star of
  `0`, or on the star of `2`, or on the star of `3`, or `G` lies in the plane
  `g₀₁ = g₂₃ = 0, g₀₃ = −g₀₂, g₁₃ = −g₁₂` at every generic pole point.
* `topSlotPropAt_three_all_or_weight2_support`: the mirror statement for slot `3`.
* `weight2_support_of_clearedGradY_zero_ne_zero`, `weight2_support_of_clearedGradY_three_ne_zero`:
  with `splitRegPoly P ≠ 0` and `clearedGradY P (lagW3 0) ≠ 0` (resp. `lagW3 3`) the slot
  alternative is excluded. For the boundary pairs of the stratum `(1,1)`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (pairV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section BoundaryGlobal

variable {K : Type*} [Field K]

/-- A product of two polynomial functions, neither of which vanishes on the generic pole family,
does not vanish on the family. -/
theorem genericPole_mul_not_forall_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (M₁ M₂ : MvPolynomial (Fin 4) K)
    (h₁ : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M₁ = 0)
    (h₂ : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M₂ = 0) :
    ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      eval ![x₀, x₁, x₂, x₃] (M₁ * M₂) = 0 := by
  intro h
  rcases genericPole_eval_eq_zero_or_of_mul (P := P) M₁ M₂ (fun x₀ x₁ x₂ x₃ hg ↦ by
    have h' := h x₀ x₁ x₂ x₃ hg
    rwa [map_mul] at h') with h' | h'
  · exact h₁ h'
  · exact h₂ h'

/-- **Density step with three stars and one extra polynomial condition.** -/
private theorem slot_density_fg [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (m n₁ n₂ n₃ : Fin 4) (ℓ : MvPolynomial (Fin 4) K)
    (hpt : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
      layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0 →
      (∃ v : Vertex 4, Cube.weight v = 2 ∧ v n₁ = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0) →
      (∃ v : Vertex 4, Cube.weight v = 2 ∧ v n₂ = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0) →
      (∃ v : Vertex 4, Cube.weight v = 2 ∧ v n₃ = true ∧ layeredGradG P x₀ x₁ x₂ x₃ v ≠ 0) →
      eval ![x₀, x₁, x₂, x₃] ℓ ≠ 0 → TopSlotPropAt P x₁ x₂ x₃ m)
    (h1 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
      Cube.weight v = 2 → v n₁ = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0)
    (h2 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
      Cube.weight v = 2 → v n₂ = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0)
    (h3 : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
      Cube.weight v = 2 → v n₃ = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0)
    (hℓ : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] ℓ = 0)
    (p q r : K) : TopSlotPropAt P p q r m := by
  classical
  push Not at h1 h2 h3
  obtain ⟨a₀, a₁, a₂, a₃, hga, v₁, hw₁, hv₁, hG₁⟩ := h1
  obtain ⟨b₀, b₁, b₂, b₃, hgb, v₂, hw₂, hv₂, hG₂⟩ := h2
  obtain ⟨c₀, c₁, c₂, c₃, hgc, v₃, hw₃, hv₃, hG₃⟩ := h3
  set M₀ : MvPolynomial (Fin 4) K := layeredGradAPoly P bot4V with hM₀
  have hM₀ne : ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple P z₀ z₁ z₂ →
      eval ![z₀, z₁, z₂, z₃] M₀ = 0 := by
    intro h0
    obtain ⟨t₀, ht₀⟩ := exists_layeredGradA_bot_ne_zero_of_genericPoleTriple hMA hΔ hW0R hga
    exact ht₀ (by rw [← eval_layeredGradAPoly]; exact h0 _ _ _ t₀ hga)
  have hne (v : Vertex 4) {y₀ y₁ y₂ y₃ : K} (hg : GenericPoleTriple P y₀ y₁ y₂)
      (hG : layeredGradG P y₀ y₁ y₂ y₃ v ≠ 0) :
      ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple P z₀ z₁ z₂ →
        eval ![z₀, z₁, z₂, z₃] (layeredGradGPoly P v) = 0 := fun h0 ↦
    hG (by rw [← eval_layeredGradGPoly]; exact h0 _ _ _ _ hg)
  have hMne := genericPole_mul_not_forall_eq_zero (P := P) _ _
    (genericPole_mul_not_forall_eq_zero (P := P) _ _
      (genericPole_mul_not_forall_eq_zero (P := P) _ _
        (genericPole_mul_not_forall_eq_zero (P := P) _ _ hM₀ne (hne v₁ hga hG₁))
        (hne v₂ hgb hG₂)) (hne v₃ hgc hG₃)) hℓ
  push Not at hMne
  obtain ⟨z₀, z₁, z₂, z₃, hgz, hMz⟩ := hMne
  refine topSlotPropAt_all_of_genericPole m _ (fun w₀ w₁ w₂ w₃ hg hMw ↦ ?_) hgz hMz p q r
  rw [map_mul, map_mul, map_mul, map_mul, hM₀, eval_layeredGradAPoly, eval_layeredGradGPoly,
    eval_layeredGradGPoly, eval_layeredGradGPoly] at hMw
  have h4 := left_ne_zero_of_mul hMw
  have h3' := left_ne_zero_of_mul h4
  have h2' := left_ne_zero_of_mul h3'
  exact hpt w₀ w₁ w₂ w₃ hg (left_ne_zero_of_mul h2') ⟨v₁, hw₁, hv₁, right_ne_zero_of_mul h2'⟩
    ⟨v₂, hw₂, hv₂, right_ne_zero_of_mul h3'⟩ ⟨v₃, hw₃, hv₃, right_ne_zero_of_mul h4⟩
    (right_ne_zero_of_mul hMw)

/-- **Slot 0, global form.** In World II: the top solve on every profile does not depend on
slot `0`, or at every generic pole point `G` vanishes on the weight-2 vertices through `0`, or
through `2`, or through `3`, or `G` lies in the plane `g₀₁ = g₂₃ = 0`, `g₀₃ = −g₀₂`,
`g₁₃ = −g₁₂` at every generic pole point. -/
theorem topSlotPropAt_zero_all_or_weight2_support [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0) :
    (∀ p q r : K, TopSlotPropAt P p q r 0) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 0 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 2 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 3 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
        layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 1) = 0 ∧ layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) = 0 ∧
        layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 3) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 2) ∧
        layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2) := by
  classical
  by_cases h1 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
      Cube.weight v = 2 → v 0 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
      Cube.weight v = 2 → v 2 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
      Cube.weight v = 2 → v 3 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  -- the four polynomials that cut out the plane
  set ℓ₁ : MvPolynomial (Fin 4) K := layeredGradGPoly P (pairV 0 1) with hℓ₁
  set ℓ₂ : MvPolynomial (Fin 4) K := layeredGradGPoly P (pairV 2 3) with hℓ₂
  set ℓ₃ : MvPolynomial (Fin 4) K :=
    layeredGradGPoly P (pairV 0 3) + layeredGradGPoly P (pairV 0 2) with hℓ₃
  set ℓ₄ : MvPolynomial (Fin 4) K :=
    layeredGradGPoly P (pairV 1 3) + layeredGradGPoly P (pairV 1 2) with hℓ₄
  have hstep (ℓ : MvPolynomial (Fin 4) K)
      (hℓL : ∀ x₀ x₁ x₂ x₃ : K, eval ![x₀, x₁, x₂, x₃] ℓ ≠ 0 →
        ¬ (layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 1) = 0 ∧
          layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) = 0 ∧
          layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 3) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 2) ∧
          layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2)))
      (hℓ : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
        eval ![x₀, x₁, x₂, x₃] ℓ = 0) : ∀ p q r : K, TopSlotPropAt P p q r 0 :=
    slot_density_fg hMA hΔ hW0R 0 0 2 3 ℓ (fun x₀ x₁ x₂ x₃ hg hα a b c hl ↦ by
      have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
      exact topSlotPropAt_zero_of_weight2 hMA x₀ x₁ x₂ x₃
        (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃)
        (hcross _ _) hα a b c (hℓL x₀ x₁ x₂ x₃ hl)) h1 h2 h3 hℓ
  by_cases e1 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] ℓ₁ = 0
  · by_cases e2 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
        eval ![x₀, x₁, x₂, x₃] ℓ₂ = 0
    · by_cases e3 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
          eval ![x₀, x₁, x₂, x₃] ℓ₃ = 0
      · by_cases e4 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
            eval ![x₀, x₁, x₂, x₃] ℓ₄ = 0
        · refine Or.inr (Or.inr (Or.inr (Or.inr fun x₀ x₁ x₂ x₃ hg ↦ ?_)))
          have a1 := e1 x₀ x₁ x₂ x₃ hg
          have a2 := e2 x₀ x₁ x₂ x₃ hg
          have a3 := e3 x₀ x₁ x₂ x₃ hg
          have a4 := e4 x₀ x₁ x₂ x₃ hg
          simp only [hℓ₁, hℓ₂, hℓ₃, hℓ₄, map_add, eval_layeredGradGPoly] at a1 a2 a3 a4
          exact ⟨a1, a2, eq_neg_of_add_eq_zero_left a3, eq_neg_of_add_eq_zero_left a4⟩
        · exact Or.inl (hstep ℓ₄ (fun x₀ x₁ x₂ x₃ hl hc ↦ hl (by
            simp only [hℓ₄, map_add, eval_layeredGradGPoly]
            rw [hc.2.2.2]; ring)) e4)
      · exact Or.inl (hstep ℓ₃ (fun x₀ x₁ x₂ x₃ hl hc ↦ hl (by
          simp only [hℓ₃, map_add, eval_layeredGradGPoly]
          rw [hc.2.2.1]; ring)) e3)
    · exact Or.inl (hstep ℓ₂ (fun x₀ x₁ x₂ x₃ hl hc ↦ hl (by
        rw [hℓ₂, eval_layeredGradGPoly]; exact hc.2.1)) e2)
  · exact Or.inl (hstep ℓ₁ (fun x₀ x₁ x₂ x₃ hl hc ↦ hl (by
      rw [hℓ₁, eval_layeredGradGPoly]; exact hc.1)) e1)

/-- **Slot 3, global form.** In World II: the top solve on every profile does not depend on
slot `3`, or at every generic pole point `G` vanishes on the weight-2 vertices through `3`, or
through `1`, or through `0`, or `G` lies in the plane `g₀₁ = g₂₃ = 0`, `g₀₃ = −g₁₃`,
`g₀₂ = −g₁₂` at every generic pole point. -/
theorem topSlotPropAt_three_all_or_weight2_support [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0) :
    (∀ p q r : K, TopSlotPropAt P p q r 3) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 3 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 1 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 0 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
        layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 1) = 0 ∧ layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) = 0 ∧
        layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 3) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) ∧
        layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 2) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2) := by
  classical
  by_cases h1 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
      Cube.weight v = 2 → v 3 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
      Cube.weight v = 2 → v 1 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4,
      Cube.weight v = 2 → v 0 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  set ℓ₁ : MvPolynomial (Fin 4) K := layeredGradGPoly P (pairV 0 1) with hℓ₁
  set ℓ₂ : MvPolynomial (Fin 4) K := layeredGradGPoly P (pairV 2 3) with hℓ₂
  set ℓ₃ : MvPolynomial (Fin 4) K :=
    layeredGradGPoly P (pairV 0 3) + layeredGradGPoly P (pairV 1 3) with hℓ₃
  set ℓ₄ : MvPolynomial (Fin 4) K :=
    layeredGradGPoly P (pairV 0 2) + layeredGradGPoly P (pairV 1 2) with hℓ₄
  have hstep (ℓ : MvPolynomial (Fin 4) K)
      (hℓL : ∀ x₀ x₁ x₂ x₃ : K, eval ![x₀, x₁, x₂, x₃] ℓ ≠ 0 →
        ¬ (layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 1) = 0 ∧
          layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) = 0 ∧
          layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 3) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) ∧
          layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 2) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2)))
      (hℓ : ¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
        eval ![x₀, x₁, x₂, x₃] ℓ = 0) : ∀ p q r : K, TopSlotPropAt P p q r 3 :=
    slot_density_fg hMA hΔ hW0R 3 3 1 0 ℓ (fun x₀ x₁ x₂ x₃ hg hα a b c hl ↦ by
      have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
      exact topSlotPropAt_three_of_weight2 hMA x₀ x₁ x₂ x₃
        (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃)
        (hcross _ _) hα a b c (hℓL x₀ x₁ x₂ x₃ hl)) h1 h2 h3 hℓ
  by_cases e1 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] ℓ₁ = 0
  · by_cases e2 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
        eval ![x₀, x₁, x₂, x₃] ℓ₂ = 0
    · by_cases e3 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
          eval ![x₀, x₁, x₂, x₃] ℓ₃ = 0
      · by_cases e4 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
            eval ![x₀, x₁, x₂, x₃] ℓ₄ = 0
        · refine Or.inr (Or.inr (Or.inr (Or.inr fun x₀ x₁ x₂ x₃ hg ↦ ?_)))
          have a1 := e1 x₀ x₁ x₂ x₃ hg
          have a2 := e2 x₀ x₁ x₂ x₃ hg
          have a3 := e3 x₀ x₁ x₂ x₃ hg
          have a4 := e4 x₀ x₁ x₂ x₃ hg
          simp only [hℓ₁, hℓ₂, hℓ₃, hℓ₄, map_add, eval_layeredGradGPoly] at a1 a2 a3 a4
          exact ⟨a1, a2, eq_neg_of_add_eq_zero_left a3, eq_neg_of_add_eq_zero_left a4⟩
        · exact Or.inl (hstep ℓ₄ (fun x₀ x₁ x₂ x₃ hl hc ↦ hl (by
            simp only [hℓ₄, map_add, eval_layeredGradGPoly]
            rw [hc.2.2.2]; ring)) e4)
      · exact Or.inl (hstep ℓ₃ (fun x₀ x₁ x₂ x₃ hl hc ↦ hl (by
          simp only [hℓ₃, map_add, eval_layeredGradGPoly]
          rw [hc.2.2.1]; ring)) e3)
    · exact Or.inl (hstep ℓ₂ (fun x₀ x₁ x₂ x₃ hl hc ↦ hl (by
        rw [hℓ₂, eval_layeredGradGPoly]; exact hc.2.1)) e2)
  · exact Or.inl (hstep ℓ₁ (fun x₀ x₁ x₂ x₃ hl hc ↦ hl (by
      rw [hℓ₁, eval_layeredGradGPoly]; exact hc.1)) e1)

/-- **Slot 0 alive.** In World II with `splitRegPoly P ≠ 0` and `clearedGradY P (lagW3 0) ≠ 0`,
the slot alternative of `topSlotPropAt_zero_all_or_weight2_support` is excluded. -/
theorem weight2_support_of_clearedGradY_zero_ne_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hreg : splitRegPoly P ≠ 0) (hN : clearedGradY P (lagW3 0) ≠ 0) :
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 0 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 2 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 3 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
        layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 1) = 0 ∧ layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) = 0 ∧
        layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 3) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 2) ∧
        layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2) :=
  (topSlotPropAt_zero_all_or_weight2_support hMA hcross hΔ hW0R).resolve_left fun hT ↦
    hN (clearedGradY_lagW3_eq_zero_of_topSlotPropAt hMA hΔ hreg 0 hT)

/-- **Slot 3 alive.** In World II with `splitRegPoly P ≠ 0` and `clearedGradY P (lagW3 3) ≠ 0`,
the slot alternative of `topSlotPropAt_three_all_or_weight2_support` is excluded. -/
theorem weight2_support_of_clearedGradY_three_ne_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hreg : splitRegPoly P ≠ 0) (hN : clearedGradY P (lagW3 3) ≠ 0) :
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 3 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 1 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ v : Vertex 4, Cube.weight v = 2 →
        v 0 = true → layeredGradG P x₀ x₁ x₂ x₃ v = 0) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ →
        layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 1) = 0 ∧ layeredGradG P x₀ x₁ x₂ x₃ (pairV 2 3) = 0 ∧
        layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 3) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 3) ∧
        layeredGradG P x₀ x₁ x₂ x₃ (pairV 0 2) = -layeredGradG P x₀ x₁ x₂ x₃ (pairV 1 2) :=
  (topSlotPropAt_three_all_or_weight2_support hMA hcross hΔ hW0R).resolve_left fun hT ↦
    hN (clearedGradY_lagW3_eq_zero_of_topSlotPropAt hMA hΔ hreg 3 hT)

end BoundaryGlobal

end IntegrableSystems.BHCC.GlobalO1Branch2W2
