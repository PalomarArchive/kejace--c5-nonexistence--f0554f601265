module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorRev

/-!
# World II, Subcase S2, case (T): what remains after Corollary 4.2 (lane S2U)

**Subcase S2 is OPEN.** `HypWorldIIS2FifthTop` (case (T) of the fifth split) is reduced to the
existing residual `HypWorldIIS2FifthSing` (case (G)) and a strictly narrower residual:

* `HypWorldIIS2FifthTopPoleLine`: `Q` in S2 and in case (T), NOT in case (G), and one weight-1 line
  is a pole line at every generic pole point: there is `n` with `DA (singV n) = 0` at every
  generic pole point (`DA = layeredGradA`).

`hypWorldIIS2FifthTop_of_sing_of_poleLine`: `HypWorldIIS2FifthSing K → HypWorldIIS2FifthTopPoleLine K →
HypWorldIIS2FifthTop K`. The complement of the pole-line case outside (G) is excluded by
`S2T.false_of_caseT_of_g2_ne_zero_of_noPoleLine` (kernel-checked, no extra hypothesis), after the
density step: if (G) fails at one generic pole point and no single weight-1 line is a pole line on
the whole family, some generic pole point has both `g₂ ≠ 0` and all `DA (singV n) ≠ 0`
(`genericPole_eval_eq_zero_or_of_mul`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.Quadric.OneStep (singV)

variable {K : Type*} [Field K]

/-- **OPEN residual of S2, case (T), pole lines.** `Q` is in S2 and in case (T), not in case (G),
and for one `n` the weight-1 line in direction `n` is a pole line at every generic pole point
(`layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0`). Strictly narrower than `HypWorldIIS2FifthTop`. -/
def HypWorldIIS2FifthTopPoleLine (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ p q r : K, TopPropAt Q p q r) → wronskian2 Q = 0 →
    ¬ (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0) →
    (∃ n : Fin 4, ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0) →
    False

/-- **Case (T) of S2 reduced to case (G) and pole lines.** -/
theorem hypWorldIIS2FifthTop_of_sing_of_poleLine [IsAlgClosed K] [CharZero K]
    (hSing : HypWorldIIS2FifthSing K) (hPL : HypWorldIIS2FifthTopPoleLine K) :
    HypWorldIIS2FifthTop K := by
  classical
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hT hW2
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  by_cases hG : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4,
      Cube.weight v₂ = 2 →
        layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
          layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0
  · exact hSing Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hG
  by_cases hline : ∃ n : Fin 4, ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0
  · exact hPL Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hT hW2 hG hline
  push Not at hG hline
  obtain ⟨y₀, y₁, y₂, y₃, hgen, v₂, hv₂, hne⟩ := hG
  -- the polynomial conditions on the generic pole family
  set Mg : MvPolynomial (Fin 4) K := layeredGradAPoly Q bot4V * layeredGradBPoly Q v₂ -
    layeredGradBPoly Q bot4V * layeredGradAPoly Q v₂ with hMg
  set Mδ : Fin 4 → MvPolynomial (Fin 4) K := fun n ↦ layeredGradAPoly Q (singV n) with hMδ
  have evMg : ∀ z₀ z₁ z₂ z₃ : K, eval ![z₀, z₁, z₂, z₃] Mg =
      layeredGradA Q z₀ z₁ z₂ z₃ bot4V * layeredGradB Q z₀ z₁ z₂ z₃ v₂ -
        layeredGradB Q z₀ z₁ z₂ z₃ bot4V * layeredGradA Q z₀ z₁ z₂ z₃ v₂ := by
    intro z₀ z₁ z₂ z₃
    simp only [hMg, map_sub, map_mul, eval_layeredGradAPoly, eval_layeredGradBPoly]
  have evMδ : ∀ (n : Fin 4) (z₀ z₁ z₂ z₃ : K),
      eval ![z₀, z₁, z₂, z₃] (Mδ n) = layeredGradA Q z₀ z₁ z₂ z₃ (singV n) := by
    intro n z₀ z₁ z₂ z₃; simp only [hMδ, eval_layeredGradAPoly]
  have notAll : ∀ M : MvPolynomial (Fin 4) K, (∃ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ ∧
      eval ![z₀, z₁, z₂, z₃] M ≠ 0) →
      ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] M = 0 := by
    rintro M ⟨z₀, z₁, z₂, z₃, hz, hM⟩ hall
    exact hM (hall z₀ z₁ z₂ z₃ hz)
  have hMg' := notAll Mg ⟨y₀, y₁, y₂, y₃, hgen, by rw [evMg]; exact hne⟩
  have hMδ' : ∀ n, ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ →
      eval ![z₀, z₁, z₂, z₃] (Mδ n) = 0 := by
    intro n
    obtain ⟨z₀, z₁, z₂, z₃, hz, hzn⟩ := hline n
    exact notAll (Mδ n) ⟨z₀, z₁, z₂, z₃, hz, by rw [evMδ]; exact hzn⟩
  -- a product of polynomial functions that do not vanish on the family does not vanish on it
  have hprod2 : ∀ M₁ M₂ : MvPolynomial (Fin 4) K,
      (¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] M₁ = 0) →
      (¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ → eval ![z₀, z₁, z₂, z₃] M₂ = 0) →
      ¬ ∀ z₀ z₁ z₂ z₃ : K, GenericPoleTriple Q z₀ z₁ z₂ →
        eval ![z₀, z₁, z₂, z₃] (M₁ * M₂) = 0 := by
    intro M₁ M₂ h1 h2 hall
    rcases genericPole_eval_eq_zero_or_of_mul (P := Q) M₁ M₂
      (fun z₀ z₁ z₂ z₃ hz ↦ by rw [← map_mul]; exact hall z₀ z₁ z₂ z₃ hz) with h | h
    · exact h1 h
    · exact h2 h
  have hall := hprod2 _ _ (hprod2 _ _ (hprod2 _ _ (hprod2 _ _ hMg' (hMδ' 0)) (hMδ' 1)) (hMδ' 2))
    (hMδ' 3)
  push Not at hall
  obtain ⟨z₀, z₁, z₂, z₃, hz, hzne⟩ := hall
  simp only [map_mul] at hzne
  have h3 := right_ne_zero_of_mul hzne
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hzne)
  have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hzne))
  have h0 := right_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hzne)))
  have hgz := left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hzne)))
  rw [evMg] at hgz
  rw [evMδ] at h0 h1 h2 h3
  refine S2T.false_of_caseT_of_g2_ne_zero_of_noPoleLine hC hα hΔ hW0 hW0R hT hz v₂ hv₂ hgz
    fun n ↦ ?_
  fin_cases n
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- `HypWorldIIS2` from the residuals (G), (A) and the (T)-pole-line residual. -/
theorem hypWorldIIS2_of_sing_flat_poleLine [IsAlgClosed K] [CharZero K]
    (hG : HypWorldIIS2FifthSing K) (hA : HypWorldIIS2FifthFlat K)
    (hPL : HypWorldIIS2FifthTopPoleLine K) : HypWorldIIS2 K :=
  hypWorldIIS2_of_fifth_split (hypWorldIIS2FifthTop_of_sing_of_poleLine hG hPL) hG hA

end IntegrableSystems.BHCC.GlobalO1Branch2W2
