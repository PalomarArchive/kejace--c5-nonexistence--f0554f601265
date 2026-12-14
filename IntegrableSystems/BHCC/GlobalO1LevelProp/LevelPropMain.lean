module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.ExactTopPropExclude

/-!
# O1 Branch II Subcase II.1 — Proportional & One-Sided Vanishing Strata Exclusion (`LevelPropMain.lean`)

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms!

Entry point for `IntegrableSystems.BHCC.GlobalO1LevelProp`. Closes ALL FOUR proportional &
one-sided vanishing strata of `GlobalO1LevelIdeal.LevelIdealMain.allDegCandidate_levelIdeal_stratification`
across ALL degrees `d ≤ 16` over any field `K` of characteristic zero:
- **Stratum 1 (`(2,2)`-prop):** `not_stratum1_of_allDegCandidate`, `not_stratum1_of_isBHCCPoly`
- **Stratum 2 (`(1,1)`-prop):** `not_stratum2_of_allDegCandidate`, `not_stratum2_of_isBHCCPoly`
- **Stratum 5a (`(·,∞)`):** `not_stratum5a_of_allDegCandidate`, `not_stratum5a_of_isBHCCPoly`
- **Stratum 5b (`(∞,·)`):** `not_stratum5b_of_allDegCandidate`, `not_stratum5b_of_isBHCCPoly`

And exports the combined reduction theorems directly from `allDegCandidate_levelIdeal_stratification`:
- `allDegCandidate_levelIdeal_implies_stratum5c`
- `isBHCCPoly_levelIdeal_implies_stratum5c`
reducing EVERY `AllDegCandidate P` / `IsBHCCPoly P` on the 4D Level Ideal (`layerPoly P = 0`)
unconditionally to Stratum 5c (`topA ≡ 0 ∧ topB ≡ 0`, i.e., `P ∈ I_{1,2}`)!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section LevelPropMain

variable {K : Type*} [Field K]

/-! ### Exact Disjunct Exclusions for `IsBHCCPoly P` (matching `allDegCandidate_levelIdeal_stratification`) -/

/-- **Stratum 1 (`(2,2)`-prop) Exclusion for `IsBHCCPoly P`** (exact disjunct 1 of
`allDegCandidate_levelIdeal_stratification`). -/
theorem not_stratum1_of_isBHCCPoly [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : IsBHCCPoly P) (hL : layerPoly P = 0)
    (h1 : (∀ x₀ x₁ x₂ x₃ m, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m = 0) ∧
          (∀ x₀ x₁ x₂ x₃ m, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0) ∧
          (∃ x₀ x₁ x₂, topA P x₀ x₁ x₂ ≠ 0) ∧ (∃ x₀ x₁ x₂, topB P x₀ x₁ x₂ ≠ 0) ∧
          (∀ x₀ x₁ x₂ y w, eval y (topB P x₀ x₁ x₂) * eval w (topA P x₀ x₁ x₂) =
            eval w (topB P x₀ x₁ x₂) * eval y (topA P x₀ x₁ x₂))) : False :=
  not_stratum1_of_allDegCandidate (allDegCandidate_of_isBHCCPoly h).1 hL h1.2.2.1 h1.2.2.2.2

/-- **Stratum 2 (`(1,1)`-prop) Exclusion for `IsBHCCPoly P`** (exact disjunct 2 of
`allDegCandidate_levelIdeal_stratification`). -/
theorem not_stratum2_of_isBHCCPoly [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : IsBHCCPoly P) (hL : layerPoly P = 0)
    (h2 : (∃ x₀ x₁ x₂ x₃ m, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m ≠ 0) ∧
          (∃ x₀ x₁ x₂ x₃ m, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m ≠ 0) ∧
          (∀ x₀ x₁ x₂ x₃ m₁ m₂,
            diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₁ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₂ =
            diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₂ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₁)) : False :=
  not_stratum2_of_allDegCandidate (allDegCandidate_of_isBHCCPoly h).1 hL h2.1 h2.2.2

/-- **Stratum 5a (`topB ≡ 0, topA ≢ 0`) Exclusion for `IsBHCCPoly P`** (exact disjunct 3 of
`allDegCandidate_levelIdeal_stratification`). -/
theorem not_stratum5a_of_isBHCCPoly [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : IsBHCCPoly P) (hL : layerPoly P = 0)
    (h5a : (∀ x₀ x₁ x₂, topB P x₀ x₁ x₂ = 0) ∧
           (∃ x₀ x₁ x₂, topA P x₀ x₁ x₂ ≠ 0 ∧
             ∀ w v : Fin 6 → K, eval w (midB P x₁ x₂ 0) * eval v (midA P x₁ x₂ 0) =
               eval v (midB P x₁ x₂ 0) * eval w (midA P x₁ x₂ 0))) : False :=
  let ⟨x₀, x₁, x₂, hne, _⟩ := h5a.2
  not_stratum5a_of_allDegCandidate (allDegCandidate_of_isBHCCPoly h).1 hL h5a.1 ⟨x₀, x₁, x₂, hne⟩

/-- **Stratum 5b (`topA ≡ 0, topB ≢ 0`) Exclusion for `IsBHCCPoly P`** (exact disjunct 4 of
`allDegCandidate_levelIdeal_stratification`). -/
theorem not_stratum5b_of_isBHCCPoly [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : IsBHCCPoly P) (hL : layerPoly P = 0)
    (h5b : (∀ x₀ x₁ x₂, topA P x₀ x₁ x₂ = 0) ∧
           (∃ x₀ x₁ x₂, topA (invertPoly P) x₀ x₁ x₂ ≠ 0 ∧
             ∀ w v : Fin 6 → K, eval w (midB (invertPoly P) x₁ x₂ 0) * eval v (midA (invertPoly P) x₁ x₂ 0) =
               eval v (midB (invertPoly P) x₁ x₂ 0) * eval w (midA (invertPoly P) x₁ x₂ 0))) : False :=
  let ⟨x₀, x₁, x₂, hne, _⟩ := h5b.2
  not_stratum5b_of_allDegCandidate (allDegCandidate_of_isBHCCPoly h).1 hL h5b.1 ⟨x₀, x₁, x₂, hne⟩

/-! ### Combined Reduction of the Entire 4D Level Ideal (`layerPoly P = 0`) to Stratum 5c -/

/-- **Complete Reduction of `layerPoly P = 0` to Stratum 5c (`topA ≡ 0 ∧ topB ≡ 0`)** for EVERY
`AllDegCandidate P` in ALL degrees `d ≤ 16` over any field `K` of characteristic zero! -/
theorem allDegCandidate_levelIdeal_implies_stratum5c [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0) :
    (∀ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ = 0) ∧ (∀ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ = 0) := by
  rcases allDegCandidate_levelIdeal_stratification h hL with h1 | h2 | h5a | h5b | h5c
  · exact False.elim (not_stratum1_of_allDegCandidate h hL h1.2.2.1 h1.2.2.2.2)
  · exact False.elim (not_stratum2_of_allDegCandidate h hL h2.1 h2.2.2)
  · obtain ⟨hB0, x₀, x₁, x₂, hAne, _⟩ := h5a
    exact False.elim (not_stratum5a_of_allDegCandidate h hL hB0 ⟨x₀, x₁, x₂, hAne⟩)
  · obtain ⟨hA0, x₀, x₁, x₂, hAine, _⟩ := h5b
    exact False.elim (not_stratum5b_of_allDegCandidate h hL hA0 ⟨x₀, x₁, x₂, hAine⟩)
  · exact h5c

/-- **Complete Reduction of `layerPoly P = 0` to Stratum 5c (`topA ≡ 0 ∧ topB ≡ 0`)** for EVERY
`IsBHCCPoly P` in ALL degrees `d ≤ 16` over any algebraically closed field `K` of characteristic zero! -/
theorem isBHCCPoly_levelIdeal_implies_stratum5c [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) (hL : layerPoly P = 0) :
    (∀ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ = 0) ∧ (∀ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ = 0) :=
  allDegCandidate_levelIdeal_implies_stratum5c (allDegCandidate_of_isBHCCPoly h).1 hL

end LevelPropMain

end IntegrableSystems.BHCC.GlobalO1LevelProp
