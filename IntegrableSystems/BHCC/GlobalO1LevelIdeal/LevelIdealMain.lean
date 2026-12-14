module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.ZeroPoleKillers

/-!
# Master Unification: Branch II Subcase II.1 (`layerPoly P = 0`) in All Degrees `d ≤ 16`

This module unifies the pure-kernel Lean 4 results of `GlobalO1LevelIdeal` into:

1. **`LevelIdealConstraints P`**: the full package of unconditional arbitrary-degree (`d ≤ 16`)
   constraints holding for ANY multiaffine `P` over a characteristic-zero field `K` satisfying
   `∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0` and `layerPoly P = 0`:
   - Order-1 balanced non-proportional exclusion (`diagTaylor1_proportional`);
   - Order-2 balanced non-proportional exclusion (`orderTwo_proportional`);
   - Case A3-exact & Case B1 weight-2 collapse (`midAB_collapse_of_top_proportional`);
   - Case A2 asymmetric pole leading-order vanishing dichotomy (`pole_dichotomy`).
2. **`allDegCandidate_levelIdeal_five_orbit`** & **`isBHCCPoly_levelIdeal_five_orbit`**:
   For EVERY `AllDegCandidate P` (and EVERY `IsBHCCPoly P` over `[IsAlgClosed K] [CharZero K]`)
   of arbitrary degree `d ≤ 16` with `layerPoly P = 0`, `LevelIdealConstraints` holds
   simultaneously across the full 5-orbit:
   - `P` itself,
   - `complementPoly P` (corner reversal `REV`),
   - `invertPoly P` (common multiaffine inversion `INV`),
   - `homogSqPart P.totalDegree P` (highest homogeneous part),
   - `homogSqPart m P` (lowest homogeneous part whenever `∀ k < m, homogSqPart k P = 0`).
3. **Complete Unconditional Exclusion of Strata 3 & 4 (`(2, 1)` & `(1, 2)` Asymmetric Pole/Zero)**:
   - `not_zero_regime` (`(1, 2)` Asymmetric Zero → `False` for all `d ≤ 16`);
   - `not_pole_regime` (`(2, 1)` Asymmetric Pole → `False` for all `d ≤ 16`).
4. **`allDegCandidate_levelIdeal_stratification`**:
   Complete exhaustive classification of `layerPoly P = 0` across all degrees `d ≤ 16`,
   with BOTH balanced non-proportional regimes (`(1, 1)` non-prop and `(2, 2)` non-prop) AND
   BOTH asymmetric pole/zero regimes (`(2, 1)` and `(1, 2)`) unconditionally eliminated,
   leaving only the proportional and vanishing-weight-3 strata (`(2,2)`-prop, `(1,1)`-prop,
   `topB ≡ 0 ∧ topA ≢ 0`, `topA ≡ 0 ∧ topB ≢ 0`, and `topA ≡ 0 ∧ topB ≡ 0`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

section MasterPackage

variable {K : Type*} [Field K] [CharZero K]

/-- Bundled unconditional all-degree (`d ≤ 16`) constraints for any multiaffine polynomial `P`
satisfying `crossPoly4 = 0` and `layerPoly P = 0` over a characteristic-zero field `K`. -/
structure LevelIdealConstraints (P : MvPolynomial (Vertex 4) K) : Prop where
  /-- **Order-1 Balanced Exclusion:** all `2 × 2` minors of `(diagTaylor1Vec topA, diagTaylor1Vec topB)`
  vanish identically at every `(x₀, x₁, x₂, x₃) ∈ K⁴`. -/
  diagTaylor1_proportional :
    ∀ (x₀ x₁ x₂ x₃ : K) (m₁ m₂ : Fin 4),
      diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₁ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₂ =
      diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₂ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₁
  /-- **Order-2 Balanced Exclusion:** if both `topA` and `topB` have diagonal order `≥ 2`,
  then `topB` and `topA` are identically proportional on all of `K⁴` for all `(x₀, x₁, x₂) ∈ K³`. -/
  orderTwo_proportional :
    (∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m = 0) →
    (∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0) →
    ∀ (x₀ x₁ x₂ : K) (y w : Fin 4 → K),
      eval y (topB P x₀ x₁ x₂) * eval w (topA P x₀ x₁ x₂) =
      eval w (topB P x₀ x₁ x₂) * eval y (topA P x₀ x₁ x₂)
  /-- **Case A3-Exact / Case B1 Weight-2 Collapse:** whenever `topA ≠ 0` and `topB = -c · topA`
  at `(x₀, x₁, x₂)`, the 6-variable weight-2 restrictions `midB P x₁ x₂ c` and `midA P x₁ x₂ c`
  are identically proportional on all of `K⁶`. -/
  midAB_collapse_of_top_proportional :
    ∀ {x₀ x₁ x₂ c : K},
      topA P x₀ x₁ x₂ ≠ 0 →
      topB P x₀ x₁ x₂ = C (-c) * topA P x₀ x₁ x₂ →
      ∀ w v : Fin 6 → K,
        eval w (midB P x₁ x₂ c) * eval v (midA P x₁ x₂ c) =
        eval v (midB P x₁ x₂ c) * eval w (midA P x₁ x₂ c)
  /-- **Case A2 Pole Leading-Order Dichotomy:** in the asymmetric pole regime (`r_A = 2, r_B = 1`),
  at every `(x₁, x₂, x₃) ∈ K³`, either the 4-fold weight-3 coefficient of `topB` vanishes or all
  six `(weight-2 × 4-weight-3 × top4V)` couplings vanish. -/
  pole_dichotomy :
    (∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m = 0) →
    (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0) →
    (∃ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m ≠ 0) →
    ∀ (x₁ x₂ x₃ : K),
      (topB P x₁ x₂ x₃).coeff (sqExp4 Finset.univ) = 0 ∨
      ∀ s : Fin 6, w2w3TopDeriv P x₁ x₂ x₃ s = 0

/-- Every multiaffine polynomial `P` of arbitrary degree `d ≤ 16` over a characteristic-zero field
with `∀ i, crossPoly4 (polyFn P) i 0 = 0` and `layerPoly P = 0` satisfies `LevelIdealConstraints P`. -/
theorem levelIdealConstraints_of_crossPoly4 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (hL : layerPoly P = 0) :
    LevelIdealConstraints P where
  diagTaylor1_proportional := diagTaylor1_proportional_of_layerPoly_eq_zero hMA hcross hL
  orderTwo_proportional := topAB_proportional_of_orderTwo hMA hcross hL
  midAB_collapse_of_top_proportional := midAB_proportional_of_top_proportional hMA hcross
  pole_dichotomy := pole_deg4_or_w2w3_vanish hMA hcross hL

/-- **5-Orbit All-Degree Level-Ideal Master Theorem (`d ≤ 16`)**:
For EVERY `AllDegCandidate P` of arbitrary degree `d ≤ 16` over a characteristic-zero field `K`
satisfying `layerPoly P = 0`, `LevelIdealConstraints` holds SIMULTANEOUSLY for:
1. `P` itself,
2. `complementPoly P` (corner reversal `REV`),
3. `invertPoly P` (common multiaffine inversion `INV`),
4. `homogSqPart P.totalDegree P` (highest homogeneous part), and
5. `homogSqPart m P` (lowest homogeneous part, for every `m` with `∀ k < m, homogSqPart k P = 0`)! -/
theorem allDegCandidate_levelIdeal_five_orbit {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0) :
    LevelIdealConstraints P ∧
    LevelIdealConstraints (complementPoly P) ∧
    LevelIdealConstraints (invertPoly P) ∧
    LevelIdealConstraints (homogSqPart P.totalDegree P) ∧
    (∀ m ≤ 16, (∀ k < m, homogSqPart k P = 0) → LevelIdealConstraints (homogSqPart m P)) := by
  have hcrossP : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0 := fun i ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent i 0
  have hREV := allDegCandidate_complementPoly h
  have hcrossREV : ∀ i : Fin 5, crossPoly4 (polyFn (complementPoly P)) i 0 = 0 := fun i ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hREV.multiAffine) hREV.consistent i 0
  have hcrossINV : ∀ i : Fin 5, crossPoly4 (polyFn (invertPoly P)) i 0 = 0 :=
    crossPoly4_invertPoly_of_allDegCandidate h
  have hcrossTop : ∀ i : Fin 5, crossPoly4 (polyFn (homogSqPart P.totalDegree P)) i 0 = 0 :=
    crossPoly4_topHomog_eq_zero h.multiAffine h.irreducible h.consistent
  refine ⟨levelIdealConstraints_of_crossPoly4 h.multiAffine hcrossP hL,
    levelIdealConstraints_of_crossPoly4 hREV.multiAffine hcrossREV (layerPoly_complementPoly_eq_zero hL),
    levelIdealConstraints_of_crossPoly4 (isMultiAffine_invertPoly P) hcrossINV
      (layerPoly_invertPoly_eq_zero h.multiAffine hL),
    levelIdealConstraints_of_crossPoly4 (degreeOf_homogSqPart_le_one P.totalDegree P) hcrossTop
      (layerPoly_homogSqPart_eq_zero h.multiAffine hL P.totalDegree),
    fun m hm16 hm ↦ levelIdealConstraints_of_crossPoly4 (degreeOf_homogSqPart_le_one m P)
      (crossPoly4_lowHomog_eq_zero h.multiAffine h.irreducible h.consistent hm16 hm)
      (layerPoly_homogSqPart_eq_zero h.multiAffine hL m)⟩

/-- Direct corollary for every `IsBHCCPoly P` over an algebraically closed characteristic-zero field! -/
theorem isBHCCPoly_levelIdeal_five_orbit [IsAlgClosed K] {P : MvPolynomial (Vertex 4) K}
    (h : IsBHCCPoly P) (hL : layerPoly P = 0) :
    LevelIdealConstraints P ∧
    LevelIdealConstraints (complementPoly P) ∧
    LevelIdealConstraints (invertPoly P) ∧
    LevelIdealConstraints (homogSqPart P.totalDegree P) ∧
    (∀ m ≤ 16, (∀ k < m, homogSqPart k P = 0) → LevelIdealConstraints (homogSqPart m P)) :=
  allDegCandidate_levelIdeal_five_orbit (allDegCandidate_of_isBHCCPoly h).1 hL

/-- **Exhaustive Classification of Remaining `layerPoly P = 0` Strata (`d ≤ 16`)**:
Every `AllDegCandidate P` with `layerPoly P = 0` falls into one of the five remaining
proportional or vanishing-weight-3 strata, with BOTH balanced non-proportional regimes
(`(1, 1)` non-prop and `(2, 2)` non-prop) AND BOTH asymmetric pole/zero regimes
(`(2, 1)` via `not_pole_regime` and `(1, 2)` via `not_zero_regime`) unconditionally excluded:
1. **Order-2 Proportional (`(2,2)`-prop):** both `diagTaylor1Vec(topA) ≡ 0` and
   `diagTaylor1Vec(topB) ≡ 0`, both `topA, topB` nonzero, and `topB ∥ topA` identically
   (forcing weight-2 `midA ∥ midB` collapse!).
2. **Order-1 Proportional (`(1,1)`-prop):** both `diagTaylor1Vec(topA) ≢ 0` and
   `diagTaylor1Vec(topB) ≢ 0`, with all `2 × 2` minors identically zero everywhere!
3. **Vanishing Weight-3 `topB ≡ 0, topA ≢ 0` (`(·,∞)`):** forces `midB P x₁ x₂ 0 ∥ midA P x₁ x₂ 0` identically on `K⁶`.
4. **Vanishing Weight-3 `topA ≡ 0, topB ≢ 0` (`(∞,·)`):** exact `invertPoly`-dual of Stratum 3.
5. **Vanishing Weight-3 `topA ≡ 0 ∧ topB ≡ 0` (`(∞,∞)`):** `P ∈ I_{1,2}`! -/
theorem allDegCandidate_levelIdeal_stratification {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0) :
    -- Stratum 1: Order-2 proportional (`r_A = r_B = 2`, both nonzero, `topB ∥ topA`)
    ((∀ x₀ x₁ x₂ x₃ m, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m = 0) ∧
     (∀ x₀ x₁ x₂ x₃ m, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0) ∧
     (∃ x₀ x₁ x₂, topA P x₀ x₁ x₂ ≠ 0) ∧ (∃ x₀ x₁ x₂, topB P x₀ x₁ x₂ ≠ 0) ∧
     (∀ x₀ x₁ x₂ y w, eval y (topB P x₀ x₁ x₂) * eval w (topA P x₀ x₁ x₂) =
        eval w (topB P x₀ x₁ x₂) * eval y (topA P x₀ x₁ x₂))) ∨
    -- Stratum 2: Order-1 proportional (`r_A = r_B = 1`, all `2 × 2` minors vanish)
    ((∃ x₀ x₁ x₂ x₃ m, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m ≠ 0) ∧
     (∃ x₀ x₁ x₂ x₃ m, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m ≠ 0) ∧
     (∀ x₀ x₁ x₂ x₃ m₁ m₂,
       diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₁ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₂ =
       diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₂ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₁)) ∨
    -- Stratum 5a: `topB ≡ 0, topA ≢ 0` (forces `midB P x₁ x₂ 0 ∥ midA P x₁ x₂ 0`)
    ((∀ x₀ x₁ x₂, topB P x₀ x₁ x₂ = 0) ∧
     (∃ x₀ x₁ x₂, topA P x₀ x₁ x₂ ≠ 0 ∧
       ∀ w v : Fin 6 → K, eval w (midB P x₁ x₂ 0) * eval v (midA P x₁ x₂ 0) =
         eval v (midB P x₁ x₂ 0) * eval w (midA P x₁ x₂ 0))) ∨
    -- Stratum 5b: `topA ≡ 0, topB ≢ 0` (exact `invertPoly`-dual of Stratum 5a)
    ((∀ x₀ x₁ x₂, topA P x₀ x₁ x₂ = 0) ∧
     (∃ x₀ x₁ x₂, topA (invertPoly P) x₀ x₁ x₂ ≠ 0 ∧
       ∀ w v : Fin 6 → K, eval w (midB (invertPoly P) x₁ x₂ 0) * eval v (midA (invertPoly P) x₁ x₂ 0) =
         eval v (midB (invertPoly P) x₁ x₂ 0) * eval w (midA (invertPoly P) x₁ x₂ 0))) ∨
    -- Stratum 5c: `topA ≡ 0 ∧ topB ≡ 0` (`P ∈ I_{1,2}`)
    ((∀ x₀ x₁ x₂, topA P x₀ x₁ x₂ = 0) ∧ (∀ x₀ x₁ x₂, topB P x₀ x₁ x₂ = 0)) := by
  classical
  obtain ⟨hP, _, hINV, _, _⟩ := allDegCandidate_levelIdeal_five_orbit h hL
  by_cases hA0 : ∀ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ = 0
  · by_cases hB0 : ∀ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hA0, hB0⟩)))
    · right; right; right; left
      refine ⟨hA0, ?_⟩
      have hAi_ne : ¬ ∀ x₀ x₁ x₂ : K, topA (invertPoly P) x₀ x₁ x₂ = 0 := fun h0 ↦
        hB0 ((topA_invertPoly_eq_zero_iff h.multiAffine).mp h0)
      push Not at hAi_ne
      obtain ⟨x₀, x₁, x₂, hxne⟩ := hAi_ne
      have hBi0 : topB (invertPoly P) x₀ x₁ x₂ = 0 :=
        (topB_invertPoly_eq_zero_iff h.multiAffine).mpr hA0 x₀ x₁ x₂
      exact ⟨x₀, x₁, x₂, hxne, hINV.midAB_collapse_of_top_proportional hxne (by simp [hBi0])⟩
  · by_cases hB0 : ∀ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ = 0
    · right; right; left
      push Not at hA0
      obtain ⟨x₀, x₁, x₂, hxne⟩ := hA0
      exact ⟨hB0, x₀, x₁, x₂, hxne, hP.midAB_collapse_of_top_proportional hxne (by simp [hB0 x₀ x₁ x₂])⟩
    · push Not at hA0 hB0
      by_cases hA1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m = 0
      · by_cases hB1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0
        · exact Or.inl ⟨hA1, hB1, hA0, hB0, hP.orderTwo_proportional hA1 hB1⟩
        · push Not at hB1
          exact False.elim (not_pole_regime h hL hA1 hA0 hB1)
      · by_cases hB1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0
        · push Not at hA1
          have hcrossP : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0 := fun i j ↦
            crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent i j
          exact False.elim (not_zero_regime h.multiAffine hcrossP hL hB1 hB0 hA1)
        · push Not at hA1 hB1
          exact Or.inr (Or.inl ⟨hA1, hB1, hP.diagTaylor1_proportional⟩)

end MasterPackage

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
