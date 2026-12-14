module

public import IntegrableSystems.BHCC.GlobalO1Branch2.InvertPolyPreserve
public import IntegrableSystems.BHCC.GlobalO1Branch2.SplitLayerAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.ZeroLayerPoleAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.PoleEscapeAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.FacetExcludeAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.FacetVanishAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.FacetCloseAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.FacetCloseN3AllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.SmallNWronskianAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.Branch2DualityAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepJetAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepRank2AllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepWorldIRank0AllDeg

/-!
# Global O1 Branch II (`allDegDisc P = 0`) — Master Reduction & Structural Theorems

This module assembles the all-degree (`d ≤ 16`) Branch II (`allDegDisc P = 0`) reduction for
unrestricted O1 (`AllDegCandidate P` and `IsBHCCPoly P`), leaving Subcase II.1 (`layerPoly P = 0`,
handled by `GlobalO1LevelIdeal`) as an explicit clean interface hypothesis:

1. **Exhaustive Branch II Partition (`branch2_exhaustive_cases`)**:
   Every multiaffine `P` with `allDegDisc P = 0` falls into one of:
   - **Subcase II.1 (Level Ideal)**: `layerPoly P = 0` (interface to `GlobalO1LevelIdeal`),
   - **Subcase II.2 (Zero Top Layer Slope)**: `allDegA P = 0 ∧ allDegB P ≠ 0`,
   - **Subcase II.3a (Reversed Zero-Slope)**: `allDegAlpha P = 0 ∧ allDegGamma P ≠ 0`
     (reduced directly to Subcase II.2 via `REV` = `complementPoly` in `subcase_II3a_to_II2`),
   - **Subcase II.3b (Active Split Layer)**: `allDegAlpha P ≠ 0 ∧ allDegDisc P = 0`.

2. **All-Degree Nonzero-Layer Unification & Milestone 2 Reduction
   (`branch2_allDegCandidate_two_way_smallN_reduction`,
    `branch2_isBHCCPoly_two_way_smallN_reduction`,
    `allDegDisc_ne_zero_of_isBHCCPoly_of_shift_smallN`)**:
   Over any infinite field `K` (and for `IsBHCCPoly` over algebraically closed characteristic-zero
   `K`), EVERY Branch II candidate with `layerPoly P ≠ 0` (covering Subcases II.2, II.3a, and II.3b
   uniformly in ALL degrees `d ≤ 16`!) transforms via common translation `commonTranslate` and
   common inversion `invertPoly` to a candidate `Q` with `allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0`.
   - **Pole Collapse (`clearedAlpha1 Q = 0`) is 100% ELIMINATED** (`PoleEscapeAllDeg.lean`:
     either Möbius escape produces `clearedAlpha1 ≠ 0`, or all four 1-step layer coefficients vanish
     and fold directly into `clearedA1 = 0 ∧ clearedB1 = 0`!).
   - **`|N| = 4` AND ALL FOUR `|N| = 3` Strict 3D-Facet Collapse Strata (`m₀ ∈ {0, 1, 2, 3}`) are
     100% UNCONDITIONALLY CLOSED TO `False` IN ALL DEGREES `d ≤ 16`** (`FacetVanishAllDeg.lean`,
     `FacetCloseAllDeg.lean`, `FacetCloseN3AllDeg.lean`: `not_hFacet_of_card_N_eq_three`,
     `exists_two_facet_collapse_of_splitReg`!).
   - **`N = ∅` forces constant `φ`** (`FacetExcludeAllDeg.lean`: `const_phi_of_zero_N`).
   - Thus ALL of Branch II (modulo Track G-II-Level's `layerPoly Q = 0`) reduces unconditionally to
     ONLY TWO residual regimes:
     1. **(Unified 1-step shifted product)** `clearedA1 Q = 0 ∧ clearedB1 Q = 0`, OR
     2. **(`|N| ≤ 2` double 3D-facet collapse)** `splitRegPoly Q ≠ 0 ∧ ∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧
        (∀ v, v m₀ = false → clearedGradY Q v = 0) ∧ (∀ v, v m₁ = false → clearedGradY Q v = 0)`.

3. **Milestone 3–4 Sharp `REV`-Self-Dual World Dichotomy & 100% Complete World I Closure
   (`SmallNWronskianAllDeg`, `Branch2DualityAllDeg`, `OneStepJetAllDeg`, `OneStepRank2AllDeg`,
    `OneStepAllOrderDivAllDeg`, `OneStepKernelClassAllDeg`, `OneStepWorldIRank2AllDeg`,
    `OneStepBotTopDiscAllDeg`, `OneStepWorldIRank1AllDeg`, `OneStepWorldIRank1Zero4AllDeg`,
    `OneStepWorldIRank0AllDeg`, `allDegDisc_ne_zero_of_isBHCCPoly_of_worldII_level`)**:
   - **Exact `REV` Wronskian Self-Duality (`wronskian0_complementPoly_eq_zero_iff`)**:
     `W₀(REV P) = 0 ↔ W₀(P) = 0`, splitting ALL nonzero-layer Branch II strictly into two
     `REV`-self-dual worlds (`branch2_isBHCCPoly_world_dichotomy`):
     - **World I (`W₀(Q) ≠ 0 ∧ W₀(REV Q) ≠ 0`) — 100% UNCONDITIONALLY CLOSED TO `False` IN ALL
       DEGREES `d ≤ 16` (`not_worldI_of_allDegCandidate` over ANY `[CharZero K]`, without even
       needing `E1Edge`, and `not_worldI_of_isBHCCPoly` over `[IsAlgClosed K] [CharZero K]`):**
       Rank ≥ 2 (`OneStepAllOrderDivAllDeg`, `OneStepKernelClassAllDeg`, `OneStepWorldIRank2AllDeg`)
       reduces World I to Rank ≤ 1; `OneStepBotTopDiscAllDeg` + `OneStepWorldIRank1AllDeg` +
       `OneStepWorldIRank1Zero4AllDeg` kill all nonzero `L_i` (reducing to Rank 0 with
       `singletonBlock = 0`); and `OneStepWorldIRank0AllDeg` closes Rank 0 completely across all
       minimal vanishing orders `r ≥ 2` and all `d ≤ r`!
     - **World II (`W₀(Q) = 0 ∧ W₀(REV Q) = 0`):** `|N| ≤ 2` (`W₀ = 0`, `|N| ≤ 1 → W₀ = W₁ = 0`,
       `|N| = 0` normal form `β = δ = 0`, `eval 0 (allDegA Q) = 0` via `ConstBgComplete`, and
       `α ∂₂ γ - γ ∂₂ α = 0`), plus Subcase S2 (`clearedAlpha1 = clearedA1 = clearedB1 = 0`).
   - Thus `allDegDisc_ne_zero_of_isBHCCPoly_of_worldII_level` reduces ALL of Branch II solely to
     `hLevel` (`GlobalO1LevelIdeal`) + `hWorldII_Facet` / `hWorldII_S2` (`GlobalO1Branch2W2`).

4. **All-Degree Subcase II.2 Pole-Blowup Package (`ZeroLayerPoleAllDeg`)**:
   Direct obstructions in ALL degrees `d ≤ 16` for `allDegA P = 0 ∧ allDegB P ≠ 0`:
   - `sum_topACoeff_eq_zero_of_allDegA_eq_zero`, `topACoeff_univ_eq_zero_of_allDegA_eq_zero`,
     `topACoeff_empty_eq_zero_of_allDegA_eq_zero`,
   - `sum_topAWeight3Deriv_eq_zero_of_allDegA_eq_zero`, `exists_active_pole_slot`,
   - `topACoeff_vanish_of_rVec_zero` (exact 2D quadratic collapse when `r = 0`),
   - `allDeg_zeroLayer_k0_leading_pole` (full 5-cube → unconstrained 3-variable leading-pole
     bridge at `k = 0`),
   - `allDeg_zeroLayer_topBCoeff_univ_eq_zero` (kills `b_{[4]} = 0`),
   - `allDeg_zeroLayer_sA1_sB0_absurd` (unconditional contradiction for `HasTopW3DegLe P 1 0`),
   - `allDeg_zeroLayer_sA1_sB1_prop_and_sum` (exact proportionality & `∑_{|S|=1} b_S = 0` for
     `HasTopW3DegLe P 1 1` in ALL degrees `d ≤ 16`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open MvPolynomial
open Cube (Vertex)
open Quadric (IsMultiAffine layerPoly complementPoly)
open GlobalO1

section MasterReduction

variable {K : Type*} [Field K]

/-- **Exhaustive 4-way partition of Branch II (`allDegDisc P = 0`)**:
every multiaffine polynomial `P` of arbitrary degree `d ≤ 16` with `allDegDisc P = 0` satisfies
either `layerPoly P = 0` (Subcase II.1), `allDegA P = 0 ∧ allDegB P ≠ 0` (Subcase II.2),
`allDegAlpha P = 0 ∧ allDegGamma P ≠ 0` (Subcase II.3a, immediately mapped to II.2 by `REV`), or
`allDegAlpha P ≠ 0 ∧ allDegDisc P = 0` (Subcase II.3b). -/
theorem branch2_exhaustive_cases {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) :
    layerPoly P = 0 ∨
    (allDegA P = 0 ∧ allDegB P ≠ 0) ∨
    (allDegAlpha P = 0 ∧ allDegGamma P ≠ 0) ∨
    (allDegAlpha P ≠ 0 ∧ allDegDisc P = 0) := by
  by_cases hF : layerPoly P = 0
  · exact Or.inl hF
  by_cases hA : allDegA P = 0
  · right; left
    refine ⟨hA, fun hB ↦ hF ?_⟩
    simp [layerPoly_eq_allDegA_B hMA, hA, hB]
  by_cases hα : allDegAlpha P = 0
  · right; right; left
    refine ⟨hα, fun hγ ↦ hA ?_⟩
    simp [allDegA, hα, hγ]
  · exact Or.inr (Or.inr (Or.inr ⟨hα, hΔ⟩))

/-- **Master All-Degree Branch II Reduction (`AllDegCandidate`, ALL degrees `d ≤ 16`)**:
over any infinite field `K`, every `AllDegCandidate P` with `allDegDisc P = 0` either lies in
Subcase II.1 (`layerPoly P = 0`, interface for `GlobalO1LevelIdeal`), OR transforms via common
translation and common inversion (`commonTranslate` + `invertPoly`) to an `AllDegCandidate Q` with
`allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0` satisfying the exact 3-way split-layer trichotomy
(pole collapse `clearedAlpha1 Q = 0`, all-degree 1-step shifted product `clearedA1 Q = 0`, or
active strict 3D-facet collapse `∃ m₀, ∀ v, v m₀ = false → clearedGradY Q v = 0`). -/
theorem branch2_master_reduction [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hΔ : allDegDisc P = 0) :
    layerPoly P = 0 ∨
    ∃ Q : MvPolynomial (Vertex 4) K,
      AllDegCandidate Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧
      (clearedAlpha1 Q = 0 ∨
        (clearedAlpha1 Q ≠ 0 ∧ clearedA1 Q = 0) ∨
        (splitRegPoly Q ≠ 0 ∧
          ∃ m₀ : Fin 4, ∀ v : Vertex 4, v m₀ = false → clearedGradY Q v = 0)) := by
  by_cases hF : layerPoly P = 0
  · exact Or.inl hF
  · right
    obtain ⟨Q, hQ, hαQ, hΔQ⟩ := exists_allDegAlpha_ne_zero_of_branch2_nonzeroLayer h hΔ hF
    exact ⟨Q, hQ, hαQ, hΔQ, allDeg_splitLayer_trichotomy hQ hαQ hΔQ⟩

/-- **Master All-Degree Branch II Reduction (`IsBHCCPoly`, ALL degrees `d ≤ 16`)**:
over any algebraically closed field `K` of characteristic zero, every `IsBHCCPoly P` with
`allDegDisc P = 0` either lies in Subcase II.1 (`layerPoly P = 0`), OR transforms via common
translation and common inversion (preserving `E1Edge` and `IsBHCCPoly`!) to an `IsBHCCPoly Q`
with `allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0` satisfying the exact 3-way split-layer trichotomy! -/
theorem branch2_isBHCCPoly_master_reduction [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) (hΔ : allDegDisc P = 0) :
    layerPoly P = 0 ∨
    ∃ Q : MvPolynomial (Vertex 4) K,
      IsBHCCPoly Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧
      (clearedAlpha1 Q = 0 ∨
        (clearedAlpha1 Q ≠ 0 ∧ clearedA1 Q = 0) ∨
        (splitRegPoly Q ≠ 0 ∧
          ∃ m₀ : Fin 4, ∀ v : Vertex 4, v m₀ = false → clearedGradY Q v = 0)) := by
  by_cases hF : layerPoly P = 0
  · exact Or.inl hF
  · right
    obtain ⟨Q, hQ, hαQ, hΔQ⟩ :=
      exists_isBHCCPoly_allDegAlpha_ne_zero_of_branch2_nonzeroLayer h hΔ hF
    exact ⟨Q, hQ, hαQ, hΔQ, allDeg_splitLayer_trichotomy (allDegCandidate_of_isBHCCPoly hQ).1 hαQ hΔQ⟩

/-- **Conditional Full Closure Interface for Branch II (`IsBHCCPoly`)**:
plugging in (i) the `GlobalO1LevelIdeal` closure (`layerPoly P = 0 → False`) and (ii) the
exclusion of the three split-layer regimes (`clearedAlpha1 = 0`, `clearedA1 = 0`, and strict
3D-facet collapse `splitRegPoly ≠ 0 ∧ ∃ m₀, ∀ v, v m₀ = false → clearedGradY v = 0`) for
`IsBHCCPoly Q` yields the complete unconditional exclusion `allDegDisc P ≠ 0` for ALL `IsBHCCPoly P`
of arbitrary degree `d ≤ 16`! -/
theorem allDegDisc_ne_zero_of_isBHCCPoly_of_closures [IsAlgClosed K] [CharZero K]
    (hLevel : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False)
    (hPole : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → clearedAlpha1 Q = 0 → False)
    (hShift : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → clearedAlpha1 Q ≠ 0 → clearedA1 Q = 0 → False)
    (hFacet : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → splitRegPoly Q ≠ 0 →
      (∃ m₀ : Fin 4, ∀ v : Vertex 4, v m₀ = false → clearedGradY Q v = 0) → False)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    allDegDisc P ≠ 0 := by
  intro hΔ
  rcases branch2_isBHCCPoly_master_reduction h hΔ with hF | ⟨Q, hQ, hαQ, hΔQ, htri⟩
  · exact hLevel P h hF
  · rcases htri with h1 | ⟨h1, h2⟩ | ⟨hreg, hfac⟩
    · exact hPole Q hQ hαQ hΔQ h1
    · exact hShift Q hQ hαQ hΔQ h1 h2
    · exact hFacet Q hQ hαQ hΔQ hreg hfac

/-- **Subcase II.2 Structural Summary (`allDegA P = 0 ∧ allDegB P ≠ 0`)**:
combines the all-degree top-5 vanishing (`topACoeff P Finset.univ = 0`, `topACoeff P ∅ = 0`,
`∑ n, topAWeight3Deriv P n = 0`) with the exact dichotomy between the 2D quadratic `r = 0` locus
and an active pole slot (`k ∈ {0, 4, 2}`). -/
theorem subcase_II2_structure [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hA : allDegA P = 0) :
    topACoeff P Finset.univ = 0 ∧
    topACoeff P ∅ = 0 ∧
    ∑ n : Fin 4, topAWeight3Deriv P n = 0 ∧
    (((∀ S : Finset (Fin 4), S.card ≠ 2 → topACoeff P S = 0) ∧
      (∀ n : Fin 4, ∑ S ∈ (Finset.powersetCard 2 Finset.univ).filter (n ∈ ·), topACoeff P S = 0)) ∨
     (∃ n : Fin 4, topAWeight3Deriv P n ≠ 0)) := by
  refine ⟨topACoeff_univ_eq_zero_of_allDegA_eq_zero hMA hA,
    topACoeff_empty_eq_zero_of_allDegA_eq_zero hMA hA,
    sum_topAWeight3Deriv_eq_zero_of_allDegA_eq_zero hMA hA, ?_⟩
  by_cases hall : ∀ n : Fin 4, topAWeight3Deriv P n = 0
  · exact Or.inl (topACoeff_vanish_of_rVec_zero hMA hA hall)
  · push Not at hall
    exact Or.inr hall

/-- **Milestone 2 Master Reduction (`AllDegCandidate`, ALL degrees `d ≤ 16`)**:
combining `PoleEscapeAllDeg` (100% elimination of Pole Collapse `clearedAlpha1 = 0` via Möbius
escape) and `FacetCloseN3AllDeg` (100% unconditional closure of `|N| = 4` AND ALL FOUR `|N| = 3`
strict 3D-facet collapse strata `m₀ ∈ {0, 1, 2, 3}`), every `AllDegCandidate P` with
`allDegDisc P = 0` over an infinite field `K` satisfies ONE of:
1. **Subcase II.1 (Level Ideal):** `layerPoly P = 0` (interface to `GlobalO1LevelIdeal`), OR
2. Transforms via `commonTranslate` + `invertPoly` to an `AllDegCandidate Q` with
   `allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0` in ONE of ONLY TWO remaining regimes:
   - **(Unified 1-step shifted product)** `clearedA1 Q = 0 ∧ clearedB1 Q = 0`, OR
   - **(`|N| ≤ 2` double 3D-facet collapse)** `splitRegPoly Q ≠ 0` and
     `∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧ (∀ v, v m₀ = false → clearedGradY Q v = 0) ∧ (∀ v, v m₁ = false → clearedGradY Q v = 0)`! -/
theorem branch2_allDegCandidate_two_way_smallN_reduction [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (hΔ : allDegDisc P = 0) :
    layerPoly P = 0 ∨
    ∃ Q : MvPolynomial (Vertex 4) K,
      AllDegCandidate Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧
      ((clearedA1 Q = 0 ∧ clearedB1 Q = 0) ∨
        (splitRegPoly Q ≠ 0 ∧
          ∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧
            (∀ v : Vertex 4, v m₀ = false → clearedGradY Q v = 0) ∧
            (∀ v : Vertex 4, v m₁ = false → clearedGradY Q v = 0))) := by
  by_cases hF : layerPoly P = 0
  · exact Or.inl hF
  · right
    obtain ⟨Q, hQ, hαQ, hΔQ⟩ := exists_allDegAlpha_ne_zero_of_branch2_nonzeroLayer h hΔ hF
    rcases allDeg_splitLayer_trichotomy hQ hαQ hΔQ with hα1 | ⟨hα1_ne, hA1⟩ | ⟨hreg, _⟩
    · rcases hPole_mobius_escape_or_vanishAll1 hQ hαQ hΔQ hα1 with hvan | ⟨c, hQc, hαQc, hΔQc, hclα1⟩
      · exact ⟨Q, hQ, hαQ, hΔQ, Or.inl ⟨hvan.1, hvan.2.1⟩⟩
      · rcases allDeg_splitLayer_trichotomy hQc hαQc hΔQc with hα1' | ⟨hα1'_ne, hA1'⟩ | ⟨hreg', _⟩
        · exact absurd hα1' hclα1
        · exact ⟨_, hQc, hαQc, hΔQc, Or.inl ⟨hA1', clearedB1_eq_zero_of_clearedA1_eq_zero hαQc hΔQc hα1'_ne hA1'⟩⟩
        · exact ⟨_, hQc, hαQc, hΔQc, Or.inr ⟨hreg', exists_two_facet_collapse_of_splitReg hQc hΔQc hreg'⟩⟩
    · exact ⟨Q, hQ, hαQ, hΔQ, Or.inl ⟨hA1, clearedB1_eq_zero_of_clearedA1_eq_zero hαQ hΔQ hα1_ne hA1⟩⟩
    · exact ⟨Q, hQ, hαQ, hΔQ, Or.inr ⟨hreg, exists_two_facet_collapse_of_splitReg hQ hΔQ hreg⟩⟩

/-- **Milestone 2 Master Reduction (`IsBHCCPoly`, ALL degrees `d ≤ 16`)**:
exact `IsBHCCPoly` version over any algebraically closed field `K` of characteristic zero:
Pole Collapse `clearedAlpha1 = 0`, `|N| = 4`, AND ALL FOUR `|N| = 3` strict 3D-facet collapse
strata are 100% unconditionally eliminated! -/
theorem branch2_isBHCCPoly_two_way_smallN_reduction [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) (hΔ : allDegDisc P = 0) :
    layerPoly P = 0 ∨
    ∃ Q : MvPolynomial (Vertex 4) K,
      IsBHCCPoly Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧
      ((clearedA1 Q = 0 ∧ clearedB1 Q = 0) ∨
        (splitRegPoly Q ≠ 0 ∧
          ∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧
            (∀ v : Vertex 4, v m₀ = false → clearedGradY Q v = 0) ∧
            (∀ v : Vertex 4, v m₁ = false → clearedGradY Q v = 0))) := by
  rcases branch2_isBHCCPoly_two_way_reduction h hΔ with hF | ⟨Q, hQ, hαQ, hΔQ, hcase⟩
  · exact Or.inl hF
  · right
    rcases hcase with hshift | ⟨hreg, _⟩
    · exact ⟨Q, hQ, hαQ, hΔQ, Or.inl hshift⟩
    · exact ⟨Q, hQ, hαQ, hΔQ, Or.inr ⟨hreg,
        exists_two_facet_collapse_of_splitReg (allDegCandidate_of_isBHCCPoly hQ).1 hΔQ hreg⟩⟩

/-- **Milestone 2 Conditional Full Branch II Closure (`IsBHCCPoly`, ALL degrees `d ≤ 16`)**:
reduces `allDegDisc P ≠ 0` for EVERY `IsBHCCPoly P` of arbitrary degree `d ≤ 16` over an
algebraically closed field `K` of characteristic zero to ONLY:
1. `hLevel` (`layerPoly Q = 0 → False` — Track G-II-Level `GlobalO1LevelIdeal`),
2. `hShiftUnified` (`clearedA1 Q = 0 ∧ clearedB1 Q = 0 → False`), and
3. `hFacetSmallN` (`|N| ≤ 2` double 3D-facet collapse `∃ m₀ ≠ m₁, ... → False`)! -/
theorem allDegDisc_ne_zero_of_isBHCCPoly_of_shift_smallN [IsAlgClosed K] [CharZero K]
    (hLevel : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False)
    (hShiftUnified : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 → False)
    (hFacetSmallN : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → splitRegPoly Q ≠ 0 →
      (∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧
        (∀ v : Vertex 4, v m₀ = false → clearedGradY Q v = 0) ∧
        (∀ v : Vertex 4, v m₁ = false → clearedGradY Q v = 0)) → False)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    allDegDisc P ≠ 0 := by
  intro hΔ
  rcases branch2_isBHCCPoly_two_way_smallN_reduction h hΔ with hF | ⟨Q, hQ, hαQ, hΔQ, hcase⟩
  · exact hLevel P h hF
  · rcases hcase with ⟨hA1, hB1⟩ | ⟨hreg, htwo⟩
    · exact hShiftUnified Q hQ hαQ hΔQ hA1 hB1
    · exact hFacetSmallN Q hQ hαQ hΔQ hreg htwo

/-- **Milestone 3 Sharp `REV`-Self-Dual World Closure Interface (`IsBHCCPoly`, ALL degrees `d ≤ 16`):**
over any algebraically closed field `K` of characteristic zero, reduces `allDegDisc P ≠ 0` for
EVERY `IsBHCCPoly P` of arbitrary degree `d ≤ 16` to ONLY:
1. `hLevel`: Subcase II.1 (`layerPoly Q = 0 → False` — Track G-II-Level `GlobalO1LevelIdeal`),
2. `hWorldI`: **World I** (`REV`-self-dual active Möbius-invertible 1-step shift:
   `wronskian0 Q ≠ 0 ∧ wronskian0 (complementPoly Q) ≠ 0 ∧ clearedAlpha1 Q ≠ 0 ∧
    clearedA1 Q = 0 ∧ clearedB1 Q = 0`, where `OneStepJetAllDeg` + `OneStepRank2AllDeg` force
   either Rank ≤ 1 single-defect, `W₂(Q) = 0`, or a full singular point `Y_{-c}` with pure-Hessian
   factorization `hessFormK = L_i * F` and right-inverse divisibility `A1_Y ∣ hessPoly`), and
3. `hWorldII`: **World II** (`REV`-self-dual doubly decoupled `wronskian0 Q = 0 ∧
   wronskian0 (complementPoly Q) = 0`, split into `|N| ≤ 2` double 3D-facet collapse or
   Subcase S2 `clearedAlpha1 Q = clearedA1 Q = clearedB1 Q = 0`)! -/
theorem allDegDisc_ne_zero_of_isBHCCPoly_of_worlds [IsAlgClosed K] [CharZero K]
    (hLevel : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False)
    (hWorldI : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → wronskian0 Q ≠ 0 → wronskian0 (complementPoly Q) ≠ 0 →
      clearedAlpha1 Q ≠ 0 → clearedA1 Q = 0 → clearedB1 Q = 0 → False)
    (hWorldII_Facet : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
      splitRegPoly Q ≠ 0 →
      (∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧
        (∀ v : Vertex 4, v m₀ = false → clearedGradY Q v = 0) ∧
        (∀ v : Vertex 4, v m₁ = false → clearedGradY Q v = 0)) → False)
    (hWorldII_S2 : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
      clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 → False)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    allDegDisc P ≠ 0 := by
  intro hΔ
  rcases branch2_isBHCCPoly_world_dichotomy h hΔ with hF | ⟨Q, hQ, hαQ, hΔQ, hworld⟩
  · exact hLevel P h hF
  · rcases hworld with ⟨hW0, hW0R, hα1, hA1, hB1⟩ | ⟨hW0, hW0R, hII⟩
    · exact hWorldI Q hQ hαQ hΔQ hW0 hW0R hα1 hA1 hB1
    · rcases hII with ⟨hreg, htwo⟩ | ⟨hα1, hA1, hB1⟩
      · exact hWorldII_Facet Q hQ hαQ hΔQ hW0 hW0R hreg htwo
      · exact hWorldII_S2 Q hQ hαQ hΔQ hW0 hW0R hα1 hA1 hB1

/-- **Milestone 4 World I Complete Unconditional Closure Interface (`IsBHCCPoly`, ALL degrees `d ≤ 16`):**
over any algebraically closed field `K` of characteristic zero, **World I (`W₀(Q) ≠ 0 ∧ W₀(REV Q) ≠ 0`)
is 100% unconditionally eliminated (`not_worldI_of_isBHCCPoly`, built from `not_worldI_of_allDegCandidate`
without even needing `E1Edge`!)**, reducing `allDegDisc P ≠ 0` for EVERY `IsBHCCPoly P` of arbitrary
degree `d ≤ 16` solely to:
1. `hLevel`: Subcase II.1 (`layerPoly Q = 0 → False` — Track G-II-Level `GlobalO1LevelIdeal`), and
2. `hWorldII_Facet` / `hWorldII_S2`: **World II** (`wronskian0 Q = 0 ∧ wronskian0 (complementPoly Q) = 0`,
   owned by Track G-II-World2 `GlobalO1Branch2W2`)! -/
theorem allDegDisc_ne_zero_of_isBHCCPoly_of_worldII_level [IsAlgClosed K] [CharZero K]
    (hLevel : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False)
    (hWorldII_Facet : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
      splitRegPoly Q ≠ 0 →
      (∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧
        (∀ v : Vertex 4, v m₀ = false → clearedGradY Q v = 0) ∧
        (∀ v : Vertex 4, v m₁ = false → clearedGradY Q v = 0)) → False)
    (hWorldII_S2 : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
      clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 → False)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    allDegDisc P ≠ 0 :=
  allDegDisc_ne_zero_of_isBHCCPoly_of_worlds hLevel
    (fun _ hQ hα hΔ hW0 hW0R hα1 hA1 hB1 ↦
      not_worldI_of_isBHCCPoly hQ hα hΔ hW0 hW0R hα1 hA1 hB1)
    hWorldII_Facet hWorldII_S2 h

end MasterReduction

end IntegrableSystems.BHCC.GlobalO1Branch2
