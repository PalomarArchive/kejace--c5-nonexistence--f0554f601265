module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaS1NV

/-!
# Stratum 5c for `IsBHCCPoly`: the open statements with `E1Edge` (`LevelInfE1`, lane E1)

This module proves **no** open statement. It records that the `hLevel` input of O1,
`∀ Q, IsBHCCPoly Q → layerPoly Q = 0 → False`, needs the open Level-Inf statements only for
polynomials that satisfy `IsBHCCPoly`, i.e. `AllDegCandidate` together with `E1Edge`
(`allDegCandidate_of_isBHCCPoly`, `isBHCCPoly_of_allDegCandidate`).

The statements `GapRegimeI1`, `GapLeafAlphaC1Const`, `GapLeafAlphaC2`, `GapLeafBeta`
(`LevelInfGaps`), `HypTripleNV` (`LeafAlphaTripleNV`) and `HypS1NV` (`LeafBetaS1NV`) quantify over
every `AllDegCandidate`. The versions here quantify over `IsBHCCPoly`. Over an algebraically closed
field of characteristic zero each of them follows from the original (`…E1_of_…`), and they are
enough for `hLevel`:

* `isBHCCPoly_not_levelInf_of_gapsE1`, `not_layerPoly_eq_zero_of_isBHCCPoly_of_gapsE1`:
  the four gap statements;
* `not_layerPoly_eq_zero_of_isBHCCPoly_of_hypTripleNVE1`: `HypTripleNVE1 K` and `GapLeafBetaE1 K`;
* `not_layerPoly_eq_zero_of_isBHCCPoly_of_hypS1NVE1`: `HypS1NVE1 K` alone.

The transformed polynomials that the reduction uses (`invertPoly P`, `complementPoly P`) are again
`IsBHCCPoly` (`isBHCCPoly_invertPoly`, `isBHCCPoly_complementPoly_iff`).

The finite form of `E1Edge` (`e1Edge_iff_sectionMinors`) gives a second kind of closing target:

* `exists_not_edgeSectionMinorsZero_of_isBHCCPoly`: for `IsBHCCPoly P`, every direction has an edge
  whose section minors do not all vanish;
* `not_isBHCCPoly_of_edgeSectionMinorsZero`: an `IsBHCCPoly` has no direction all of whose eight
  edges have vanishing section minors;
* `not_layerPoly_eq_zero_of_isBHCCPoly_of_sectionMinors`: if every `AllDegCandidate` in Stratum 5c
  has such a direction, then `hLevel` holds.

All `…E1` statements are open.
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

section LevelInfE1

variable {K : Type*} [Field K]

/-! ## 1. The open statements for `IsBHCCPoly` -/

/-- **Open statement (Regime `I₁`, with `E1Edge`).** No `IsBHCCPoly` vanishes on `{W₁ = x₁⁴}`. -/
def GapRegimeI1E1 (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, IsBHCCPoly P → ¬ InRegimeI1 P

/-- **Open statement (Leaf `(α)`, `(C1)` with `c` independent of `x₀`, with `E1Edge`).** -/
def GapLeafAlphaC1ConstE1 (K : Type*) [Field K] : Prop :=
  ∀ (P : MvPolynomial (Vertex 4) K) (y₀ : Fin 4 → K),
    IsBHCCPoly P → VanishFourS1Blocks P → ¬ InRegimeI1 P → ¬ InRegimeI1 (complementPoly P) →
    leafAlpha0 P y₀ ≠ 0 → LeafAlphaC1 P y₀ →
    (∀ x₀₁ x₀₂ x₁ : K,
      eval ![x₀₁, x₁] (leafAlpha0 P y₀) * eval ![x₀₂, x₁] (leafBeta0 P y₀) =
        eval ![x₀₁, x₁] (leafBeta0 P y₀) * eval ![x₀₂, x₁] (leafAlpha0 P y₀)) →
    False

/-- **Open statement (Leaf `(α)`, `(C2)`, with `E1Edge`).** -/
def GapLeafAlphaC2E1 (K : Type*) [Field K] : Prop :=
  ∀ (P : MvPolynomial (Vertex 4) K) (y₀ : Fin 4 → K),
    IsBHCCPoly P → VanishFourS1Blocks P → ¬ InRegimeI1 P →
    leafAlpha0 P y₀ ≠ 0 → LeafAlphaC2 P y₀ → False

/-- **Open statement (Leaf `(β)`, with `E1Edge`).** -/
def GapLeafBetaE1 (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K,
    IsBHCCPoly P → LevelInfStratum5c P → ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P → False

/-- **Open statement (triple locus, with `E1Edge`).** Every `IsBHCCPoly` satisfies `TripleNV`. -/
def HypTripleNVE1 (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, IsBHCCPoly P → TripleNV P

/-- **Open statement (`S₁` locus, with `E1Edge`).** Every `IsBHCCPoly` satisfies `S1NV`. -/
def HypS1NVE1 (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, IsBHCCPoly P → S1NV P

/-! ## 2. Each follows from the statement for `AllDegCandidate` -/

theorem gapRegimeI1E1_of_gapRegimeI1 [IsAlgClosed K] [CharZero K] (H : GapRegimeI1 K) :
    GapRegimeI1E1 K :=
  fun P h ↦ H P (allDegCandidate_of_isBHCCPoly h).1

theorem gapLeafAlphaC1ConstE1_of_gapLeafAlphaC1Const [IsAlgClosed K] [CharZero K]
    (H : GapLeafAlphaC1Const K) : GapLeafAlphaC1ConstE1 K :=
  fun P y₀ h ↦ H P y₀ (allDegCandidate_of_isBHCCPoly h).1

theorem gapLeafAlphaC2E1_of_gapLeafAlphaC2 [IsAlgClosed K] [CharZero K]
    (H : GapLeafAlphaC2 K) : GapLeafAlphaC2E1 K :=
  fun P y₀ h ↦ H P y₀ (allDegCandidate_of_isBHCCPoly h).1

theorem gapLeafBetaE1_of_gapLeafBeta [IsAlgClosed K] [CharZero K] (H : GapLeafBeta K) :
    GapLeafBetaE1 K :=
  fun P h ↦ H P (allDegCandidate_of_isBHCCPoly h).1

theorem hypTripleNVE1_of_hypTripleNV [IsAlgClosed K] [CharZero K] (H : HypTripleNV K) :
    HypTripleNVE1 K :=
  fun P h ↦ H P (allDegCandidate_of_isBHCCPoly h).1

theorem hypS1NVE1_of_hypS1NV [IsAlgClosed K] [CharZero K] (H : HypS1NV K) : HypS1NVE1 K :=
  fun P h ↦ H P (allDegCandidate_of_isBHCCPoly h).1

/-! ## 3. Stratum 5c for `IsBHCCPoly` from the four gap statements -/

/-- Leaf `(α)` with `w1DiagAlpha P ≠ 0`, for `IsBHCCPoly P`. -/
theorem leafAlpha_false_of_gapsE1_of_alpha_ne [IsAlgClosed K] [CharZero K]
    (gI1 : GapRegimeI1E1 K) (gC1 : GapLeafAlphaC1ConstE1 K) (gC2 : GapLeafAlphaC2E1 K)
    {P : MvPolynomial (Vertex 4) K} (hP : IsBHCCPoly P) (h4S1 : VanishFourS1Blocks P)
    (hnI1 : ¬ InRegimeI1 P) (hα : w1DiagAlpha P ≠ 0) : False := by
  have h : AllDegCandidate P := (allDegCandidate_of_isBHCCPoly hP).1
  have hR : IsBHCCPoly (complementPoly P) := isBHCCPoly_complementPoly_iff.mpr hP
  obtain ⟨y₀, hy₀⟩ := exists_y₀_leafAlpha0_ne_zero hα
  have hdich := leafAlpha_zariski_dichotomy h h4S1 hα y₀ hy₀
  rcases hdich with hC1 | hC2
  · by_cases hdep : ∃ x₀₁ x₀₂ x₁ : K,
        eval ![x₀₁, x₁] (leafAlpha0 P y₀) * eval ![x₀₂, x₁] (leafBeta0 P y₀) ≠
          eval ![x₀₁, x₁] (leafBeta0 P y₀) * eval ![x₀₂, x₁] (leafAlpha0 P y₀)
    · exact gI1 _ hR
        (leafAlpha_C1_depX0_imp_complement_inRegimeI1 h.multiAffine
          (leafAlpha0 P y₀) (leafBeta0 P y₀) hC1 hdep)
    · push Not at hdep
      exact gC1 P y₀ hP h4S1 hnI1 (gI1 _ hR) hy₀ hC1 hdep
  · exact gC2 P y₀ hP h4S1 hnI1 hy₀ hC2

/-- Leaf `(α)` (`¬ InRegimeI1 P ∧ VanishFourS1Blocks P`), for `IsBHCCPoly P`. -/
theorem leafAlpha_false_of_gapsE1 [IsAlgClosed K] [CharZero K]
    (gI1 : GapRegimeI1E1 K) (gC1 : GapLeafAlphaC1ConstE1 K) (gC2 : GapLeafAlphaC2E1 K)
    {P : MvPolynomial (Vertex 4) K} (hP : IsBHCCPoly P) (h4S1 : VanishFourS1Blocks P)
    (hnI1 : ¬ InRegimeI1 P) : False := by
  have h : AllDegCandidate P := (allDegCandidate_of_isBHCCPoly hP).1
  by_cases hα : w1DiagAlpha P = 0
  · have hQ : IsBHCCPoly (invertPoly P) := isBHCCPoly_invertPoly hP
    have h4Q := vanishFourS1Blocks_invertPoly h.multiAffine h4S1
    have hnQ : ¬ InRegimeI1 (invertPoly P) := gI1 _ hQ
    exact leafAlpha_false_of_gapsE1_of_alpha_ne gI1 gC1 gC2 hQ h4Q hnQ
      (w1DiagAlpha_invertPoly_ne_zero h h4S1 hα hnI1)
  · exact leafAlpha_false_of_gapsE1_of_alpha_ne gI1 gC1 gC2 hP h4S1 hnI1 hα

/-- **Conditional exclusion of Stratum 5c for `IsBHCCPoly`** from the four gap statements with
`E1Edge`. -/
theorem isBHCCPoly_not_levelInf_of_gapsE1 [IsAlgClosed K] [CharZero K]
    (gI1 : GapRegimeI1E1 K) (gC1 : GapLeafAlphaC1ConstE1 K) (gC2 : GapLeafAlphaC2E1 K)
    (gβ : GapLeafBetaE1 K)
    {P : MvPolynomial (Vertex 4) K} (hP : IsBHCCPoly P) (h5c : LevelInfStratum5c P) : False := by
  have h : AllDegCandidate P := (allDegCandidate_of_isBHCCPoly hP).1
  rcases allDegCandidate_levelInf_exhaustive_reduction h h5c with
    ⟨hI1, -⟩ | ⟨hnI1, h4S1, -, -⟩ | ⟨h4, -⟩
  · exact gI1 P hP hI1
  · exact leafAlpha_false_of_gapsE1 gI1 gC1 gC2 hP h4S1 hnI1
  · exact gβ P hP h5c (gI1 P hP) h4

/-- The `hLevel` form from the four gap statements with `E1Edge`. -/
theorem not_layerPoly_eq_zero_of_isBHCCPoly_of_gapsE1 [IsAlgClosed K] [CharZero K]
    (gI1 : GapRegimeI1E1 K) (gC1 : GapLeafAlphaC1ConstE1 K) (gC2 : GapLeafAlphaC2E1 K)
    (gβ : GapLeafBetaE1 K) :
    ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False := by
  intro Q h hL
  obtain ⟨hA, hB⟩ := GlobalO1LevelProp.isBHCCPoly_levelIdeal_implies_stratum5c h hL
  exact isBHCCPoly_not_levelInf_of_gapsE1 gI1 gC1 gC2 gβ h ⟨hL, hA, hB⟩

/-! ## 4. The triple-locus and `S₁` statements with `E1Edge` -/

/-- `HypTripleNVE1 K` excludes Regime `I₁` for `IsBHCCPoly`. -/
theorem gapRegimeI1E1_of_hypTripleNVE1 [IsAlgClosed K] [CharZero K] (H : HypTripleNVE1 K) :
    GapRegimeI1E1 K :=
  fun P h ↦ not_inRegimeI1_of_tripleNV (allDegCandidate_of_isBHCCPoly h).1 (H P h)

/-- `HypTripleNVE1 K` closes the case `(C1)` with `c` independent of `x₀` for `IsBHCCPoly`. -/
theorem gapLeafAlphaC1ConstE1_of_hypTripleNVE1 [IsAlgClosed K] [CharZero K]
    (H : HypTripleNVE1 K) : GapLeafAlphaC1ConstE1 K :=
  fun P _ h h4S1 _ _ hα _ _ ↦ leafAlpha_false_of_tripleNV (allDegCandidate_of_isBHCCPoly h).1 h4S1
    (w1DiagAlpha_ne_zero_of_leafAlpha0_ne_zero hα) (H P h)

/-- `HypTripleNVE1 K` closes the case `(C2)` for `IsBHCCPoly`. -/
theorem gapLeafAlphaC2E1_of_hypTripleNVE1 [IsAlgClosed K] [CharZero K]
    (H : HypTripleNVE1 K) : GapLeafAlphaC2E1 K :=
  fun P _ h h4S1 _ hα _ ↦ leafAlpha_false_of_tripleNV (allDegCandidate_of_isBHCCPoly h).1 h4S1
    (w1DiagAlpha_ne_zero_of_leafAlpha0_ne_zero hα) (H P h)

/-- **`hLevel` from `HypTripleNVE1 K` and `GapLeafBetaE1 K`.** -/
theorem not_layerPoly_eq_zero_of_isBHCCPoly_of_hypTripleNVE1 [IsAlgClosed K] [CharZero K]
    (H : HypTripleNVE1 K) (gβ : GapLeafBetaE1 K) :
    ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False :=
  not_layerPoly_eq_zero_of_isBHCCPoly_of_gapsE1 (gapRegimeI1E1_of_hypTripleNVE1 H)
    (gapLeafAlphaC1ConstE1_of_hypTripleNVE1 H) (gapLeafAlphaC2E1_of_hypTripleNVE1 H) gβ

/-- `HypS1NVE1 K` closes Leaf `(β)` for `IsBHCCPoly`. -/
theorem gapLeafBetaE1_of_hypS1NVE1 [IsAlgClosed K] [CharZero K] (H : HypS1NVE1 K) :
    GapLeafBetaE1 K :=
  fun P h h5c _ _ ↦
    not_levelInfStratum5c_of_S1NV (allDegCandidate_of_isBHCCPoly h).1 h5c (H P h)

/-- **`hLevel` from `HypS1NVE1 K` alone.** -/
theorem not_layerPoly_eq_zero_of_isBHCCPoly_of_hypS1NVE1 [IsAlgClosed K] [CharZero K]
    (H : HypS1NVE1 K) :
    ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False := by
  intro Q h hL
  obtain ⟨hA, hB⟩ := GlobalO1LevelProp.isBHCCPoly_levelIdeal_implies_stratum5c h hL
  exact not_levelInfStratum5c_of_S1NV (allDegCandidate_of_isBHCCPoly h).1 ⟨hL, hA, hB⟩ (H Q h)

/-! ## 5. The finite edge-section form of `E1Edge` as a closing target -/

/-- For `IsBHCCPoly P`, every direction has an edge whose section minors do not all vanish. -/
theorem exists_not_edgeSectionMinorsZero_of_isBHCCPoly [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hP : IsBHCCPoly P) (d : Fin 4) :
    ∃ w : Vertex 3, ¬ EdgeSectionMinorsZero P d w := by
  obtain ⟨h, hE⟩ := allDegCandidate_of_isBHCCPoly hP
  exact (e1Edge_iff_sectionMinors h.irreducible h.multiAffine h.fullSupport).mp hE d

/-- An `IsBHCCPoly` has no direction all of whose eight edges have vanishing section minors. -/
theorem not_isBHCCPoly_of_edgeSectionMinorsZero [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} {d : Fin 4} (hm : ∀ w : Vertex 3, EdgeSectionMinorsZero P d w) :
    ¬ IsBHCCPoly P := fun hP ↦ by
  obtain ⟨w, hw⟩ := exists_not_edgeSectionMinorsZero_of_isBHCCPoly hP d
  exact hw (hm w)

/-- **`hLevel` from edge-section minors.** If every `AllDegCandidate` in Stratum 5c has a direction
all of whose eight edges have vanishing section minors, then no `IsBHCCPoly Q` has
`layerPoly Q = 0`. The hypothesis is open. -/
theorem not_layerPoly_eq_zero_of_isBHCCPoly_of_sectionMinors [IsAlgClosed K] [CharZero K]
    (H : ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
      ∃ d : Fin 4, ∀ w : Vertex 3, EdgeSectionMinorsZero P d w) :
    ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False := by
  intro Q h hL
  obtain ⟨hA, hB⟩ := GlobalO1LevelProp.isBHCCPoly_levelIdeal_implies_stratum5c h hL
  obtain ⟨d, hd⟩ := H Q (allDegCandidate_of_isBHCCPoly h).1 ⟨hL, hA, hB⟩
  exact not_isBHCCPoly_of_edgeSectionMinorsZero hd h

end LevelInfE1

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
