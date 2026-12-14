module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaDischarge

/-!
# Stratum 5c (`(∞, ∞)`): exact reduction to four open statements (`LevelInfGaps`)

This module does **not** prove that Stratum 5c is empty. It packages what is kernel-checked in
`GlobalO1LevelInf/` as one conditional theorem. Each remaining open obligation is stated as a `Prop`,
and the theorem shows that these four `Prop`s together exclude Stratum 5c for every `AllDegCandidate P`
over an infinite field, and so for every `IsBHCCPoly P` over an algebraically closed field of
characteristic zero.

The four open statements:

* `GapRegimeI1 K`: no `AllDegCandidate P` lies in Regime `I₁`, i.e. `P` does not vanish on
  `{W₁ = x₁⁴}`. Stratum 5c is not assumed.
* `GapLeafAlphaC1Const K`: the case `(C1)` of `leafAlpha_zariski_dichotomy` in which
  `c = -β₀/α₀` does not depend on `x₀`. (`(C1)` with `x₀`-dependence is already discharged by
  `leafAlpha_C1_depX0_imp_complement_inRegimeI1`.)
* `GapLeafAlphaC2 K`: the case `(C2)` of `leafAlpha_zariski_dichotomy`, where `Ω₆` divides
  `α₀ ∂_{u₀} B - β₀ ∂_{u₀} A`.
* `GapLeafBeta K`: Leaf `(β)`, i.e. Stratum 5c with `¬ VanishFourS1Blocks P` (and `P ∉ I₁`).

The case `w1DiagAlpha P = 0` of Leaf `(α)` reduces to `w1DiagAlpha ≠ 0` for `invertPoly P` via
`w1DiagAlpha_invertPoly_ne_zero`. Every application of `GapRegimeI1` (to `P`, `invertPoly P`, or
`complementPoly P`) is justified by `allDegCandidate_invertPoly` and
`allDegCandidate_complementPoly`.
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

section LevelInfGaps

variable {K : Type*} [Field K]

/-- `α₀(x₀, x₁) = w1DiagAlpha P (x₀, x₁, y₀)` as a polynomial in `(x₀, x₁)`. -/
def leafAlpha0 (P : MvPolynomial (Vertex 4) K) (y₀ : Fin 4 → K) : MvPolynomial (Fin 2) K :=
  aeval (Sum.elim (X : Fin 2 → MvPolynomial (Fin 2) K) (fun m ↦ C (y₀ m))) (w1DiagAlpha P)

/-- `β₀(x₀, x₁) = w1DiagBeta P (x₀, x₁, y₀)` as a polynomial in `(x₀, x₁)`. -/
def leafBeta0 (P : MvPolynomial (Vertex 4) K) (y₀ : Fin 4 → K) : MvPolynomial (Fin 2) K :=
  aeval (Sum.elim (X : Fin 2 → MvPolynomial (Fin 2) K) (fun m ↦ C (y₀ m))) (w1DiagBeta P)

/-- Alternative `(C1)` of `leafAlpha_zariski_dichotomy`. -/
def LeafAlphaC1 (P : MvPolynomial (Vertex 4) K) (y₀ : Fin 4 → K) : Prop :=
  ∀ x₀ x₁ : K, eval ![x₀, x₁] (leafAlpha0 P y₀) ≠ 0 →
    ∀ (u : Fin 4 → K) (w : Fin 6 → K),
      eval (w3ConstProf x₁ u w (-eval ![x₀, x₁] (leafBeta0 P y₀) / eval ![x₀, x₁] (leafAlpha0 P y₀)))
          (topASub P) = 0 ∧
      eval (w3ConstProf x₁ u w (-eval ![x₀, x₁] (leafBeta0 P y₀) / eval ![x₀, x₁] (leafAlpha0 P y₀)))
          (topBSub P) = 0

/-- Alternative `(C2)` of `leafAlpha_zariski_dichotomy`. -/
def LeafAlphaC2 (P : MvPolynomial (Vertex 4) K) (y₀ : Fin 4 → K) : Prop :=
  ∀ x₀ x₁ : K, eval ![x₀, x₁] (leafAlpha0 P y₀) ≠ 0 →
    rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K)) ∣
      aeval (wySubAt x₀ x₁)
        (C (eval ![x₀, x₁] (leafAlpha0 P y₀)) * pderiv lagW1_0 (topBSub P) -
         C (eval ![x₀, x₁] (leafBeta0 P y₀)) * pderiv lagW1_0 (topASub P))

/-- **Open statement (Regime `I₁`).** No `AllDegCandidate` vanishes on `{W₁ = x₁⁴}`. -/
def GapRegimeI1 (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → ¬ InRegimeI1 P

/-- **Open statement (Leaf `(α)`, `(C1)` with `c` independent of `x₀`).** -/
def GapLeafAlphaC1Const (K : Type*) [Field K] : Prop :=
  ∀ (P : MvPolynomial (Vertex 4) K) (y₀ : Fin 4 → K),
    AllDegCandidate P → VanishFourS1Blocks P → ¬ InRegimeI1 P → ¬ InRegimeI1 (complementPoly P) →
    leafAlpha0 P y₀ ≠ 0 → LeafAlphaC1 P y₀ →
    (∀ x₀₁ x₀₂ x₁ : K,
      eval ![x₀₁, x₁] (leafAlpha0 P y₀) * eval ![x₀₂, x₁] (leafBeta0 P y₀) =
        eval ![x₀₁, x₁] (leafBeta0 P y₀) * eval ![x₀₂, x₁] (leafAlpha0 P y₀)) →
    False

/-- **Open statement (Leaf `(α)`, `(C2)`).** -/
def GapLeafAlphaC2 (K : Type*) [Field K] : Prop :=
  ∀ (P : MvPolynomial (Vertex 4) K) (y₀ : Fin 4 → K),
    AllDegCandidate P → VanishFourS1Blocks P → ¬ InRegimeI1 P →
    leafAlpha0 P y₀ ≠ 0 → LeafAlphaC2 P y₀ → False

/-- **Open statement (Leaf `(β)`).** -/
def GapLeafBeta (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K,
    AllDegCandidate P → LevelInfStratum5c P → ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P → False

/-- A nonzero `F` in `(x₀, x₁, y)` admits `y₀` with `F(·, ·, y₀) ≠ 0`. -/
theorem exists_y₀_leafAlpha0_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hα : w1DiagAlpha P ≠ 0) : ∃ y₀ : Fin 4 → K, leafAlpha0 P y₀ ≠ 0 := by
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hα
  refine ⟨fun m ↦ g (Sum.inr m), fun h0 ↦ hg ?_⟩
  have h1 := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ g (Sum.inl i))) h0
  rw [leafAlpha0, eval_aeval_eq, map_zero] at h1
  rw [← h1]
  refine congrArg (fun x ↦ MvPolynomial.eval x (w1DiagAlpha P)) (funext fun v ↦ ?_)
  cases v with
  | inl i => simp
  | inr m => simp

/-- Leaf `(α)` with `w1DiagAlpha P ≠ 0` is excluded by the three open statements on `I₁`, `(C1)`, `(C2)`. -/
theorem leafAlpha_false_of_gaps_of_alpha_ne [Infinite K]
    (gI1 : GapRegimeI1 K) (gC1 : GapLeafAlphaC1Const K) (gC2 : GapLeafAlphaC2 K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (h4S1 : VanishFourS1Blocks P)
    (hnI1 : ¬ InRegimeI1 P) (hα : w1DiagAlpha P ≠ 0) : False := by
  obtain ⟨y₀, hy₀⟩ := exists_y₀_leafAlpha0_ne_zero hα
  have hdich := leafAlpha_zariski_dichotomy h h4S1 hα y₀ hy₀
  rcases hdich with hC1 | hC2
  · by_cases hdep : ∃ x₀₁ x₀₂ x₁ : K,
        eval ![x₀₁, x₁] (leafAlpha0 P y₀) * eval ![x₀₂, x₁] (leafBeta0 P y₀) ≠
          eval ![x₀₁, x₁] (leafBeta0 P y₀) * eval ![x₀₂, x₁] (leafAlpha0 P y₀)
    · exact gI1 _ (allDegCandidate_complementPoly h)
        (leafAlpha_C1_depX0_imp_complement_inRegimeI1 h.multiAffine
          (leafAlpha0 P y₀) (leafBeta0 P y₀) hC1 hdep)
    · push Not at hdep
      exact gC1 P y₀ h h4S1 hnI1 (gI1 _ (allDegCandidate_complementPoly h)) hy₀ hC1 hdep
  · exact gC2 P y₀ h h4S1 hnI1 hy₀ hC2

/-- Leaf `(α)` (`¬ InRegimeI1 P ∧ VanishFourS1Blocks P`) is excluded by the open statements. -/
theorem leafAlpha_false_of_gaps [Infinite K]
    (gI1 : GapRegimeI1 K) (gC1 : GapLeafAlphaC1Const K) (gC2 : GapLeafAlphaC2 K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (h4S1 : VanishFourS1Blocks P)
    (hnI1 : ¬ InRegimeI1 P) : False := by
  by_cases hα : w1DiagAlpha P = 0
  · have hQ := allDegCandidate_invertPoly h
    have h4Q := vanishFourS1Blocks_invertPoly h.multiAffine h4S1
    have hnQ : ¬ InRegimeI1 (invertPoly P) := gI1 _ hQ
    exact leafAlpha_false_of_gaps_of_alpha_ne gI1 gC1 gC2 hQ h4Q hnQ
      (w1DiagAlpha_invertPoly_ne_zero h h4S1 hα hnI1)
  · exact leafAlpha_false_of_gaps_of_alpha_ne gI1 gC1 gC2 h h4S1 hnI1 hα

/-- **Conditional exclusion of Stratum 5c.** Over any infinite field, the four open statements
`GapRegimeI1`, `GapLeafAlphaC1Const`, `GapLeafAlphaC2`, `GapLeafBeta` exclude Stratum 5c for every
`AllDegCandidate P`. -/
theorem allDegCandidate_not_levelInf_of_gaps [Infinite K]
    (gI1 : GapRegimeI1 K) (gC1 : GapLeafAlphaC1Const K) (gC2 : GapLeafAlphaC2 K)
    (gβ : GapLeafBeta K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (h5c : LevelInfStratum5c P) : False := by
  rcases allDegCandidate_levelInf_exhaustive_reduction h h5c with
    ⟨hI1, -⟩ | ⟨hnI1, h4S1, -, -⟩ | ⟨h4, -⟩
  · exact gI1 P h hI1
  · exact leafAlpha_false_of_gaps gI1 gC1 gC2 h h4S1 hnI1
  · exact gβ P h h5c (gI1 P h) h4

/-- **Conditional exclusion of Stratum 5c for `IsBHCCPoly`**, with the requested hypotheses
`layerPoly P = 0`, `topA ≡ 0`, `topB ≡ 0`, plus the four open statements. -/
theorem not_levelInf_stratum5c_of_isBHCCPoly_of_gaps [IsAlgClosed K] [CharZero K]
    (gI1 : GapRegimeI1 K) (gC1 : GapLeafAlphaC1Const K) (gC2 : GapLeafAlphaC2 K)
    (gβ : GapLeafBeta K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) (hL : layerPoly P = 0)
    (hA : ∀ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ = 0) (hB : ∀ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ = 0) : False :=
  allDegCandidate_not_levelInf_of_gaps gI1 gC1 gC2 gβ (allDegCandidate_of_isBHCCPoly h).1 ⟨hL, hA, hB⟩

end LevelInfGaps

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
