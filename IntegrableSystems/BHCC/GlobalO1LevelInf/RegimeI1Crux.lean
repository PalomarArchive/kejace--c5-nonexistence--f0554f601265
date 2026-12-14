module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Sweeps

/-!
# Regime `I₁`: the residual split into two engine statements and a crux (`RegimeI1Crux`, lane L8t)

This module does **not** prove that Regime `I₁` is empty. It splits the open statement
`HypRegimeI1Residual K` (module `RegimeI1Sweeps`) into three exact open statements. The first two have
paper proofs (`docs/conjectures/o1-level-inf-l8t.md` §3, not verified by a round, not kernel-checked);
the third is the part for which no argument is known.

Setting: an `AllDegCandidate P` in Regime `I₁`, placement `diagCollapse5`, slots on
`T₀ = {u₁ = u₂ = u₃}` (`TripleAlive`, `TripleDead`).

* `HypRegimeI1AlphaRule K` (**open**): if `y₀` is alive on `T₀`, then `w₀₁, w₀₂, w₀₃, w₁₃, y₂` are
  dead on `T₀`. (Paper: the vertex `e₀` lies in lowers `1, …, 4` at the dead slot `u₀` and in upper
  `0` only, as its slot `b`. If `y₀` is alive, upper `0` has a dense profile, so its top depends on
  `e₀`, and the `c₀` identity forces every upper `i ≥ 1` to be degenerate for all `c₀`. A degenerate
  upper `i` allows at most one direction of motion of its three lower inputs.)
* `HypRegimeI1GraphRule K` (**open**): if `y₀` is alive on `T₀`, then `b` is dead on `T₀`. (Paper:
  otherwise the degenerate uppers give a component of `V(A, B)` of codimension 2 of graph type, and
  the pointwise `c₀` lemma `wronskian_upperSubst_eq_zero_of_lowerAB_zero` on it contradicts
  `wronskianSub_ne_zero`.)
* `RegimeI1CruxDead P`: `w₁₂, w₂₃` are dead and the alive slots lie in `{y₀}`, or in `{w₁₃, y₂}`, or
  in `{b, w₀₁, w₀₂, w₀₃, y₁, y₂, y₃}`.
* `HypRegimeI1Crux K` (**open**): no `AllDegCandidate` in Regime `I₁` satisfies `RegimeI1CruxDead`.
* `gapRegimeI1_of_alphaRule_graphRule_crux`: the three statements give `GapRegimeI1 K`.
* `hypRegimeI1Crux_of_gapRegimeI1`, `hypRegimeI1AlphaRule_of_gapRegimeI1`,
  `hypRegimeI1GraphRule_of_gapRegimeI1`: each of the three follows from `GapRegimeI1 K`, so nothing
  stronger than `GapRegimeI1 K` is asked.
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

section RegimeI1Crux

variable {K : Type*} [Field K]

/-- **Open statement (`α`-rule).** In Regime `I₁`, if `y₀` is alive on `T₀`, then
`w₀₁, w₀₂, w₀₃, w₁₃, y₂` are dead on `T₀`. -/
def HypRegimeI1AlphaRule (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → InRegimeI1 P → TripleAlive P (w3Sub 0) →
    TripleDead P (w2Sub 0 1 (by decide)) ∧ TripleDead P (w2Sub 0 2 (by decide)) ∧
    TripleDead P (w2Sub 0 3 (by decide)) ∧ TripleDead P (w2Sub 1 3 (by decide)) ∧
    TripleDead P (w3Sub 2)

/-- **Open statement (graph rule).** In Regime `I₁`, if `y₀` is alive on `T₀`, then `b` is dead on
`T₀`. -/
def HypRegimeI1GraphRule (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → InRegimeI1 P → TripleAlive P (w3Sub 0) →
    TripleDead P bSub

/-- The three dead patterns of the crux: `w₁₂, w₂₃` are dead and the alive slots lie in `{y₀}`, or in
`{w₁₃, y₂}`, or in `{b, w₀₁, w₀₂, w₀₃, y₁, y₂, y₃}`. -/
def RegimeI1CruxDead (P : MvPolynomial (Vertex 4) K) : Prop :=
  TripleDead P (w2Sub 1 2 (by decide)) ∧ TripleDead P (w2Sub 2 3 (by decide)) ∧
  ((TripleDead P bSub ∧ TripleDead P (w2Sub 0 1 (by decide)) ∧
      TripleDead P (w2Sub 0 2 (by decide)) ∧ TripleDead P (w2Sub 0 3 (by decide)) ∧
      TripleDead P (w2Sub 1 3 (by decide)) ∧ TripleDead P (w3Sub 1) ∧ TripleDead P (w3Sub 2) ∧
      TripleDead P (w3Sub 3)) ∨
    (TripleDead P bSub ∧ TripleDead P (w2Sub 0 1 (by decide)) ∧
      TripleDead P (w2Sub 0 2 (by decide)) ∧ TripleDead P (w2Sub 0 3 (by decide)) ∧
      TripleDead P (w3Sub 0) ∧ TripleDead P (w3Sub 1) ∧ TripleDead P (w3Sub 3)) ∨
    (TripleDead P (w2Sub 1 3 (by decide)) ∧ TripleDead P (w3Sub 0)))

/-- **Open statement (crux).** No `AllDegCandidate` in Regime `I₁` satisfies `RegimeI1CruxDead`. -/
def HypRegimeI1Crux (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → InRegimeI1 P → RegimeI1CruxDead P → False

/-- With the `α`-rule and the graph rule, the residual of `RegimeI1Sweeps` is the crux pattern. -/
theorem regimeI1CruxDead_of_inRegimeI1 [Infinite K] (Hα : HypRegimeI1AlphaRule K)
    (Hg : HypRegimeI1GraphRule K) {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hI1 : InRegimeI1 P) : RegimeI1CruxDead P := by
  obtain ⟨d12, d23, hres⟩ := regimeI1ResidualDead_of_inRegimeI1 h hI1
  refine ⟨d12, d23, ?_⟩
  by_cases hy0 : TripleDead P (w3Sub 0)
  · rcases hres with ⟨db, d01, d02, d03, dy1, dy3⟩ | ⟨d13, -, -, -⟩ | ⟨d13, -⟩
    · exact Or.inr (Or.inl ⟨db, d01, d02, d03, hy0, dy1, dy3⟩)
    · exact Or.inr (Or.inr ⟨d13, hy0⟩)
    · exact Or.inr (Or.inr ⟨d13, hy0⟩)
  · obtain ⟨d01, d02, d03, d13, dy2⟩ := Hα P h hI1 hy0
    have db := Hg P h hI1 hy0
    rcases hres with ⟨-, -, -, -, dy1, dy3⟩ | ⟨-, dy1, -, dy3⟩ | ⟨-, dy0⟩
    · exact Or.inl ⟨db, d01, d02, d03, d13, dy1, dy2, dy3⟩
    · exact Or.inl ⟨db, d01, d02, d03, d13, dy1, dy2, dy3⟩
    · exact absurd dy0 hy0

/-- **Regime `I₁` from the three open statements.** -/
theorem gapRegimeI1_of_alphaRule_graphRule_crux [Infinite K] (Hα : HypRegimeI1AlphaRule K)
    (Hg : HypRegimeI1GraphRule K) (Hc : HypRegimeI1Crux K) : GapRegimeI1 K :=
  fun P h hI1 ↦ Hc P h hI1 (regimeI1CruxDead_of_inRegimeI1 Hα Hg h hI1)

theorem hypRegimeI1Crux_of_gapRegimeI1 (g : GapRegimeI1 K) : HypRegimeI1Crux K :=
  fun P h hI1 _ ↦ g P h hI1

theorem hypRegimeI1AlphaRule_of_gapRegimeI1 (g : GapRegimeI1 K) : HypRegimeI1AlphaRule K :=
  fun P h hI1 _ ↦ (g P h hI1).elim

theorem hypRegimeI1GraphRule_of_gapRegimeI1 (g : GapRegimeI1 K) : HypRegimeI1GraphRule K :=
  fun P h hI1 _ ↦ (g P h hI1).elim

end RegimeI1Crux

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
