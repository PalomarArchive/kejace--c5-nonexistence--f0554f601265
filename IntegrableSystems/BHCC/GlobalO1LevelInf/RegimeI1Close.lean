module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Delta
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LevelInfGaps

/-!
# Regime `I₁`: reduction of `GapRegimeI1` to two named open statements (`RegimeI1Close`)

This module does **not** prove `GapRegimeI1 K`. It composes the kernel-checked Regime `I₁`
results and reduces `GapRegimeI1 K` to two named `Prop`s:

* `HypBlock3Wall K`: for every `AllDegCandidate P` in Regime `I₁` and every `s : Fin 4`, the
  Wronskian `W_{lagW3 s}(P)` does not vanish identically on `Block3(0) = {w₀₁ = w₀₂ = w₀₃}`.
  This is step 4 ("lift from `{w₀₁ = w₀₂}` to `Block3(0)`") of the outline in
  `Block3Nonvanish.lean`. That module proves only the `N₃ = {w₀₁ = w₀₂}`, `s = 3` instance
  (`not_wronskianZeroOnPair_N3`); the lift is not formalized.
* `HypRegimeI1Branch3B K`: Branch 3B. If the first-order `W₁`-derivatives
  `(a1Poly P m, b1Poly P m)` are proportional for all `m`, some `a1Poly P m ≠ 0`, and the
  common ratio `b1Poly P m / a1Poly P m` depends on every `y_s`, then `False`.

Kernel-checked inputs:

* `exists_a1Poly_or_b1Poly_ne_zero` (order-2 exclusion, `RegimeI1Order2`);
* `a1Poly_invertPoly_ne_zero_of_b1Poly_ne_zero`, `inRegimeI1_invertPoly`,
  `allDegCandidate_invertPoly` (reduction to `a1Poly P m ≠ 0`);
* `branch3A_prop_of_block3_wronskian` (Branch 3A, rank 2, is impossible given the wall);
* `branch3B_dep_y_of_block3_wronskian` (in Branch 3B the ratio depends on every `y_s`).

Main theorem: `gapRegimeI1_of_hyps : HypBlock3Wall K → HypRegimeI1Branch3B K → GapRegimeI1 K`.

Status of the CAS blueprints for the missing steps (checked 2026-11-28): the scripts
`scripts/cas/o1-level-inf/test_I1_jacobian_rank5.py` and `test_I1_symbolic_det.py` evaluate
Jacobian ranks for *randomly chosen* coefficient polynomials, not for the ratio of an actual
`AllDegCandidate`. They show that the rank is 5 generically, but they do not exclude the
degenerate locus where the determinant vanishes, which is exactly what `HypRegimeI1Branch3B`
must rule out. They are evidence, not a proof.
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

section RegimeI1Close

variable {K : Type*} [Field K]

/-- **Open statement (`Block3(0)` wall).** In Regime `I₁`, no Wronskian `W_{lagW3 s}(P)`
vanishes identically on `Block3(0) = {w₀₁ = w₀₂ = w₀₃}`. -/
def HypBlock3Wall (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → InRegimeI1 P →
    ∀ s : Fin 4, ∃ (x₁' : K) (f : NonTop4 → K),
      eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 s, lagW3_ne_top4V s⟩) ≠ 0

/-- **Open statement (Branch 3B of Regime `I₁`).** Proportional first-order `W₁`-derivatives
whose common ratio depends on every `y_s` are impossible. -/
def HypRegimeI1Branch3B (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → InRegimeI1 P →
    (∀ m₁ m₂ : Fin 4, a1Poly P m₁ * b1Poly P m₂ = b1Poly P m₁ * a1Poly P m₂) →
    ∀ m : Fin 4, a1Poly P m ≠ 0 →
    (∀ s : Fin 4,
      pderiv (Sum.inr (Sum.inr s)) (b1Poly P m) * a1Poly P m -
        b1Poly P m * pderiv (Sum.inr (Sum.inr s)) (a1Poly P m) ≠ 0) →
    False

/-- Regime `I₁` with some `a1Poly P m ≠ 0` is excluded by the two open statements. -/
theorem not_inRegimeI1_of_a1Poly_ne_zero_of_hyps [Infinite K]
    (hWall : HypBlock3Wall K) (h3B : HypRegimeI1Branch3B K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (hI1 : InRegimeI1 P)
    {m : Fin 4} (hm : a1Poly P m ≠ 0) : False := by
  have hW := hWall P h hI1
  have hprop : ∀ m₁ m₂ : Fin 4, a1Poly P m₁ * b1Poly P m₂ = b1Poly P m₁ * a1Poly P m₂ :=
    branch3A_prop_of_block3_wronskian h hI1 (hW 0) (Or.inl (hW 1))
  refine h3B P h hI1 hprop m hm fun s ↦ ?_
  have hd : dIdx 0 ((0 : Fin 5).succAbove s) = s := dIdx_succAbove 0 s
  have := branch3B_dep_y_of_block3_wronskian h hI1 hW (i := (0 : Fin 5).succAbove s)
    (Fin.succAbove_ne 0 s) m hm
  rwa [hd] at this

/-- **Conditional closure of Regime `I₁`.** `HypBlock3Wall K` and `HypRegimeI1Branch3B K`
imply `GapRegimeI1 K`. -/
theorem gapRegimeI1_of_hyps [Infinite K]
    (hWall : HypBlock3Wall K) (h3B : HypRegimeI1Branch3B K) : GapRegimeI1 K := by
  intro P h hI1
  rcases exists_a1Poly_or_b1Poly_ne_zero h hI1 with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact not_inRegimeI1_of_a1Poly_ne_zero_of_hyps hWall h3B h hI1 hm
  · exact not_inRegimeI1_of_a1Poly_ne_zero_of_hyps hWall h3B (allDegCandidate_invertPoly h)
      (inRegimeI1_invertPoly h.multiAffine hI1)
      (a1Poly_invertPoly_ne_zero_of_b1Poly_ne_zero h.multiAffine hI1 hm)

/-- Conditional form of `not_inRegimeI1_of_allDegCandidate`. -/
theorem not_inRegimeI1_of_allDegCandidate_of_hyps [Infinite K]
    (hWall : HypBlock3Wall K) (h3B : HypRegimeI1Branch3B K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) : ¬ InRegimeI1 P :=
  gapRegimeI1_of_hyps hWall h3B P h

end RegimeI1Close

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
