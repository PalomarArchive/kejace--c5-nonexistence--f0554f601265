module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaLambda

/-!
# Two zeros in a slot, and `y₀`, `y₃` on `H₁₂`, `H₁₃` (O1 lane BETA)

Small inputs of the paper proof that Stratum 5c with `y₀` alive on `S₁` is empty
(`docs/conjectures/o1-level-inf-beta.md`, §7.3–§7.5, §7.8).

* `eval_update_eq_zero_of_two_zeros`: a polynomial of degree at most one in a slot `σ` that vanishes
  at two values of `σ` vanishes at every value of `σ` (the other coordinates fixed).
* `topAB_eq_zero_of_two_zeros`: for a multiaffine `P`, if `A = B = 0` at two values of a slot, then
  `A = B = 0` at every value of that slot. On a profile this says: two faces that are both
  degenerate on the same line in the direction `σ` have equal solves at `σ`, or the whole line is
  degenerate.
* `h12Alive_y0`, `h12Alive_y3`, `h13Alive_y0`, `h13Alive_y3`: for every `AllDegCandidate`,
  `y₀` and `y₃` are alive on `H₁₂ = {u₁ = u₂}` and on `H₁₃ = {u₁ = u₃}` (from `diagAlive_y0`,
  `diagAlive_y3`).

`GapLeafBeta K` is not proved.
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

section LeafBetaTwoZeros

variable {K : Type*} [Field K]

/-- A polynomial of degree at most one in `σ` with two zeros on a line in the direction `σ` vanishes
on that line. -/
theorem eval_update_eq_zero_of_two_zeros {Q : MvPolynomial NonTop4 K} {σ : NonTop4}
    (hQ : Q.degreeOf σ ≤ 1) (g : NonTop4 → K) {c₁ c₂ : K} (hc : c₁ ≠ c₂)
    (h₁ : eval (update g σ c₁) Q = 0) (h₂ : eval (update g σ c₂) Q = 0) (c : K) :
    eval (update g σ c) Q = 0 := by
  classical
  have e (y : K) := eval_update_of_degreeOf_le_one hQ g y
  rw [e c₁] at h₁
  rw [e c₂] at h₂
  have hD : eval g (pderiv σ Q) = 0 := by
    have h3 : (c₁ - c₂) * eval g (pderiv σ Q) = 0 := by linear_combination h₁ - h₂
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hc)
  rw [hD, mul_zero, zero_add] at h₁
  rw [e c, hD, mul_zero, zero_add]
  exact h₁

/-- **Two zeros in a slot.** For a multiaffine `P`, if `A = B = 0` at two values of the slot `σ`,
then `A = B = 0` at every value of `σ`. -/
theorem topAB_eq_zero_of_two_zeros {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (σ : NonTop4) (g : NonTop4 → K) {c₁ c₂ : K} (hc : c₁ ≠ c₂)
    (h₁ : eval (update g σ c₁) (topASub P) = 0 ∧ eval (update g σ c₁) (topBSub P) = 0)
    (h₂ : eval (update g σ c₂) (topASub P) = 0 ∧ eval (update g σ c₂) (topBSub P) = 0) (c : K) :
    eval (update g σ c) (topASub P) = 0 ∧ eval (update g σ c) (topBSub P) = 0 := by
  have hAdeg : (topASub P).degreeOf σ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) σ
  have hBdeg : (topBSub P).degreeOf σ ≤ 1 := degreeOf_restrictNonTop_le hMA σ
  exact ⟨eval_update_eq_zero_of_two_zeros hAdeg g hc h₁.1 h₂.1 c,
    eval_update_eq_zero_of_two_zeros hBdeg g hc h₁.2 h₂.2 c⟩

/-- The collapse `H₁₂ = {u₁ = u₂}` (the same map as `pairCollapse12` of `RegimeI1CruxAliveBase`, which
cannot be imported together with `CompensationEngine`). -/
def h12Collapse : NonTop4 → NonTop4 := pairCollapse4 (w1Sub 1) (w1Sub 2)

/-- The collapse `H₁₃ = {u₁ = u₃}`. -/
def h13Collapse : NonTop4 → NonTop4 := pairCollapse4 (w1Sub 1) (w1Sub 3)

theorem diagCollapse_h12Collapse : diagCollapse ∘ h12Collapse = diagCollapse := by
  funext v; revert v; decide

theorem diagCollapse_h13Collapse : diagCollapse ∘ h13Collapse = diagCollapse := by
  funext v; revert v; decide

/-- `y₀` is alive on `H₁₂`. -/
theorem h12Alive_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename h12Collapse (wronskianSub P (w3Sub 0)) ≠ 0 := fun h0 ↦
  diagAlive_y0 h (rename_eq_zero_of_comp_eq diagCollapse_h12Collapse h0)

/-- `y₃` is alive on `H₁₂`. -/
theorem h12Alive_y3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename h12Collapse (wronskianSub P (w3Sub 3)) ≠ 0 := fun h0 ↦
  diagAlive_y3 h (rename_eq_zero_of_comp_eq diagCollapse_h12Collapse h0)

/-- `y₀` is alive on `H₁₃`. -/
theorem h13Alive_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename h13Collapse (wronskianSub P (w3Sub 0)) ≠ 0 := fun h0 ↦
  diagAlive_y0 h (rename_eq_zero_of_comp_eq diagCollapse_h13Collapse h0)

/-- `y₃` is alive on `H₁₃`. -/
theorem h13Alive_y3 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename h13Collapse (wronskianSub P (w3Sub 3)) ≠ 0 := fun h0 ↦
  diagAlive_y3 h (rename_eq_zero_of_comp_eq diagCollapse_h13Collapse h0)

end LeafBetaTwoZeros

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
