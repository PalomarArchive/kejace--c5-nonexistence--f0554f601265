/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegMain

/-!
# Sing cell `{0,2}`, Theorem RL: the gradient vector and the one-sided dual closure

Shared definitions for the RL route of `docs/conjectures/o1-sing02-close.md`, sections 11-15.

* `rl02Nu c0 .. a5 g0 g2`: the gradient `(0, c, a, g0, 0, g2, 0)` of the cell `{0,2}` as a vector
  `Fin 15 → K` (`cagVec_eq_rl02Nu`).
* `RLDualInv Dom Src ν W`: the set `W` of covectors is invariant for targets `Dom` and sources `Src`
  (the dual form of a subspace closed under `J_i J_j⁻¹`, `i ∈ Dom`, `j ∈ Src`; see
  `reg_closure_dual`).
* `rl_span2_of`, `rl_line_of`: closing steps of the generated dual certificates.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-- The gradient vector `(0, c0..c3, a0..a5, g0, 0, g2, 0)` of the cell `{0,2}`. -/
def rl02Nu (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 : K) : Fin 15 → K :=
  ![0, c0, c1, c2, c3, a0, a1, a2, a3, a4, a5, g0, 0, g2, 0]

/-- The fifteen values of `rl02Nu`. -/
theorem rl02Nu_apply (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 : K) :
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 0 = 0 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 1 = c0 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 2 = c1 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 3 = c2 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 4 = c3 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 5 = a0 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 6 = a1 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 7 = a2 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 8 = a3 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 9 = a4 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 10 = a5 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 11 = g0 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 12 = 0 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 13 = g2 ∧
    rl02Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g2 14 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `cagVec` of a point with `g 1 = g 3 = 0`. -/
theorem cagVec_eq_rl02Nu (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (hg1 : g 1 = 0)
    (hg3 : g 3 = 0) :
    cagVec c a g =
      rl02Nu (c 0) (c 1) (c 2) (c 3) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (g 0) (g 2) := by
  funext r
  fin_cases r <;> simp [cagVec, rl02Nu, hg1, hg3]

/-- The set `W` of covectors is invariant for the targets `Dom` and the sources `Src`. -/
def RLDualInv (Dom Src : Finset (Fin 5)) (ν : Fin 15 → K) (W : Set (Fin 15 → K)) : Prop :=
  ∀ i ∈ Dom, ∀ j ∈ Src, ∀ x : Fin 26 → K,
    (∀ U ∈ W, s03Pair U ν j x = 0) → ∀ U ∈ W, s03Pair U ν i x = 0

theorem rl_span2_of (U e1 e2 : Fin 15 → K) (t1 t2 : K)
    (h : (fun r ↦ U r - (t1 * e1 r + t2 * e2 r)) = 0) : U = t1 • e1 + t2 • e2 := by
  funext r
  have hr := congrFun h r
  simp only [Pi.zero_apply] at hr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hr

theorem rl_line_of (U e1 : Fin 15 → K) (t1 : K)
    (h : (fun r ↦ U r - t1 * e1 r) = 0) : U = t1 • e1 := by
  funext r
  have hr := congrFun h r
  simp only [Pi.zero_apply] at hr
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination hr

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
