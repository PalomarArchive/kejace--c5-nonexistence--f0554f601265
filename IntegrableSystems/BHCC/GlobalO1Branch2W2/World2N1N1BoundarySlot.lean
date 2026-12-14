module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1Boundary

/-!
# World II, stratum `(1,1)`, boundary pairs: the slot principle (lane L4s)

Kernel-checked algebra for the shorter proof of Theorem 15.5 of
`docs/conjectures/o1-branch2-world2.md` (§15.10). No statement about `HypWorldIIN11` is proved here.

* `crossΞ_slot`: for a pair `A`, `B` of degree at most one in the value at slot `n`, one cross
  identity between two points that differ only at slot `n`, with different values there, gives the
  cross identity for every two values at slot `n` (the slot Wronskian vanishes at the other
  coordinates).
* `crossΞ_zero_of_slots` (Lemma 15.7 of the dossier, `n₀ = 0`): if the quotient `-B/A` does not
  depend on slot `1`, does not depend on slot `3` on the plane `u₀ = u₁`, and does not depend on
  slot `2` on the line `u₀ = u₁`, `u₃ = φ`, then it depends only on slot `0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open MvPolynomial Function
open IntegrableSystems.BHCC

section World2N1N1BoundarySlotSec

variable {K : Type*} [Field K]

/-- **Kernel-checked (slot principle).** Let `A`, `B` have degree at most one in the value at slot
`n`. If the cross identity holds between `v` with value `x` at slot `n` and `v` with value `x' ≠ x`
at slot `n`, it holds for every two values at slot `n`. -/
theorem crossΞ_slot {A B : MvPolynomial (Fin 4) K} {n : Fin 4}
    (hA : A.degreeOf n ≤ 1) (hB : B.degreeOf n ≤ 1) (v : Fin 4 → K) {x x' : K} (hx : x ≠ x')
    (h : crossΞ A B (update v n x) (update v n x') = 0) (y y' : K) :
    crossΞ A B (update v n y) (update v n y') = 0 := by
  have hAy := eval_update_of_degreeOf_le_one hA v
  have hBy := eval_update_of_degreeOf_le_one hB v
  unfold crossΞ at h ⊢
  rw [hAy x, hAy x', hBy x, hBy x'] at h
  rw [hAy y, hAy y', hBy y, hBy y']
  have hW : eval v (pderiv n B) * eval (update v n 0) A -
      eval (update v n 0) B * eval v (pderiv n A) = 0 := by
    have h' : (x - x') * (eval v (pderiv n B) * eval (update v n 0) A -
        eval (update v n 0) B * eval v (pderiv n A)) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hx)
  linear_combination (y - y') * hW

/-- **Kernel-checked (Lemma 15.7 of `docs/conjectures/o1-branch2-world2.md`, `n₀ = 0`).** Let `A`,
`B` have degree at most one in the value at slot `1` and `A ≠ 0` at the diagonal point
`(φ, φ, φ, φ)`. If
* `ha`: the pair `(B, A)` does not depend on slot `1` (cross identity between `(τ, c, a, b)` and
  `(τ, τ, a, b)`),
* `hb`: on the plane `u₀ = u₁` it does not depend on slot `3` (between `(τ, τ, a, b)` and
  `(τ, τ, a, φ)`),
* `hc`: on the line `u₀ = u₁`, `u₃ = φ` it does not depend on slot `2` (between `(τ, τ, a, φ)` and
  `(τ, τ, φ, φ)`),
then the cross identity holds for every two points with the same value at slot `0`. -/
theorem crossΞ_zero_of_slots [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hA : A.degreeOf 1 ≤ 1) (hB : B.degreeOf 1 ≤ 1) {φ : K}
    (hG1 : eval ![φ, φ, φ, φ] A ≠ 0)
    (ha : ∀ τ c a b : K, crossΞ A B ![τ, c, a, b] ![τ, τ, a, b] = 0)
    (hb : ∀ τ a b : K, crossΞ A B ![τ, τ, a, b] ![τ, τ, a, φ] = 0)
    (hc : ∀ τ a : K, crossΞ A B ![τ, τ, a, φ] ![τ, τ, φ, φ] = 0)
    (u u' : Fin 4 → K) (h0 : u 0 = u' 0) : crossΞ A B u u' = 0 :=
  crossΞ_zero_of_poleLimits hA hB hG1 (fun τ a ↦ crossΞ_symm A B (hc τ a))
    (fun τ a b ↦ crossΞ_symm A B (hb τ a b)) (fun τ a b ↦ ha τ φ a b) u u' h0

end World2N1N1BoundarySlotSec

end IntegrableSystems.BHCC.GlobalO1Branch2W2
