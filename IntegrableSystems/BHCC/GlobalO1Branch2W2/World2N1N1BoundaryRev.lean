module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1Boundary

/-!
# World II, stratum `(1,1)`, boundary pairs: the algebraic step for `n₀ = 3` (lane L4s)

`crossΞ_zero_of_poleLimits_rev` is `crossΞ_zero_of_poleLimits` with the four slots reversed
(`n ↦ 3 - n`): the form needed for the pair `(3,2)`, whose limit configurations C1′, C3′
(`docs/conjectures/o1-branch2-world2.md`, §15.5) are the mirror images of C1, C3 of the pair
`(0,1)`. Kernel-checked; no statement about `HypWorldIIN11` is proved here.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open MvPolynomial Function

section World2N1N1BoundaryRevSec

variable {K : Type*} [Field K]

omit [Field K] in
private theorem vec4_comp_rev (x0 x1 x2 x3 : K) :
    (![x0, x1, x2, x3] : Fin 4 → K) ∘ Fin.rev = ![x3, x2, x1, x0] := by
  funext n
  fin_cases n <;> rfl

private theorem crossΞ_rename_rev (A B : MvPolynomial (Fin 4) K) (v v' : Fin 4 → K) :
    crossΞ (rename Fin.rev A) (rename Fin.rev B) v v' = crossΞ A B (v ∘ Fin.rev) (v' ∘ Fin.rev) := by
  unfold crossΞ
  simp only [eval_rename]

/-- **Kernel-checked (Lemma 15.3 of `docs/conjectures/o1-branch2-world2.md` for `n₀ = 3`).** Let
`A`, `B` have degree at most one in the value at slot `2`, and let `A ≠ 0` at the diagonal point
`(φ, φ, φ, φ)`. If the cross identities
* `h1`: between `(φ, φ, τ, τ)` and `(φ, a, τ, τ)`,
* `h2`: between `(φ, a, τ, τ)` and `(b, a, τ, τ)`,
* `h3`: between `(b, a, φ, τ)` and `(b, a, τ, τ)`
hold for all `τ, a, b`, then the cross identity holds for every two points with the same value at
slot `3`. -/
theorem crossΞ_zero_of_poleLimits_rev [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hA : A.degreeOf 2 ≤ 1) (hB : B.degreeOf 2 ≤ 1) {φ : K}
    (hG1 : eval ![φ, φ, φ, φ] A ≠ 0)
    (h1 : ∀ τ a : K, crossΞ A B ![φ, φ, τ, τ] ![φ, a, τ, τ] = 0)
    (h2 : ∀ τ a b : K, crossΞ A B ![φ, a, τ, τ] ![b, a, τ, τ] = 0)
    (h3 : ∀ τ a b : K, crossΞ A B ![b, a, φ, τ] ![b, a, τ, τ] = 0)
    (u u' : Fin 4 → K) (h0 : u 3 = u' 3) : crossΞ A B u u' = 0 := by
  have h21 : (1 : Fin 4) = Fin.rev 2 := by decide
  have hA' : (rename Fin.rev A).degreeOf 1 ≤ 1 := by
    rw [h21, degreeOf_rename_of_injective Fin.rev_injective]
    exact hA
  have hB' : (rename Fin.rev B).degreeOf 1 ≤ 1 := by
    rw [h21, degreeOf_rename_of_injective Fin.rev_injective]
    exact hB
  have hG1' : eval ![φ, φ, φ, φ] (rename Fin.rev A) ≠ 0 := by
    rw [eval_rename, vec4_comp_rev]
    exact hG1
  have key := crossΞ_zero_of_poleLimits hA' hB' hG1'
    (fun τ a ↦ by rw [crossΞ_rename_rev, vec4_comp_rev, vec4_comp_rev]; exact h1 τ a)
    (fun τ a b ↦ by rw [crossΞ_rename_rev, vec4_comp_rev, vec4_comp_rev]; exact h2 τ a b)
    (fun τ a b ↦ by rw [crossΞ_rename_rev, vec4_comp_rev, vec4_comp_rev]; exact h3 τ a b)
    (u ∘ Fin.rev) (u' ∘ Fin.rev) (by simpa using h0)
  rw [crossΞ_rename_rev] at key
  have hrr : ∀ w : Fin 4 → K, (w ∘ Fin.rev) ∘ Fin.rev = w := by
    intro w
    funext n
    simp
  rw [hrr u, hrr u'] at key
  exact key

end World2N1N1BoundaryRevSec

end IntegrableSystems.BHCC.GlobalO1Branch2W2
