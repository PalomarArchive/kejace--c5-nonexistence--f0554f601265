/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapCore
public import Mathlib.Data.ENat.SuccOrder

/-!
# Algebraic component comparison for the N12 bootstrap

A height-two image prime containing a coprime indeterminacy pair is minimal over the
pair. Any propagated prime contained in it and still containing the pair is equal to
it. The actual image primes, their containments, and their heights must be constructed
separately; this module makes none of those geometric existence assertions.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial
variable {K : Type*} [Field K]

/-- A nonzero coprime pair cannot be contained in a prime of height below two. -/
theorem two_le_height_of_coprime_mem {σ : Type*} {A B : MvPolynomial σ K}
    (hA : A ≠ 0) (hcop : IsRelPrime A B) (p : Ideal (MvPolynomial σ K)) [p.IsPrime]
    (hAp : A ∈ p) (hBp : B ∈ p) : 2 ≤ p.height := by
  have hp0 : p.height ≠ 0 := by
    intro hz
    have hb := Ideal.height_eq_zero_iff_eq_bot.mp hz
    exact hA (by simpa only [hb, Ideal.mem_bot] using hAp)
  have hp1 : p.height ≠ 1 := fun hh ↦ no_height_one_of_isRelPrime hcop p hh ⟨hAp, hBp⟩
  have hle : 1 ≤ p.height := Order.one_le_iff_ne_zero.mpr hp0
  have hlt : 1 < p.height := lt_of_le_of_ne hle (Ne.symm hp1)
  exact (ENat.add_one_le_iff ENat.one_ne_top).mpr hlt

/-- The component cannot switch once a height-two common image is contained in the
propagated image: reverse the image inclusion to obtain the displayed ideal inclusion. -/
theorem same_prime_of_coprime_of_height_two {σ : Type*} {A B : MvPolynomial σ K}
    (hA : A ≠ 0) (hcop : IsRelPrime A B)
    (p q : Ideal (MvPolynomial σ K)) [p.IsPrime] [q.IsPrime]
    (hp : p.height = 2) (hqp : q ≤ p) (hAq : A ∈ q) (hBq : B ∈ q) : q = p := by
  by_contra hne
  have hlt : q < p := lt_of_le_of_ne hqp hne
  have hq := two_le_height_of_coprime_mem hA hcop q hAq hBq
  have hbad : (3 : ℕ∞) ≤ 2 := calc
    3 = (2 : ℕ∞) + 1 := rfl
    _ ≤ q.height + 1 := by simpa only [add_comm] using add_le_add_right hq 1
    _ ≤ p.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    _ = 2 := hp
  norm_num at hbad

/-- A height-two prime containing the coprime pair is an actual minimal prime over it. -/
theorem minimal_prime_of_coprime_of_height_two {σ : Type*} {A B : MvPolynomial σ K}
    (hA : A ≠ 0) (hcop : IsRelPrime A B)
    (p : Ideal (MvPolynomial σ K)) [p.IsPrime] (hp : p.height = 2)
    (hAp : A ∈ p) (hBp : B ∈ p) : (Ideal.span ({A, B} : Set (MvPolynomial σ K))).IsMinimalPrime p := by
  have hspan : Ideal.span ({A, B} : Set (MvPolynomial σ K)) ≤ p := by
    rw [Ideal.span_le]
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact hAp
    · exact Set.mem_singleton_iff.mp ha ▸ hBp
  refine ⟨⟨inferInstance, hspan⟩, ?_⟩
  intro q hq hqp
  haveI : q.IsPrime := hq.1
  have hAq := hq.2 (Ideal.subset_span (by simp : A ∈ ({A, B} : Set _)))
  have hBq := hq.2 (Ideal.subset_span (by simp : B ∈ ({A, B} : Set _)))
  exact (same_prime_of_coprime_of_height_two hA hcop p q hp hqp hAq hBq).ge

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
