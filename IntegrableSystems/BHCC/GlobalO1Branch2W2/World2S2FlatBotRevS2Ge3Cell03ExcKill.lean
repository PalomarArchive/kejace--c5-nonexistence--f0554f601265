/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03LO04Cubic
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03LO04Main

/-!
# The DPV cell `{0,3}`, `a = 0`: semi-invariants that do not involve one of the slots `w23`, `l1`, `l2`

For every `ρ ≠ 0` (no exceptional hypothesis): a multiaffine homogeneous semi-invariant `P` of
`M = mSub ρ` with `∂_j P = 0` for one `j ∈ {5, 7, 8}` (the slots `w23`, `l1`, `l2`) is a constant or
a multiple of `λ₁ = lam1 ρ` (`semiInv_const_or_lam1_of_pderiv5/7/8`).

Proof. `∂_p (P ∘ M) = (∂_{M p} P) ∘ M` and `P ∘ M = κ P` with `M` invertible give
`∂_p P = 0 → ∂_{M p} P = 0` (`dd_eq_zero_mVec`). The nine vectors `M^k e_j`, `k = 0, …, 8`, lie in
`ker λ₁` and span it: the determinant is `± ρ^13`, `ρ^11`, `ρ^14` for `j = 5, 7, 8`. The generated
certificates `kill_core5/7/8` (linear combinations whose divisors are `n ρ^a`) give `∂_a P = 0` for
`a ∉ {3, 6, 9}`, `∂_3 P = -ρ ∂_6 P`, `∂_9 P = ρ ∂_6 P`. Then `∂_6 P` has all partial derivatives
zero, and Euler's identity gives `P = c` or `P = c λ₁` (`const_or_lam1_of_kill`).

The block after `GENERATED` is written by `scripts/cas/o1-cell03-exc-lean/gen_kill.py`, which also
checks every step exactly.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc

open MvPolynomial
open IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04

variable {K : Type*} [Field K]

/-- Cancel a nonzero factor `n r^a` in a domain of characteristic zero. -/
theorem cancel_pow {A : Type*} [CommRing A] [IsDomain A] [CharZero A] {r : A} (h0 : r ≠ 0)
    (n a : ℕ) (hn : n ≠ 0) {S : A} (h : (n : A) * r ^ a * S = 0) : S = 0 :=
  (mul_eq_zero.mp h).resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ h0))

/-- `∂_p P = 0` passes to `∂_{M p} P = 0` for a semi-invariant `P` of `M`. -/
theorem dd_eq_zero_mVec {ρ κ : K} (hρ : ρ ≠ 0) {P : MvPolynomial (Fin 10) K} (hP : SemiInv ρ κ P)
    {p : Fin 10 → K} (h : dd p P = 0) : dd (mVec ρ p) P = 0 := by
  have h1 : aeval (mSub ρ) (dd (mVec ρ p) P) = 0 := by
    rw [← dd_aeval_mSub, hP, dd_C_mul, h, mul_zero]
  have h2 := congrArg (aeval (mInvSub ρ)) h1
  rwa [aeval_mInvSub_mSub hρ, map_zero] at h2

theorem dd_eq_zero_of_smul {p q : Fin 10 → K} {c : K} (hc : c ≠ 0) (hpq : p = fun i => c * q i)
    {P : MvPolynomial (Fin 10) K} (h : dd p P = 0) : dd q P = 0 := by
  rw [hpq, dd_smul] at h
  exact (mul_eq_zero.mp h).resolve_left (C_ne_zero.2 hc)

/-- One step along the orbit: if `M p = c q` with `c ≠ 0`, then `∂_p P = 0` gives `∂_q P = 0`. -/
theorem dd_step {ρ κ : K} (hρ : ρ ≠ 0) {P : MvPolynomial (Fin 10) K} (hP : SemiInv ρ κ P)
    {p q : Fin 10 → K} {c : K} (hc : c ≠ 0) (hpq : mVec ρ p = fun i => c * q i)
    (h : dd p P = 0) : dd q P = 0 :=
  dd_eq_zero_of_smul hc hpq (dd_eq_zero_mVec hρ hP h)

/-- The first partial derivatives of `P` as a function of the slot. -/
def D1 (P : MvPolynomial (Fin 10) K) (a : Fin 10) : MvPolynomial (Fin 10) K := pderiv a P

/-- From `∂_p P = 0` for an explicit `p`, the linear relation between the first derivatives. -/
macro "drow_tac " h:term:max : tactic => `(tactic| (
  have h1 := $h
  rw [dd_apply, sum10] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul,
    add_zero, zero_add, map_one, one_mul, map_sub, map_pow, map_neg, map_add, map_mul,
    map_ofNat] at h1
  unfold D1
  linear_combination h1))

/-- A homogeneous polynomial of nonzero degree with all partial derivatives zero is zero. -/
theorem eq_zero_of_pderiv_eq_zero [CharZero K] {Q : MvPolynomial (Fin 10) K} {m : ℕ}
    (hQ : Q.IsHomogeneous m) (hm : m ≠ 0) (h : ∀ j, pderiv j Q = 0) : Q = 0 := by
  have hh := hQ.sum_X_mul_pderiv
  simp only [h, mul_zero, Finset.sum_const_zero] at hh
  exact eq_zero_of_nsmul hm hh.symm

theorem isHomogeneous_lam1 (ρ : K) : (lam1 ρ).IsHomogeneous 1 := by
  unfold lam1
  exact ((isHomogeneous_X K 6).add (isHomogeneous_C_mul_X ρ 9)).sub (isHomogeneous_C_mul_X ρ 3)

theorem pderiv_lam1 (ρ : K) (j : Fin 10) :
    pderiv j (lam1 ρ) = if j = 6 then 1 else if j = 9 then C ρ else if j = 3 then -C ρ else 0 := by
  fin_cases j <;> simp [lam1, pderiv_X]

/-- **From the derivative relations to the form.** A multiaffine homogeneous `P` with `∂_a P = 0`
for `a ∉ {3, 6, 9}`, `∂_3 P = -ρ ∂_6 P` and `∂_9 P = ρ ∂_6 P` is a constant or a multiple of
`λ₁`. -/
theorem const_or_lam1_of_kill [CharZero K] {ρ : K} {P : MvPolynomial (Fin 10) K} {n : ℕ}
    (hhom : P.IsHomogeneous n) (hMA : IsMA P)
    (h0 : pderiv 0 P = 0) (h1 : pderiv 1 P = 0) (h2 : pderiv 2 P = 0) (h4 : pderiv 4 P = 0)
    (h5 : pderiv 5 P = 0) (h7 : pderiv 7 P = 0) (h8 : pderiv 8 P = 0)
    (h3 : pderiv 3 P + C ρ * pderiv 6 P = 0) (h9 : pderiv 9 P - C ρ * pderiv 6 P = 0) :
    (∃ c : K, P = C c) ∨ ∃ c : K, P = C c * lam1 ρ := by
  have h66 : pderiv 6 (pderiv 6 P) = 0 := pderiv_pderiv_self hMA 6
  have h3' : pderiv 3 P = -(C ρ * pderiv 6 P) := by linear_combination h3
  have h9' : pderiv 9 P = C ρ * pderiv 6 P := by linear_combination h9
  have hg : ∀ j, pderiv j (pderiv 6 P) = 0 := by
    intro j
    rw [MvPolynomial.pderiv_comm j 6]
    fin_cases j
    · show pderiv 6 (pderiv 0 P) = 0
      rw [h0, map_zero]
    · show pderiv 6 (pderiv 1 P) = 0
      rw [h1, map_zero]
    · show pderiv 6 (pderiv 2 P) = 0
      rw [h2, map_zero]
    · show pderiv 6 (pderiv 3 P) = 0
      rw [h3', map_neg, Derivation.leibniz, derivation_C, h66]; simp
    · show pderiv 6 (pderiv 4 P) = 0
      rw [h4, map_zero]
    · show pderiv 6 (pderiv 5 P) = 0
      rw [h5, map_zero]
    · exact h66
    · show pderiv 6 (pderiv 7 P) = 0
      rw [h7, map_zero]
    · show pderiv 6 (pderiv 8 P) = 0
      rw [h8, map_zero]
    · show pderiv 6 (pderiv 9 P) = 0
      rw [h9', Derivation.leibniz, derivation_C, h66]; simp
  have hghom : (pderiv 6 P).IsHomogeneous (n - 1) := hhom.pderiv
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact Or.inl (exists_eq_C_of_isHomogeneous_zero hhom)
    · obtain ⟨c, hc⟩ := exists_eq_C_of_isHomogeneous_zero hghom
      right
      refine ⟨c, ?_⟩
      have hQ : (P - C c * lam1 ρ).IsHomogeneous 1 := by
        refine hhom.sub ?_
        have := (isHomogeneous_C (Fin 10) c).mul (isHomogeneous_lam1 ρ)
        simpa using this
      have hz : P - C c * lam1 ρ = 0 := by
        refine eq_zero_of_pderiv_eq_zero hQ one_ne_zero fun j ↦ ?_
        rw [map_sub, Derivation.leibniz, derivation_C, pderiv_lam1]
        fin_cases j <;> simp [h0, h1, h2, h3', h4, h5, h7, h8, h9', hc] <;> ring
      exact sub_eq_zero.mp hz
  · have hg0 : pderiv 6 P = 0 := eq_zero_of_pderiv_eq_zero hghom (by omega) hg
    left
    refine ⟨0, ?_⟩
    rw [C_0]
    refine eq_zero_of_pderiv_eq_zero hhom (by omega) fun j ↦ ?_
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · show pderiv 3 P = 0
      rw [h3', hg0, mul_zero, neg_zero]
    · exact h4
    · exact h5
    · exact hg0
    · exact h7
    · exact h8
    · show pderiv 9 P = 0
      rw [h9', hg0, mul_zero]

/-! ### Generated certificates -/

/-- Certificate for the seed slot `5`: the nine orbit vectors span `ker λ₁` (generated). -/
theorem kill_core5 {A : Type*} [CommRing A] (r : A)
    (d : Fin 10 → A)
    (e0 : d 5 = 0)
    (e1 : d 2 = 0)
    (e2 : d 0 = 0)
    (e3 : d 3 + r * d 6 = 0)
    (e4 : d 7 = 0)
    (e5 : d 4 + d 8 = 0)
    (e6 : d 1 + d 3 + d 9 = 0)
    (e7 : d 4 + d 5 = 0)
    (e8 : d 1 + d 2 = 0)
    : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 + r * d 6 = 0 ∧ d 4 = 0 ∧ d 5 = 0 ∧ d 7 = 0 ∧ d 8 = 0 ∧ d 9
          - r * d 6 = 0 := by
  have z5 : d 5 = 0 := by linear_combination 1 * e0
  have z2 : d 2 = 0 := by linear_combination 1 * e1
  have z0 : d 0 = 0 := by linear_combination 1 * e2
  have z3 : (d 3 + r * d 6) = 0 := by linear_combination 1 * e3
  have z7 : d 7 = 0 := by linear_combination 1 * e4
  have z4 : d 4 = 0 := by linear_combination 1 * e7 + (-1) * z5
  have z8 : d 8 = 0 := by linear_combination 1 * e5 + (-1) * z4
  have z1 : d 1 = 0 := by linear_combination 1 * e8 + (-1) * z2
  have z9 : (d 9 - r * d 6) = 0 := by linear_combination 1 * e6 + (-1) * z1 + (-1) * z3
  exact ⟨z0, z1, z2, z3, z4, z5, z7, z8, z9⟩

/-- A multiaffine semi-invariant of `M` that does not involve the slot `5` is a constant or a
multiple of `λ₁`, for every `ρ ≠ 0`. -/
theorem semiInv_const_or_lam1_of_pderiv5 [CharZero K] {ρ κ : K} (hρ : ρ ≠ 0)
    {P : MvPolynomial (Fin 10) K} {n : ℕ} (hhom : P.IsHomogeneous n) (hMA : IsMA P)
    (hSI : SemiInv ρ κ P) (h : pderiv 5 P = 0) :
    (∃ c : K, P = C c) ∨ ∃ c : K, P = C c * lam1 ρ := by
  have hF0 : dd ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0] P = 0 := by
    have hv : (![0, 0, 0, 0, 0, 1, 0, 0, 0, 0] : Fin 10 → K) = Pi.single 5 1 := by
      funext i; fin_cases i <;> simp
    rw [hv, dd_single]; exact h
  have hF1 : dd ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF0
  have hF2 : dd ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF1
  have hF3 : dd ![0, 0, 0, 1, 0, 0, ρ, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := -ρ) (neg_ne_zero.2 hρ)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF2
  have hF4 : dd ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0] P = 0 :=
    dd_step hρ hSI (c := ρ) hρ
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF3
  have hF5 : dd ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF4
  have hF6 : dd ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF5
  have hF7 : dd ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := -ρ) (neg_ne_zero.2 hρ)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF6
  have hF8 : dd ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF7
  have e0 : D1 P 5 = 0 := by drow_tac hF0
  have e1 : D1 P 2 = 0 := by drow_tac hF1
  have e2 : D1 P 0 = 0 := by drow_tac hF2
  have e3 : D1 P 3 + C ρ * D1 P 6 = 0 := by drow_tac hF3
  have e4 : D1 P 7 = 0 := by drow_tac hF4
  have e5 : D1 P 4 + D1 P 8 = 0 := by drow_tac hF5
  have e6 : D1 P 1 + D1 P 3 + D1 P 9 = 0 := by drow_tac hF6
  have e7 : D1 P 4 + D1 P 5 = 0 := by drow_tac hF7
  have e8 : D1 P 1 + D1 P 2 = 0 := by drow_tac hF8
  obtain ⟨z0, z1, z2, z3, z4, z5, z7, z8, z9⟩ := kill_core5 (C ρ) (D1 P)
    e0 e1 e2 e3 e4 e5 e6 e7 e8
  exact const_or_lam1_of_kill hhom hMA z0 z1 z2 z4 z5 z7 z8 z3 z9

/-- Certificate for the seed slot `7`: the nine orbit vectors span `ker λ₁` (generated). -/
theorem kill_core7 {A : Type*} [CommRing A] (r : A)
    (d : Fin 10 → A)
    (e0 : d 7 = 0)
    (e1 : d 4 + d 8 = 0)
    (e2 : d 1 + d 3 + d 9 = 0)
    (e3 : d 4 + d 5 = 0)
    (e4 : d 1 + d 2 = 0)
    (e5 : d 0 + (-r) * d 4 = 0)
    (e6 : d 1 + d 3 + r * d 6 = 0)
    (e7 : d 4 + (-1) * d 7 = 0)
    (e8 : d 1 + (-1) * d 4 + (-1) * d 8 = 0)
    : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 + r * d 6 = 0 ∧ d 4 = 0 ∧ d 5 = 0 ∧ d 7 = 0 ∧ d 8 = 0 ∧ d 9
          - r * d 6 = 0 := by
  have z7 : d 7 = 0 := by linear_combination 1 * e0
  have z4 : d 4 = 0 := by linear_combination 1 * e7 + 1 * z7
  have z8 : d 8 = 0 := by linear_combination 1 * e1 + (-1) * z4
  have z5 : d 5 = 0 := by linear_combination 1 * e3 + (-1) * z4
  have z0 : d 0 = 0 := by linear_combination 1 * e5 + r * z4
  have z1 : d 1 = 0 := by linear_combination 1 * e8 + 1 * z4 + 1 * z8
  have z2 : d 2 = 0 := by linear_combination 1 * e4 + (-1) * z1
  have z3 : (d 3 + r * d 6) = 0 := by linear_combination 1 * e6 + (-1) * z1
  have z9 : (d 9 - r * d 6) = 0 := by linear_combination 1 * e2 + (-1) * z1 + (-1) * z3
  exact ⟨z0, z1, z2, z3, z4, z5, z7, z8, z9⟩

/-- A multiaffine semi-invariant of `M` that does not involve the slot `7` is a constant or a
multiple of `λ₁`, for every `ρ ≠ 0`. -/
theorem semiInv_const_or_lam1_of_pderiv7 [CharZero K] {ρ κ : K} (hρ : ρ ≠ 0)
    {P : MvPolynomial (Fin 10) K} {n : ℕ} (hhom : P.IsHomogeneous n) (hMA : IsMA P)
    (hSI : SemiInv ρ κ P) (h : pderiv 7 P = 0) :
    (∃ c : K, P = C c) ∨ ∃ c : K, P = C c * lam1 ρ := by
  have hF0 : dd ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0] P = 0 := by
    have hv : (![0, 0, 0, 0, 0, 0, 0, 1, 0, 0] : Fin 10 → K) = Pi.single 7 1 := by
      funext i; fin_cases i <;> simp
    rw [hv, dd_single]; exact h
  have hF1 : dd ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF0
  have hF2 : dd ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF1
  have hF3 : dd ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := -ρ) (neg_ne_zero.2 hρ)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF2
  have hF4 : dd ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF3
  have hF5 : dd ![1, 0, 0, 0, -ρ, 0, 0, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF4
  have hF6 : dd ![0, 1, 0, 1, 0, 0, ρ, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := -ρ) (neg_ne_zero.2 hρ)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF5
  have hF7 : dd ![0, 0, 0, 0, 1, 0, 0, -1, 0, 0] P = 0 :=
    dd_step hρ hSI (c := -ρ) (neg_ne_zero.2 hρ)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF6
  have hF8 : dd ![0, 1, 0, 0, -1, 0, 0, 0, -1, 0] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF7
  have e0 : D1 P 7 = 0 := by drow_tac hF0
  have e1 : D1 P 4 + D1 P 8 = 0 := by drow_tac hF1
  have e2 : D1 P 1 + D1 P 3 + D1 P 9 = 0 := by drow_tac hF2
  have e3 : D1 P 4 + D1 P 5 = 0 := by drow_tac hF3
  have e4 : D1 P 1 + D1 P 2 = 0 := by drow_tac hF4
  have e5 : D1 P 0 + (-C ρ) * D1 P 4 = 0 := by drow_tac hF5
  have e6 : D1 P 1 + D1 P 3 + C ρ * D1 P 6 = 0 := by drow_tac hF6
  have e7 : D1 P 4 + (-1) * D1 P 7 = 0 := by drow_tac hF7
  have e8 : D1 P 1 + (-1) * D1 P 4 + (-1) * D1 P 8 = 0 := by drow_tac hF8
  obtain ⟨z0, z1, z2, z3, z4, z5, z7, z8, z9⟩ := kill_core7 (C ρ) (D1 P)
    e0 e1 e2 e3 e4 e5 e6 e7 e8
  exact const_or_lam1_of_kill hhom hMA z0 z1 z2 z4 z5 z7 z8 z3 z9

/-- Certificate for the seed slot `8`: the nine orbit vectors span `ker λ₁` (generated). -/
theorem kill_core8 {A : Type*} [CommRing A] (r : A)
    (d : Fin 10 → A)
    (e0 : d 8 = 0)
    (e1 : d 3 + d 9 = 0)
    (e2 : d 5 = 0)
    (e3 : d 2 = 0)
    (e4 : d 0 = 0)
    (e5 : d 3 + r * d 6 = 0)
    (e6 : d 7 = 0)
    (e7 : d 4 + d 8 = 0)
    (e8 : d 1 + d 3 + d 9 = 0)
    : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 + r * d 6 = 0 ∧ d 4 = 0 ∧ d 5 = 0 ∧ d 7 = 0 ∧ d 8 = 0 ∧ d 9
          - r * d 6 = 0 := by
  have z8 : d 8 = 0 := by linear_combination 1 * e0
  have z5 : d 5 = 0 := by linear_combination 1 * e2
  have z2 : d 2 = 0 := by linear_combination 1 * e3
  have z0 : d 0 = 0 := by linear_combination 1 * e4
  have z3 : (d 3 + r * d 6) = 0 := by linear_combination 1 * e5
  have z9 : (d 9 - r * d 6) = 0 := by linear_combination 1 * e1 + (-1) * z3
  have z7 : d 7 = 0 := by linear_combination 1 * e6
  have z4 : d 4 = 0 := by linear_combination 1 * e7 + (-1) * z8
  have z1 : d 1 = 0 := by linear_combination 1 * e8 + (-1) * z3 + (-1) * z9
  exact ⟨z0, z1, z2, z3, z4, z5, z7, z8, z9⟩

/-- A multiaffine semi-invariant of `M` that does not involve the slot `8` is a constant or a
multiple of `λ₁`, for every `ρ ≠ 0`. -/
theorem semiInv_const_or_lam1_of_pderiv8 [CharZero K] {ρ κ : K} (hρ : ρ ≠ 0)
    {P : MvPolynomial (Fin 10) K} {n : ℕ} (hhom : P.IsHomogeneous n) (hMA : IsMA P)
    (hSI : SemiInv ρ κ P) (h : pderiv 8 P = 0) :
    (∃ c : K, P = C c) ∨ ∃ c : K, P = C c * lam1 ρ := by
  have hF0 : dd ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0] P = 0 := by
    have hv : (![0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : Fin 10 → K) = Pi.single 8 1 := by
      funext i; fin_cases i <;> simp
    rw [hv, dd_single]; exact h
  have hF1 : dd ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF0
  have hF2 : dd ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := -ρ) (neg_ne_zero.2 hρ)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF1
  have hF3 : dd ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF2
  have hF4 : dd ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF3
  have hF5 : dd ![0, 0, 0, 1, 0, 0, ρ, 0, 0, 0] P = 0 :=
    dd_step hρ hSI (c := -ρ) (neg_ne_zero.2 hρ)
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF4
  have hF6 : dd ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0] P = 0 :=
    dd_step hρ hSI (c := ρ) hρ
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF5
  have hF7 : dd ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF6
  have hF8 : dd ![0, 1, 0, 1, 0, 0, 0, 0, 0, 1] P = 0 :=
    dd_step hρ hSI (c := 1) one_ne_zero
      (by funext i; fin_cases i <;> (simp [mVec]; try ring)) hF7
  have e0 : D1 P 8 = 0 := by drow_tac hF0
  have e1 : D1 P 3 + D1 P 9 = 0 := by drow_tac hF1
  have e2 : D1 P 5 = 0 := by drow_tac hF2
  have e3 : D1 P 2 = 0 := by drow_tac hF3
  have e4 : D1 P 0 = 0 := by drow_tac hF4
  have e5 : D1 P 3 + C ρ * D1 P 6 = 0 := by drow_tac hF5
  have e6 : D1 P 7 = 0 := by drow_tac hF6
  have e7 : D1 P 4 + D1 P 8 = 0 := by drow_tac hF7
  have e8 : D1 P 1 + D1 P 3 + D1 P 9 = 0 := by drow_tac hF8
  obtain ⟨z0, z1, z2, z3, z4, z5, z7, z8, z9⟩ := kill_core8 (C ρ) (D1 P)
    e0 e1 e2 e3 e4 e5 e6 e7 e8
  exact const_or_lam1_of_kill hhom hMA z0 z1 z2 z4 z5 z7 z8 z3 z9


end IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc
