/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03LO04Low

/-!
# Theorem LO-04 for the DPV cell `{0,3}`, `a = 0`, on the ten slots, from `NoHighSemiInv`

`lo04Fin10_of_noHigh`: if `ρ ≠ 0`, `ρ⁶ ≠ 1`, `ρ⁵ ≠ -1` and there is no nonzero multiaffine
semi-invariant of degree `≥ 3` (`NoHighSemiInv ρ`, proved in `…Cell03LO04Cubic`), then `LO04Fin10 ρ`
holds (`docs/conjectures/o1-dpv-cell03-inf04.md`, section 3).

Proof. For a coprime pair `H`, `L` with `H(M u) L(u) = H(u) L(M u)`, `H` divides `H(M u)` and `L`
divides `L(M u)`; both quotients are constants since `M` is invertible and preserves degrees, so
`H` and `L` are semi-invariants with one character `κ`. By `NoHighSemiInv` both have degree at most
two, and the classification of the semi-invariants of degree one and two (`…Cell03LO04Low`) settles
the nine pairs of degrees.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04

open MvPolynomial

variable {K : Type*} [Field K]

/-! ## Semi-invariants of degree one and two -/

section Degrees

variable {ρ κ : K}

/-- The character of a nonzero semi-invariant of degree one. -/
theorem semiInv_deg1_char (hρ : ρ ≠ 0) (h6 : ρ ^ 6 ≠ 1) {P : MvPolynomial (Fin 10) K}
    (hP1 : P.IsHomogeneous 1) (hP : P ≠ 0) (hs : SemiInv ρ κ P) :
    κ = 1 ∨ κ ^ 2 = -ρ ∨ κ ^ 7 = ρ ^ 3 := by
  have hκ := semiInv_char_ne_zero hρ hP hs
  obtain ⟨a, rfl⟩ : ∃ a, P = lin a := ⟨_, eq_lin_of_isHomogeneous hP1⟩
  exact lin_char hκ h6 (lin_scalar hs) hP

/-- A semi-invariant of degree one with character `1` is a multiple of `lam1 ρ`. -/
theorem semiInv_deg1_one (h6 : ρ ^ 6 ≠ 1) {P : MvPolynomial (Fin 10) K}
    (hP1 : P.IsHomogeneous 1) (hs : SemiInv ρ 1 P) : ∃ c, P = C c * lam1 ρ := by
  obtain ⟨a, rfl⟩ : ∃ a, P = lin a := ⟨_, eq_lin_of_isHomogeneous hP1⟩
  exact ⟨_, lin_one h6 (lin_scalar hs) rfl⟩

/-- Two semi-invariants of degree one with the same character are proportional. -/
theorem semiInv_deg1_unique (hρ : ρ ≠ 0) (h6 : ρ ^ 6 ≠ 1) {P Q : MvPolynomial (Fin 10) K}
    (hP1 : P.IsHomogeneous 1) (hQ1 : Q.IsHomogeneous 1) (hP : P ≠ 0) (hsP : SemiInv ρ κ P)
    (hsQ : SemiInv ρ κ Q) : ∃ t, Q = C t * P := by
  have hκ := semiInv_char_ne_zero hρ hP hsP
  obtain ⟨a, rfl⟩ : ∃ a, P = lin a := ⟨_, eq_lin_of_isHomogeneous hP1⟩
  obtain ⟨b, rfl⟩ : ∃ b, Q = lin b := ⟨_, eq_lin_of_isHomogeneous hQ1⟩
  have hxa := lin_scalar hsP
  have key : ∀ i, a i ≠ 0 → (∀ w, LinHx ρ κ w → w i = 0 → lin w = 0) →
      ∃ t, lin b = C t * lin a := by
    intro i hai hz
    refine ⟨b i / a i, ?_⟩
    have hw := hz (fun j ↦ b j - b i / a i * a j)
      (lin_scalar (by rw [lin_sub_smul]; exact semiInv_sub_smul hsP hsQ _))
      (by show b i - b i / a i * a i = 0; rw [div_mul_cancel₀ _ hai, sub_self])
    rw [lin_sub_smul] at hw
    exact sub_eq_zero.mp hw
  by_cases hkr : κ ^ 2 + ρ = 0
  · have ha4 : a 4 ≠ 0 := fun h0 ↦ hP (lin_zero hκ h6 hxa h0 (lin_d hρ h6 hxa hkr))
    exact key 4 ha4 (fun w hw hw4 ↦ lin_zero hκ h6 hw hw4 (lin_d hρ h6 hw hkr))
  · have z4 : ∀ w, LinHx ρ κ w → w 4 = 0 := fun w hw ↦
      (mul_eq_zero.mp (lin_a hw)).resolve_left hkr
    have ha6 : a 6 ≠ 0 := fun h0 ↦ hP (lin_zero hκ h6 hxa (z4 a hxa) h0)
    exact key 6 ha6 (fun w hw hw6 ↦ lin_zero hκ h6 hw (z4 w hw) hw6)

/-- The character of a nonzero multiaffine semi-invariant of degree two satisfies `κ⁷ = ρ⁶`. -/
theorem semiInv_deg2_char [CharZero K] (hρ : ρ ≠ 0) (h6 : ρ ^ 6 ≠ 1) (h5 : ρ ^ 5 ≠ -1)
    {P : MvPolynomial (Fin 10) K} (hP2 : P.IsHomogeneous 2) (hMA : IsMA P) (hP : P ≠ 0)
    (hs : SemiInv ρ κ P) : κ ^ 7 = ρ ^ 6 := by
  have hκ := semiInv_char_ne_zero hρ hP hs
  obtain ⟨c, rfl⟩ := eq_quad_of_isHomogeneous hP2 hMA
  obtain ⟨h1, h2⟩ := quad_core hρ hκ h6 h5 (quad_scalar hs)
  rcases mul_eq_zero.mp h1 with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd (h2 h0) hP

/-- Two multiaffine semi-invariants of degree two with the same character are proportional. -/
theorem semiInv_deg2_unique [CharZero K] (hρ : ρ ≠ 0) (h6 : ρ ^ 6 ≠ 1) (h5 : ρ ^ 5 ≠ -1)
    {P Q : MvPolynomial (Fin 10) K} (hP2 : P.IsHomogeneous 2) (hQ2 : Q.IsHomogeneous 2)
    (hPMA : IsMA P) (hQMA : IsMA Q) (hP : P ≠ 0) (hsP : SemiInv ρ κ P) (hsQ : SemiInv ρ κ Q) :
    ∃ t, Q = C t * P := by
  have hκ := semiInv_char_ne_zero hρ hP hsP
  obtain ⟨a, rfl⟩ := eq_quad_of_isHomogeneous hP2 hPMA
  obtain ⟨b, rfl⟩ := eq_quad_of_isHomogeneous hQ2 hQMA
  have ha : a 6 7 ≠ 0 := fun h0 ↦ hP ((quad_core hρ hκ h6 h5 (quad_scalar hsP)).2 h0)
  refine ⟨b 6 7 / a 6 7, ?_⟩
  have hw := (quad_core hρ hκ h6 h5 (c := fun i j ↦ b i j - b 6 7 / a 6 7 * a i j)
    (quad_scalar (by rw [quad_sub_smul]; exact semiInv_sub_smul hsP hsQ _))).2
    (by show b 6 7 - b 6 7 / a 6 7 * a 6 7 = 0; rw [div_mul_cancel₀ _ ha, sub_self])
  rw [quad_sub_smul] at hw
  exact sub_eq_zero.mp hw

/-- A degree-two character `κ⁷ = ρ⁶` is never a degree-one character. -/
theorem char_deg2_deg1_false (hρ : ρ ≠ 0) (h6 : ρ ^ 6 ≠ 1) (h5 : ρ ^ 5 ≠ -1)
    (h2 : κ ^ 7 = ρ ^ 6) (h1 : κ = 1 ∨ κ ^ 2 = -ρ ∨ κ ^ 7 = ρ ^ 3) : False := by
  rcases h1 with h1 | h1 | h1
  · subst h1; exact h6 (by rw [← h2]; norm_num)
  · have e1 : κ ^ 14 = -ρ ^ 7 := by rw [show κ ^ 14 = (κ ^ 2) ^ 7 by ring, h1]; ring
    have e2 : κ ^ 14 = ρ ^ 12 := by rw [show κ ^ 14 = (κ ^ 7) ^ 2 by ring, h2]; ring
    have : ρ ^ 7 * (ρ ^ 5 + 1) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.mp this with h0 | h0
    · exact hρ (pow_eq_zero_iff (by norm_num) |>.mp h0)
    · exact h5 (by linear_combination h0)
  · have : ρ ^ 3 * (ρ ^ 3 - 1) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h0 | h0
    · exact hρ (pow_eq_zero_iff (by norm_num) |>.mp h0)
    · exact h6 (by linear_combination (ρ ^ 3 + 1) * h0)

end Degrees

/-! ## Coprime pairs -/

/-- A nonzero homogeneous `H` dividing `H(M u)` is a semi-invariant. -/
theorem semiInv_of_dvd {ρ : K} (hρ : ρ ≠ 0) {H : MvPolynomial (Fin 10) K} {k : ℕ}
    (hH : H.IsHomogeneous k) (hH0 : H ≠ 0) (hd : H ∣ aeval (mSub ρ) H) :
    ∃ κ, SemiInv ρ κ H := by
  obtain ⟨q, hq⟩ := hd
  have hA : aeval (mSub ρ) H ≠ 0 := fun h0 ↦
    hH0 (aeval_mSub_injective hρ (by rw [h0, map_zero]))
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hA hq
  have hdeg := congrArg totalDegree hq
  rw [(isHomogeneous_aeval_mSub ρ hH).totalDegree hA, totalDegree_mul_of_isDomain hH0 hq0,
    hH.totalDegree hH0] at hdeg
  have hq' : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  refine ⟨q.coeff 0, ?_⟩
  unfold SemiInv
  rw [hq]
  conv_lhs => rw [hq']
  ring

/-- A homogeneous polynomial of degree zero is a constant. -/
theorem exists_eq_C_of_isHomogeneous_zero {P : MvPolynomial (Fin 10) K}
    (hP : P.IsHomogeneous 0) : ∃ c, P = C c :=
  ⟨_, eq_C_of_isHomogeneous_zero hP⟩

/-- **Theorem LO-04 on the ten slots** for the DPV cell `{0,3}`, `a = 0`, assuming that there is
no multiaffine semi-invariant of degree `≥ 3`. -/
theorem lo04Fin10_of_noHigh [CharZero K] {ρ : K} (hρ0 : ρ ≠ 0) (h6 : ρ ^ 6 ≠ 1)
    (h5 : ρ ^ 5 ≠ -1) (hhigh : NoHighSemiInv ρ) : LO04Fin10 ρ := by
  intro H L k a hH hL hH0 hL0 hmaH hmaL hcop heq
  -- Step (a): `H` and `L` are semi-invariants with a common character.
  have dH : H ∣ aeval (mSub ρ) H :=
    hcop.dvd_of_dvd_mul_right ⟨aeval (mSub ρ) L, heq⟩
  have dL : L ∣ aeval (mSub ρ) L :=
    hcop.symm.dvd_of_dvd_mul_right
      ⟨aeval (mSub ρ) H, by rw [mul_comm (aeval (mSub ρ) L) H, ← heq, mul_comm]⟩
  obtain ⟨κ, hsH⟩ := semiInv_of_dvd hρ0 hH hH0 dH
  obtain ⟨κ', hsL⟩ := semiInv_of_dvd hρ0 hL hL0 dL
  have hκκ : κ' = κ := by
    have hHL : H * L ≠ 0 := mul_ne_zero hH0 hL0
    have e : C κ' * (H * L) = C κ * (H * L) := by
      unfold SemiInv at hsH hsL
      rw [hsH, hsL] at heq
      linear_combination -heq
    exact C_injective _ _ (mul_right_cancel₀ hHL e)
  subst hκκ
  -- Degrees at most two.
  have hk : k ≤ 2 := by
    by_contra hk
    exact hH0 (hhigh κ' H k (by omega) hH hmaH hsH)
  have ha : a ≤ 2 := by
    by_contra ha
    exact hL0 (hhigh κ' L a (by omega) hL hmaL hsL)
  interval_cases k <;> interval_cases a
  · -- (0, 0)
    obtain ⟨h, rfl⟩ := exists_eq_C_of_isHomogeneous_zero hH
    obtain ⟨l, rfl⟩ := exists_eq_C_of_isHomogeneous_zero hL
    have hl : l ≠ 0 := fun h0 ↦ hL0 (by rw [h0, C_0])
    exact Or.inl ⟨h / l, by rw [← C_mul, div_mul_cancel₀ _ hl]⟩
  · -- (0, 1)
    have h1 := semiInv_deg0 hH hH0 hsH
    subst h1
    obtain ⟨h, rfl⟩ := exists_eq_C_of_isHomogeneous_zero hH
    obtain ⟨l, rfl⟩ := semiInv_deg1_one h6 hL hsL
    have hl : l ≠ 0 := fun h0 ↦ hL0 (by rw [h0, C_0, zero_mul])
    refine Or.inr (Or.inr ⟨h / l, ?_⟩)
    rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ hl]
    ring
  · -- (0, 2)
    have h1 := semiInv_deg0 hH hH0 hsH
    subst h1
    exact absurd (by rw [← semiInv_deg2_char hρ0 h6 h5 hL hmaL hL0 hsL]; norm_num) h6
  · -- (1, 0)
    have h1 := semiInv_deg0 hL hL0 hsL
    subst h1
    obtain ⟨l, rfl⟩ := exists_eq_C_of_isHomogeneous_zero hL
    obtain ⟨h, rfl⟩ := semiInv_deg1_one h6 hH hsH
    have hl : l ≠ 0 := fun h0 ↦ hL0 (by rw [h0, C_0])
    refine Or.inr (Or.inl ⟨h / l, ?_⟩)
    rw [show C (h / l) * lam1 ρ * C l = C (h / l * l) * lam1 ρ by rw [C_mul]; ring,
      div_mul_cancel₀ _ hl]
  · -- (1, 1)
    exact Or.inl (semiInv_deg1_unique hρ0 h6 hL hH hL0 hsL hsH)
  · -- (1, 2)
    exact (char_deg2_deg1_false hρ0 h6 h5 (semiInv_deg2_char hρ0 h6 h5 hL hmaL hL0 hsL)
      (semiInv_deg1_char hρ0 h6 hH hH0 hsH)).elim
  · -- (2, 0)
    have h1 := semiInv_deg0 hL hL0 hsL
    subst h1
    exact absurd (by rw [← semiInv_deg2_char hρ0 h6 h5 hH hmaH hH0 hsH]; norm_num) h6
  · -- (2, 1)
    exact (char_deg2_deg1_false hρ0 h6 h5 (semiInv_deg2_char hρ0 h6 h5 hH hmaH hH0 hsH)
      (semiInv_deg1_char hρ0 h6 hL hL0 hsL)).elim
  · -- (2, 2)
    exact Or.inl (semiInv_deg2_unique hρ0 h6 h5 hL hH hmaL hmaH hL0 hsL hsH)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04
