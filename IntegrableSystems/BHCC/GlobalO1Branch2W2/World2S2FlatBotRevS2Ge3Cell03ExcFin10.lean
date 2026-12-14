/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcFace3

/-!
# The DPV cell `{0,3}`, `a = 0`: the structure statement on the ten slots

`excFin10 : ρ ≠ 0 → ρ ≠ -1 → ExcFin10 ρ` (characteristic zero): two nonzero coprime multiaffine
forms `H`, `L` on the ten slots with `H(M u) L(u) = H(u) L(M u)` and either the same identity for
the middle face `M₃`, or both free of one of the slots `w23`, `l1`, `l2`, are `(c, 1)`,
`(c λ₁, 1)` or `(1, c λ₁)` up to a common scalar. In particular this holds at the nine exceptional
values of `ρ`, where `LO04Fin10 ρ` fails.

Proof. `H` and `L` are semi-invariants of `M` (`Cell03LO04.semiInv_of_dvd`). In the case of the
`M₃` identity, `H` divides `H ∘ M₃`; `H ∘ M₃ ≠ 0` (`eq_zero_of_aeval_m3Sub`), so `H ∘ M₃ = κ₃ H`
with `κ₃ ≠ 0`, and since `M₃` does not involve `l2`, `∂_{l2} H = 0`; the same for `L`. In every case
`H` and `L` are killed by one `∂_j`, `j ∈ {5, 7, 8}`, and `semiInv_const_or_lam1_of_pderiv5/7/8`
shows that each is a constant or a multiple of `λ₁`; they are coprime, so not both are multiples
of `λ₁`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc

open MvPolynomial
open IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04

variable {K : Type*} [Field K]

theorem isHomogeneous_m3Sub (ρ : K) (i : Fin 10) : (m3Sub ρ i).IsHomogeneous 1 := by
  fin_cases i <;> simp only [m3Sub] <;>
    apply_rules [IsHomogeneous.sub, IsHomogeneous.add, isHomogeneous_X, isHomogeneous_C_mul_X]

theorem isHomogeneous_aeval_m3Sub (ρ : K) {P : MvPolynomial (Fin 10) K} {n : ℕ}
    (hP : P.IsHomogeneous n) : (aeval (m3Sub ρ) P).IsHomogeneous n := by
  simpa using hP.aeval (m3Sub ρ) (isHomogeneous_m3Sub ρ)

/-- `M₃` does not involve the slot `l2`. -/
theorem pderiv8_aeval_m3Sub (ρ : K) (P : MvPolynomial (Fin 10) K) :
    pderiv 8 (aeval (m3Sub ρ) P) = 0 := by
  have h0 : m3Vec ρ (Pi.single 8 1) = 0 := by
    funext i; fin_cases i <;> simp [m3Vec]
  rw [← dd_single, dd_aeval_m3Sub, h0]
  simp [dd_apply]

/-- A nonzero multiaffine semi-invariant `H` of `M` that divides `H ∘ M₃` is free of `l2`. -/
theorem pderiv8_eq_zero_of_m3 [CharZero K] {ρ κ : K} (hρ0 : ρ ≠ 0) (hρm1 : ρ ≠ -1)
    {H : MvPolynomial (Fin 10) K} {k : ℕ} (hH : H.IsHomogeneous k) (hH0 : H ≠ 0) (hMA : IsMA H)
    (hSI : SemiInv ρ κ H) (hd : H ∣ aeval (m3Sub ρ) H) : pderiv 8 H = 0 := by
  obtain ⟨q, hq⟩ := hd
  have hA : aeval (m3Sub ρ) H ≠ 0 := fun h0 ↦
    hH0 (eq_zero_of_aeval_m3Sub hρ0 hρm1 hH hMA hSI h0)
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hA hq
  have hdeg := congrArg totalDegree hq
  rw [(isHomogeneous_aeval_m3Sub ρ hH).totalDegree hA, totalDegree_mul_of_isDomain hH0 hq0,
    hH.totalDegree hH0] at hdeg
  obtain ⟨c, rfl⟩ : ∃ c, q = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  have hc : c ≠ 0 := fun h0 ↦ hq0 (by rw [h0, C_0])
  have h8 := pderiv8_aeval_m3Sub ρ H
  rw [hq, Derivation.leibniz, derivation_C, smul_zero, zero_add, smul_eq_mul] at h8
  exact (mul_eq_zero.mp h8).resolve_left (C_ne_zero.2 hc)

theorem pderiv_eq_zero_of_degreeOf_eq_zero {P : MvPolynomial (Fin 10) K} {j : Fin 10}
    (h : P.degreeOf j = 0) : pderiv j P = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) h

theorem not_isUnit_lam1 (ρ : K) : ¬ IsUnit (lam1 ρ) := by
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h := congrArg (eval (0 : Fin 10 → K)) hv
  simp [lam1] at h

/-- **The structure statement on the ten slots**, for every `ρ ∉ {0, -1}` in characteristic
zero. -/
theorem excFin10 [CharZero K] {ρ : K} (hρ0 : ρ ≠ 0) (hρm1 : ρ ≠ -1) : ExcFin10 ρ := by
  intro H L k a hH hL hH0 hL0 hmaH hmaL hcop heq hx
  have dH : H ∣ aeval (mSub ρ) H := hcop.dvd_of_dvd_mul_right ⟨aeval (mSub ρ) L, heq⟩
  have dL : L ∣ aeval (mSub ρ) L :=
    hcop.symm.dvd_of_dvd_mul_right
      ⟨aeval (mSub ρ) H, by rw [mul_comm (aeval (mSub ρ) L) H, ← heq, mul_comm]⟩
  obtain ⟨κ, hsH⟩ := semiInv_of_dvd hρ0 hH hH0 dH
  obtain ⟨κ', hsL⟩ := semiInv_of_dvd hρ0 hL hL0 dL
  have key : ((∃ c : K, H = C c) ∨ ∃ c : K, H = C c * lam1 ρ) ∧
      ((∃ c : K, L = C c) ∨ ∃ c : K, L = C c * lam1 ρ) := by
    rcases hx with h3 | ⟨h5H, h5L⟩ | ⟨h7H, h7L⟩ | ⟨h8H, h8L⟩
    · have d3H : H ∣ aeval (m3Sub ρ) H :=
        hcop.dvd_of_dvd_mul_right ⟨aeval (m3Sub ρ) L, h3⟩
      have d3L : L ∣ aeval (m3Sub ρ) L :=
        hcop.symm.dvd_of_dvd_mul_right
          ⟨aeval (m3Sub ρ) H, by rw [mul_comm (aeval (m3Sub ρ) L) H, ← h3, mul_comm]⟩
      exact ⟨semiInv_const_or_lam1_of_pderiv8 hρ0 hH hmaH hsH
          (pderiv8_eq_zero_of_m3 hρ0 hρm1 hH hH0 hmaH hsH d3H),
        semiInv_const_or_lam1_of_pderiv8 hρ0 hL hmaL hsL
          (pderiv8_eq_zero_of_m3 hρ0 hρm1 hL hL0 hmaL hsL d3L)⟩
    · exact ⟨semiInv_const_or_lam1_of_pderiv5 hρ0 hH hmaH hsH
          (pderiv_eq_zero_of_degreeOf_eq_zero h5H),
        semiInv_const_or_lam1_of_pderiv5 hρ0 hL hmaL hsL
          (pderiv_eq_zero_of_degreeOf_eq_zero h5L)⟩
    · exact ⟨semiInv_const_or_lam1_of_pderiv7 hρ0 hH hmaH hsH
          (pderiv_eq_zero_of_degreeOf_eq_zero h7H),
        semiInv_const_or_lam1_of_pderiv7 hρ0 hL hmaL hsL
          (pderiv_eq_zero_of_degreeOf_eq_zero h7L)⟩
    · exact ⟨semiInv_const_or_lam1_of_pderiv8 hρ0 hH hmaH hsH
          (pderiv_eq_zero_of_degreeOf_eq_zero h8H),
        semiInv_const_or_lam1_of_pderiv8 hρ0 hL hmaL hsL
          (pderiv_eq_zero_of_degreeOf_eq_zero h8L)⟩
  obtain ⟨hHc, hLc⟩ := key
  rcases hHc with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases hLc with ⟨c', rfl⟩ | ⟨c', rfl⟩
  · have hc' : c' ≠ 0 := fun h0 ↦ hL0 (by rw [h0, C_0])
    exact Or.inl ⟨c / c', by rw [← C_mul, div_mul_cancel₀ _ hc']⟩
  · have hc' : c' ≠ 0 := fun h0 ↦ hL0 (by rw [h0, C_0, zero_mul])
    refine Or.inr (Or.inr ⟨c / c', ?_⟩)
    rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ hc']
    ring
  · have hc' : c' ≠ 0 := fun h0 ↦ hL0 (by rw [h0, C_0])
    refine Or.inr (Or.inl ⟨c / c', ?_⟩)
    rw [show C (c / c') * lam1 ρ * C c' = C (c / c' * c') * lam1 ρ by rw [C_mul]; ring,
      div_mul_cancel₀ _ hc']
  · exact absurd (hcop (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl)) (not_isUnit_lam1 ρ)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc
