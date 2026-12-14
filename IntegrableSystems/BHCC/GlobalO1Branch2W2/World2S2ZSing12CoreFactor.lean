/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreMat
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# The multiaffine quotient after the two image hyperplanes

The six nonzero coefficients of `L1` and `L3` force the quotient to use precisely
the remaining nine coordinate slots. This is an algebraic factorization theorem;
the geometric source of the two divisibilities is not assumed proved here.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial
variable {K : Type*} [Field K]

/-- The nine remaining variables, in the order used by the restriction certificates. -/
def remainingSlot : Fin 9 → Fin 15 := ![0,1,2,3,4,7,8,12,13]

theorem remainingSlot_injective : Function.Injective remainingSlot := by decide

theorem L1_ne_zero (rho : K) : L1 rho ≠ 0 := by
  intro hz
  have hh := congrArg (eval (Pi.single 11 1)) hz
  norm_num [L1, Pi.single_apply] at hh

theorem L3_ne_zero (rho : K) : L3 rho ≠ 0 := by
  intro hz
  have hh := congrArg (eval (Pi.single 14 1)) hz
  norm_num [L3, Pi.single_apply] at hh

theorem L1_homogeneous (rho : K) : (L1 rho).IsHomogeneous 1 :=
  ((isHomogeneous_X K 11).sub ((isHomogeneous_X K 9).C_mul rho)).sub
    (isHomogeneous_X K 10)

theorem L3_homogeneous (rho : K) : (L3 rho).IsHomogeneous 1 :=
  ((isHomogeneous_X K 14).sub ((isHomogeneous_X K 5).C_mul rho)).sub
    (isHomogeneous_X K 6)

theorem L3_prime (rho : K) : Prime (L3 rho) := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one ((L3_homogeneous rho).totalDegree (L3_ne_zero rho))
  intro a ha
  have hh := ha (Finsupp.single 14 1)
  have hd : a ∣ (1 : K) := by simpa [L3] using hh
  exact isUnit_of_dvd_one hd

theorem L3_not_dvd_L1 (rho : K) : ¬ L3 rho ∣ L1 rho := by
  rintro ⟨G, hG⟩
  have hh := congrArg (eval (Pi.single 11 1)) hG
  norm_num [L1, L3, Pi.single_apply] at hh

/-- Distinct prime hyperplanes can be divided out simultaneously. -/
theorem product_factor (rho : K) {P : MvPolynomial (Fin 15) K}
    (h1 : L1 rho ∣ P) (h3 : L3 rho ∣ P) :
    ∃ Q, P = (L1 rho * L3 rho) * Q := by
  obtain ⟨G, hG⟩ := h1
  have hG3 : L3 rho ∣ G := ((L3_prime rho).dvd_mul.mp (hG ▸ h3)).resolve_left
    (L3_not_dvd_L1 rho)
  obtain ⟨Q, hQ⟩ := hG3
  exact ⟨Q, by rw [hG, hQ, mul_assoc]⟩

/-- A nonzero coefficient of a variable puts that variable in the variable set. -/
private theorem var_of_coeff {P : MvPolynomial (Fin 15) K} {v : Fin 15}
    (hc : P.coeff (Finsupp.single v 1) ≠ 0) : v ∈ P.vars := by
  apply (mem_vars_iff_mem_support v).mpr
  exact ⟨Finsupp.single v 1, mem_support_iff.mpr hc, by simp⟩

/-- The exact nine-variable multiaffine quotient; no division by `1+rho` occurs. -/
theorem multiaffine_factor {rho : K} (hr : rho ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hP : P ≠ 0)
    (hma : ∀ v, P.degreeOf v ≤ 1) (h1 : L1 rho ∣ P) (h3 : L3 rho ∣ P) :
    ∃ Q : MvPolynomial (Fin 9) K,
      P = L1 rho * L3 rho * rename remainingSlot Q ∧ ∀ v, Q.degreeOf v ≤ 1 := by
  obtain ⟨Q, hQ⟩ := product_factor rho h1 h3
  have hnQ : Q ≠ 0 := fun hz ↦ hP (by rw [hQ, hz, mul_zero])
  have hnL : L1 rho * L3 rho ≠ 0 := mul_ne_zero (L1_ne_zero rho) (L3_ne_zero rho)
  have hmaQ (v : Fin 15) : Q.degreeOf v ≤ 1 := by
    have hh := hma v
    rw [hQ, degreeOf_mul_eq hnL hnQ] at hh
    omega
  have hleft (v : Fin 15) (hv : v ∈ (L1 rho).vars) :
      v ∈ (L1 rho * L3 rho).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
    rw [degreeOf_mul_eq (L1_ne_zero rho) (L3_ne_zero rho)]
    omega
  have hright (v : Fin 15) (hv : v ∈ (L3 rho).vars) :
      v ∈ (L1 rho * L3 rho).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
    rw [degreeOf_mul_eq (L1_ne_zero rho) (L3_ne_zero rho)]
    omega
  have hnot {v : Fin 15} (hv : v ∈ (L1 rho * L3 rho).vars) : v ∉ Q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
    have hh := hma v
    rw [hQ, degreeOf_mul_eq hnL hnQ] at hh
    omega
  have h11 : 11 ∉ Q.vars := hnot
    (hleft 11 (var_of_coeff (by simp [L1])))
  have h9 : 9 ∉ Q.vars := hnot
    (hleft 9 (var_of_coeff (by simpa [L1] using neg_ne_zero.mpr hr)))
  have h10 : 10 ∉ Q.vars := hnot
    (hleft 10 (var_of_coeff (by simp [L1])))
  have h14 : 14 ∉ Q.vars := hnot
    (hright 14 (var_of_coeff (by simp [L3])))
  have h5 : 5 ∉ Q.vars := hnot
    (hright 5 (var_of_coeff (by simpa [L3] using neg_ne_zero.mpr hr)))
  have h6 : 6 ∉ Q.vars := hnot
    (hright 6 (var_of_coeff (by simp [L3])))
  have hs : (↑Q.vars : Set (Fin 15)) ⊆ Set.range remainingSlot := by
    intro v hv
    fin_cases v
    all_goals first
      | exact False.elim (h5 hv)
      | exact False.elim (h6 hv)
      | exact False.elim (h9 hv)
      | exact False.elim (h10 hv)
      | exact False.elim (h11 hv)
      | exact False.elim (h14 hv)
      | exact ⟨0, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩
      | exact ⟨4, rfl⟩
      | exact ⟨5, rfl⟩
      | exact ⟨6, rfl⟩
      | exact ⟨7, rfl⟩
      | exact ⟨8, rfl⟩
  obtain ⟨R, hR⟩ := exists_rename_eq_of_vars_subset_range Q remainingSlot
    remainingSlot_injective hs
  refine ⟨R, by rw [← hR] at hQ; exact hQ, ?_⟩
  intro v
  have hh := hmaQ (remainingSlot v)
  rw [← hR, degreeOf_rename_of_injective remainingSlot_injective v] at hh
  exact hh

#print axioms L3_prime
#print axioms product_factor
#print axioms multiaffine_factor
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
