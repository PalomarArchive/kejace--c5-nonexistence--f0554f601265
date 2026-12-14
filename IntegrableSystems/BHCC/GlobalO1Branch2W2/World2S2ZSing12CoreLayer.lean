/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreMat
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Normal jets and exhaustion of the fourth power

Here the layer polynomial is regarded as a polynomial in `u3` over its coefficient
ring. The normal-jet hypothesis is explicit. Translating ambient order on a dense
subset of the graph into this hypothesis is a separate geometric obligation.
The degree arguments allow a zero restriction; no cancellation of it is used.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core

section Degree
variable {R : Type*} [CommRing R] [IsDomain R]
open Polynomial

/-- A fourth-power divisor exhausts a polynomial of degree at most four. -/
theorem fourth_power_exhaustion {E F : R[X]} (hE : E.natDegree = 1)
    (hF : F.natDegree ≤ 4) (hdiv : E^4 ∣ F) :
    ∃ a : R, F = C a * E^4 := by
  by_cases hz : F = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨G, hG⟩ := hdiv
  have hEn : E^4 ≠ 0 := fun he ↦ hz (by rw [hG, he, zero_mul])
  have hGn : G ≠ 0 := fun he ↦ hz (by rw [hG, he, mul_zero])
  have hd := natDegree_mul hEn hGn
  rw [← hG, natDegree_pow, hE] at hd
  have hdeg : G.natDegree = 0 := by omega
  refine ⟨G.coeff 0, ?_⟩
  exact hG.trans ((congrArg (fun H : R[X] ↦ E^4 * H)
    (eq_C_of_natDegree_eq_zero hdeg)).trans (mul_comm _ _))

/-- The derivative's degree-three bound is incompatible with a fourth-power divisor. -/
theorem fourth_power_degree_three {E H : R[X]} (hE : E.natDegree = 1)
    (hH : H.natDegree ≤ 3) (hdiv : E^4 ∣ H) : H = 0 := by
  by_contra hn
  have hd := natDegree_le_of_dvd hdiv hn
  rw [natDegree_pow, hE] at hd
  omega

/-- The constant-phi normal derivative kill, with no characteristic restriction. -/
theorem constant_phi_derivative_kill (c : R) {H : R[X]}
    (hH : H.natDegree ≤ 3) (hdiv : (X - C c)^4 ∣ H) : H = 0 :=
  fourth_power_degree_three (natDegree_X_sub_C c) hH hdiv

end Degree

section NormalJets
variable {F : Type*} [Field F] [CharZero F]
open Polynomial

/-- Four vanishing normal jets give multiplicity at least four at the generic root. -/
theorem fourth_power_of_normal_jets (f : F[X]) (a : F)
    (hjets : ∀ j : ℕ, j < 4 → (Polynomial.derivative^[j] f).eval a = 0) :
    (X - C a)^4 ∣ f := by
  by_cases hz : f = 0
  · simp [hz]
  have hm : 3 < f.rootMultiplicity a :=
    lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hz
      (fun j hj ↦ hjets j (by omega)) (by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        norm_num)
  exact (le_rootMultiplicity_iff hz).mp (by omega)

/-- Once both bottom coefficients exhaust the same fourth power, their ratio is constant. -/
theorem no_nonconstant_ratio_of_exhaustion (E alpha beta p q : F[X])
    (hE : E.natDegree = 1) (ha : alpha ≠ 0)
    (hadeg : alpha.natDegree ≤ 4) (hbdeg : beta.natDegree ≤ 4)
    (hadiv : E^4 ∣ alpha) (hbdiv : E^4 ∣ beta)
    (hratio : p * alpha + q * beta = 0)
    (hnonconstant : ∀ c : F, p ≠ C c * q) : False := by
  obtain ⟨a, hAlpha⟩ := fourth_power_exhaustion hE hadeg hadiv
  obtain ⟨b, hBeta⟩ := fourth_power_exhaustion hE hbdeg hbdiv
  have han : a ≠ 0 := fun hz ↦ ha (by simp [hAlpha, hz])
  have hEn : E^4 ≠ 0 := fun hz ↦ ha (by rw [hAlpha, hz, mul_zero])
  have hcancel : p * C a + q * C b = 0 := by
    apply (mul_eq_zero.mp (show (p * C a + q * C b) * E^4 = 0 by
      rw [hAlpha, hBeta] at hratio
      linear_combination hratio)).resolve_right hEn
  apply hnonconstant (-b / a)
  apply mul_right_cancel₀ (show (C a : F[X]) ≠ 0 from C_ne_zero.mpr han)
  have hinv : (C (-b / a) : F[X]) * C a = -C b := by
    rw [← Polynomial.C_mul, div_mul_cancel₀ _ han, Polynomial.C_neg]
  calc
    p * C a = -(q * C b) := by linear_combination hcancel
    _ = (C (-b / a) * q) * C a := by rw [mul_right_comm, hinv]; ring

end NormalJets

section Gauss
variable {R F : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
  [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
open Polynomial

/-- A reduced graph equation is primitive, including the constant graph case. -/
theorem graph_primitive (p q : R) (hcop : IsRelPrime p q) :
    (C q * X - C p : R[X]).IsPrimitive := by
  intro a ha
  have hd := (C_dvd_iff_dvd_coeff a (C q * X - C p)).mp ha
  apply hcop
  · have hh := hd 0
    simpa using hh
  · have hh := hd 1
    simpa using hh

/-- Gauss descent of fourth-order normal vanishing for a reduced rational graph. -/
theorem graph_fourth_power_of_normal_jets (p q : R) (hq : q ≠ 0)
    (hcop : IsRelPrime p q) (f : R[X])
    (hjets : ∀ j : ℕ, j < 4 →
      (Polynomial.derivative^[j] (f.map (algebraMap R F))).eval
        (algebraMap R F p / algebraMap R F q) = 0) :
    (C q * X - C p)^4 ∣ f := by
  letI : NormalizedGCDMonoid R := Nonempty.some inferInstance
  have hqF : algebraMap R F q ≠ 0 :=
    fun hz ↦ hq ((IsFractionRing.injective R F) (hz.trans (map_zero _).symm))
  have hprim := graph_primitive p q hcop
  have hprim4 : ((C q * X - C p)^4 : R[X]).IsPrimitive := by
    have hpow : ((C q * X - C p)^4 : R[X]) =
        ((C q * X - C p) * (C q * X - C p)) *
          ((C q * X - C p) * (C q * X - C p)) := by ring
    rw [hpow]
    exact (hprim.mul hprim).mul (hprim.mul hprim)
  apply hprim4.dvd_of_fraction_map_dvd_fraction_map (K := F)
  have hroot := fourth_power_of_normal_jets (f.map (algebraMap R F))
    (algebraMap R F p / algebraMap R F q) hjets
  obtain ⟨G, hG⟩ := hroot
  have hfactor : (C q * X - C p : R[X]).map (algebraMap R F) =
      C (algebraMap R F q) * (X - C (algebraMap R F p / algebraMap R F q)) := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    rw [mul_sub, ← Polynomial.C_mul]
    congr 1
    congr 1
    field_simp [hqF]
  rw [Polynomial.map_pow, hfactor]
  refine ⟨C ((algebraMap R F q)⁻¹)^4 * G, ?_⟩
  rw [hG]
  symm
  have hinv : (C (algebraMap R F q) : F[X]) * C (algebraMap R F q)⁻¹ = 1 := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ hqF, Polynomial.C_1]
  calc
    _ = ((C (algebraMap R F q) * C (algebraMap R F q)⁻¹)^4) *
        ((X - C (algebraMap R F p / algebraMap R F q))^4 * G) := by ring
    _ = _ := by rw [hinv]; simp

end Gauss

#print axioms fourth_power_exhaustion
#print axioms fourth_power_degree_three
#print axioms constant_phi_derivative_kill
#print axioms no_nonconstant_ratio_of_exhaustion
#print axioms fourth_power_of_normal_jets
#print axioms graph_primitive
#print axioms graph_fourth_power_of_normal_jets
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
