/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic

/-!
# Algebraic components of the R1 endpoint

The three-dimensional slice normal form uses no division by Z. Triple multiplicity then
kills nu, and a nonconstant third solve kills the final two coefficients.
These lemmas do not assert that the required slice and Taylor inputs follow from SingData.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

variable {K : Type*} [Field K]

/-- A general multiaffine form in the three remaining lag coordinates. -/
def lagForm (h : Fin 8 → K) (x y z : K) : K :=
  h 0 + h 1 * x + h 2 * y + h 3 * x * y + h 4 * z + h 5 * x * z +
    h 6 * y * z + h 7 * x * y * z

/-- Exact rank-five normal-form reduction, valid also at Z = 0. -/
theorem lagForm_normal_form [CharZero K] (h : Fin 8 → K) (Z : K)
    (h23 : ∀ t : K, lagForm h Z t t = 0)
    (h12 : ∀ t : K, lagForm h t t Z = 0) (x y z : K) :
    lagForm h x y z =
      (x - Z) * (z - Z) * (h 5 + h 7 * y) +
        (h 1 + Z * h 5) * (x - y + z - Z) := by
  have hx0 := h23 0
  have hx1 := h23 1
  have hxn := h23 (-1)
  have hy0 := h12 0
  have hy1 := h12 1
  have hyn := h12 (-1)
  simp [lagForm] at hx0 hx1 hxn hy0 hy1 hyn
  have h0 : h 0 = -Z * h 1 := by linear_combination hx0
  have h3 : h 3 = -Z * h 7 := by
    linear_combination (1 / 2 : K) * hy1 + (1 / 2 : K) * hyn - hy0
  have h6 : h 6 = -Z * h 7 := by
    linear_combination (1 / 2 : K) * hx1 + (1 / 2 : K) * hxn - hx0
  have hxl : h 2 + Z * h 3 + h 4 + Z * h 5 = 0 := by
    linear_combination (1 / 2 : K) * hx1 - (1 / 2 : K) * hxn
  have hyl : h 1 + h 2 + Z * h 5 + Z * h 6 = 0 := by
    linear_combination (1 / 2 : K) * hy1 - (1 / 2 : K) * hyn
  have h4 : h 4 = h 1 := by linear_combination hxl - hyl - Z * h3 + Z * h6
  have h2 : h 2 = Z ^ 2 * h 7 - h 1 - Z * h 5 := by linear_combination hyl - Z * h6
  unfold lagForm
  rw [h0, h2, h3, h4, h6]
  ring

/-- The first two nontrivial coefficients of the layered product force nu to vanish. -/
theorem nu_zero_of_layer_coefficients {nu k a0 a1 : K}
    (ha : a0 ≠ 0 ∨ a1 ≠ 0) (h1 : nu * a0 = 0)
    (h2 : nu * a1 + k * a0 = 0) : nu = 0 := by
  by_contra hn
  have ha0 : a0 = 0 := (mul_eq_zero.mp h1).resolve_left hn
  have ha1 : a1 = 0 := by
    rw [ha0, mul_zero, add_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hn
  exact ha.elim (fun h ↦ h ha0) (fun h ↦ h ha1)

/-- Triple divisibility in the translated lag variable kills nu in the slice normal form. -/
theorem nu_zero_of_triple_root {nu k mu a0 a1 : K}
    (ha : a0 ≠ 0 ∨ a1 ≠ 0)
    (hdiv : (Polynomial.X : Polynomial K) ^ 3 ∣
      (Polynomial.C nu * Polynomial.X + Polynomial.C k * Polynomial.X ^ 2 +
          Polynomial.C mu * Polynomial.X ^ 3) *
        (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X)) : nu = 0 := by
  have h1 := Polynomial.X_pow_dvd_iff.mp hdiv 1 (by decide)
  have h2 := Polynomial.X_pow_dvd_iff.mp hdiv 2 (by decide)
  have he : (Polynomial.C nu * Polynomial.X + Polynomial.C k * Polynomial.X ^ 2 +
          Polynomial.C mu * Polynomial.X ^ 3) *
        (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X) =
      Polynomial.C (nu * a0) * Polynomial.X +
        Polynomial.C (nu * a1 + k * a0) * Polynomial.X ^ 2 +
        Polynomial.C (k * a1 + mu * a0) * Polynomial.X ^ 3 +
        Polynomial.C (mu * a1) * Polynomial.X ^ 4 := by
    simp only [map_add, map_mul]
    ring
  rw [he] at h1 h2
  norm_num [Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X_pow'] at h1 h2
  exact nu_zero_of_layer_coefficients ha (mul_eq_zero.mpr h1) h2

/-- A nonconstant solve cannot be a root of a nonzero affine form with constant coefficients. -/
theorem affine_coefficients_zero_of_derivation {R : Type*} [CommRing R] [Algebra R K]
    (D : Derivation R K K) {lam mu z : K} (hlam : D lam = 0) (hmu : D mu = 0)
    (hz : D z ≠ 0) (hroot : lam + mu * z = 0) : lam = 0 ∧ mu = 0 := by
  have hd := congrArg D hroot
  simp only [map_add, Derivation.leibniz, hlam, hmu, smul_eq_mul, mul_zero,
    add_zero, zero_add, map_zero] at hd
  have hm : mu = 0 := (mul_eq_zero.mp hd).resolve_right hz
  exact ⟨by simpa [hm] using hroot, hm⟩

/-- The final three-factor collapse reduces to the nonconstant middle solve. -/
theorem coefficients_zero_of_collapse {R : Type*} [CommRing R] [Algebra R K]
    (D : Derivation R K K) {lam mu z2 z3 z4 phi : K}
    (hlam : D lam = 0) (hmu : D mu = 0) (hz3 : D z3 ≠ 0)
    (hz2 : z2 - phi ≠ 0) (hz4 : z4 - phi ≠ 0)
    (hcollapse : (z2 - phi) * (z4 - phi) * (lam + mu * z3) = 0) :
    lam = 0 ∧ mu = 0 := by
  have hroot := (mul_eq_zero.mp hcollapse).resolve_left (mul_ne_zero hz2 hz4)
  exact affine_coefficients_zero_of_derivation D hlam hmu hz3 hroot

#print axioms lagForm_normal_form
#print axioms nu_zero_of_layer_coefficients
#print axioms nu_zero_of_triple_root
#print axioms affine_coefficients_zero_of_derivation
#print axioms coefficients_zero_of_collapse

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero
