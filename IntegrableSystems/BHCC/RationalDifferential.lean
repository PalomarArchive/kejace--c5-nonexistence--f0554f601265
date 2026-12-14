module

public import IntegrableSystems.BHCC.PolynomialTangency
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Zero differential of a rational polynomial quotient

The characteristic-zero algebraic step needed to make the potential-fibre tangent field
nonzero. Numerators and denominators need not initially be relatively prime.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.RationalDifferential

open MvPolynomial PolynomialTangency

variable {K σ : Type*} [Field K]

/-- Removing a common polynomial factor multiplies the cleared differential by its square. -/
theorem differentialNumerator_mul (G N D : MvPolynomial σ K) (i : σ) :
    differentialNumerator (G * N) (G * D) i = G ^ 2 * differentialNumerator N D i := by
  simp only [differentialNumerator, pderiv_mul]
  ring

/-- For relatively prime numerator and denominator in characteristic zero, vanishing of every
cleared partial derivative forces the numerator to be constant. -/
theorem numerator_eq_C_of_isRelPrime [CharZero K] {N D : MvPolynomial σ K}
    (hrel : IsRelPrime N D) (h : ∀ i, differentialNumerator N D i = 0) :
    N = C (N.coeff 0) := by
  apply vars_eq_empty_iff_eq_C.mp
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have heq : D * pderiv i N = N * pderiv i D := sub_eq_zero.mp (h i)
  have hdiv : N ∣ pderiv i N := hrel.dvd_of_dvd_mul_left
    (by rw [heq]; exact dvd_mul_right N (pderiv i D))
  exact (not_dvd_pderiv_of_charZero hi).2 hdiv

/-- Over a characteristic-zero field, a rational polynomial quotient whose every partial
derivative vanishes is constant. No coprimality hypothesis is needed. -/
theorem exists_eq_C_mul_of_differentialNumerator_zero [CharZero K]
    {N D : MvPolynomial σ K} (hD : D ≠ 0)
    (h : ∀ i, differentialNumerator N D i = 0) : ∃ c : K, N = C c * D := by
  let := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial σ K)
  obtain ⟨n, d, hn, hd, hunit⟩ := extract_gcd N D
  generalize hgdef : gcd N D = G at hn hd
  have hG : G ≠ 0 := left_ne_zero_of_mul (hd ▸ hD)
  have hd0 : d ≠ 0 := right_ne_zero_of_mul (hd ▸ hD)
  have hnd (i : σ) : differentialNumerator n d i = 0 := by
    have hi := h i
    rw [hn, hd, differentialNumerator_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero 2 hG)
  have hrel : IsRelPrime n d := gcd_isUnit_iff_isRelPrime.mp hunit
  have hnc : n = C (n.coeff 0) := numerator_eq_C_of_isRelPrime hrel hnd
  have hdc : d = C (d.coeff 0) := numerator_eq_C_of_isRelPrime hrel.symm
    (fun i ↦ sub_eq_zero.mpr (sub_eq_zero.mp (hnd i)).symm)
  have hc0 : d.coeff 0 ≠ 0 := fun hz ↦ hd0 (by rw [hdc, hz, C_0])
  refine ⟨n.coeff 0 / d.coeff 0, ?_⟩
  calc
    N = G * C (n.coeff 0) := hn.trans (congrArg (G * ·) hnc)
    _ = G * C ((n.coeff 0 / d.coeff 0) * d.coeff 0) := by rw [div_mul_cancel₀ _ hc0]
    _ = C (n.coeff 0 / d.coeff 0) * D := by
      rw [map_mul, mul_left_comm]
      exact congrArg (C (n.coeff 0 / d.coeff 0) * ·)
        ((congrArg (G * ·) hdc).symm.trans hd.symm)

end IntegrableSystems.BHCC.RationalDifferential
