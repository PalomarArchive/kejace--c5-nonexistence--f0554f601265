/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0UnivCert
public import IntegrableSystems.BHCC.Quadric.ZeroLayerJacobian
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Algebraic tools for the finite Sing bootstrap

Coprimality excludes height-one indeterminacy primes. Regular rational equations on a
common height-one prime have proportional normals at a smooth point. A characteristic-zero
rational function with zero partial derivative belongs to the field omitting that variable.
The component and transcendence-degree bridges for N12/N01 are separate obligations.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial
open IntegrableSystems.Cube
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2
variable {K : Type*} [Field K]

/-- A coprime pair in a polynomial UFD is contained in no height-one prime. -/
theorem no_height_one_of_isRelPrime {σ : Type*} {A B : MvPolynomial σ K}
    (hcop : IsRelPrime A B) (p : Ideal (MvPolynomial σ K)) [p.IsPrime]
    (hp : p.height = 1) : ¬ (A ∈ p ∧ B ∈ p) := by
  intro hAB
  letI : p.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp
  let h := Submodule.IsPrincipal.generator p
  have hA : h ∣ A := (Submodule.IsPrincipal.mem_iff_generator_dvd p).mp hAB.1
  have hB : h ∣ B := (Submodule.IsPrincipal.mem_iff_generator_dvd p).mp hAB.2
  have hu : IsUnit h := hcop hA hB
  exact Ideal.IsPrime.ne_top (inferInstance : p.IsPrime)
    (p.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem p) hu)

/-- Irreducibility and top dependence give the indeterminacy height bound. -/
theorem indeterminacy_no_height_one {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hI : Irreducible Q) (ht : top4V ∈ Q.vars)
    (p : Ideal (MvPolynomial (Vertex 4) K)) [p.IsPrime] (hp : p.height = 1) :
    ¬ (pderiv top4V Q ∈ p ∧ killVarBT top4V Q ∈ p) := by
  have hA : pderiv top4V Q ≠ 0 := by
    intro hz
    have he := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
    rw [hz, mul_zero, add_zero] at he
    have hd : Q.degreeOf top4V = 0 := he ▸ degreeOf_killVarBT_self top4V Q
    exact mem_vars_iff_degreeOf_ne_zero.mp ht hd
  exact no_height_one_of_isRelPrime (isRelPrime_pderiv_killVarBT (hMA top4V) hI hA) p hp

/-- The formal differential of a rational function regular at `x`, using any regular
numerator/denominator presentation. -/
def rationalNormal {σ : Type*} (N D : MvPolynomial σ K) (x : σ → K) : σ → K :=
  fun v ↦ (eval x D * eval x (pderiv v N) - eval x N * eval x (pderiv v D)) /
    (eval x D) ^ 2

/-- Product rule on the hypersurface, with the denominator nonzero at the point. -/
theorem rationalNormal_mul {σ : Type*} (h u D : MvPolynomial σ K) (x : σ → K)
    (hh : eval x h = 0) (hD : eval x D ≠ 0) :
    rationalNormal (h * u) D x = (eval x u / eval x D) •
      (fun v ↦ eval x (pderiv v h)) := by
  funext v
  simp only [rationalNormal, pderiv_mul, map_add, map_mul, hh, zero_mul, add_zero,
    mul_zero, zero_add, sub_zero, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- Pure UFD local algebra: two regular rational equations in a common height-one prime
have parallel differentials when the first differential is nonzero. -/
theorem normal_parallel_of_common_height_one_prime {σ : Type*}
    (p : Ideal (MvPolynomial σ K)) [p.IsPrime] (hp : p.height = 1)
    (x : σ → K) (hx : ∀ f ∈ p, eval x f = 0)
    (N₁ D₁ N₂ D₂ : MvPolynomial σ K) (hN₁ : N₁ ∈ p) (hN₂ : N₂ ∈ p)
    (hD₁ : eval x D₁ ≠ 0) (hD₂ : eval x D₂ ≠ 0)
    (hdf : rationalNormal N₁ D₁ x ≠ 0) :
    ∃ t : K, rationalNormal N₂ D₂ x = t • rationalNormal N₁ D₁ x := by
  letI : p.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp
  let h := Submodule.IsPrincipal.generator p
  have hh : eval x h = 0 := hx h (Submodule.IsPrincipal.generator_mem p)
  obtain ⟨u, hu⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd p).mp hN₁
  obtain ⟨v, hv⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd p).mp hN₂
  change N₁ = h * u at hu
  change N₂ = h * v at hv
  have hfu := rationalNormal_mul h u D₁ x hh hD₁
  have hgv := rationalNormal_mul h v D₂ x hh hD₂
  have ha : eval x u / eval x D₁ ≠ 0 := by
    intro hz
    exact hdf (by rw [hu, hfu, hz, zero_smul])
  refine ⟨(eval x v / eval x D₂) / (eval x u / eval x D₁), ?_⟩
  rw [hv, hu, hgv, hfu, smul_smul, div_mul_cancel₀ _ ha]

/-- Differentiation strictly lowers the degree in its own coordinate if it is nonzero. -/
theorem degreeOf_pderiv_lt {σ : Type*} {P : MvPolynomial σ K} {v : σ}
    (hP : pderiv v P ≠ 0) : (pderiv v P).degreeOf v < P.degreeOf v := by
  classical
  have hd : 0 < P.degreeOf v := by
    by_contra hn
    apply hP
    apply pderiv_eq_zero_of_notMem_vars
    intro hv
    exact mem_vars_iff_degreeOf_ne_zero.mp hv (by omega)
  apply (degreeOf_lt_iff hd).mpr
  intro m hm
  have hc : P.coeff (m + Finsupp.single v 1) ≠ 0 := by
    exact left_ne_zero_of_mul (by simpa only [coeff_pderiv] using mem_support_iff.mp hm)
  have hb := monomial_le_degreeOf v (mem_support_iff.mpr hc)
  have hb' : m v + 1 ≤ P.degreeOf v := by simpa using hb
  omega

/-- A polynomial cannot divide its nonzero partial derivative. -/
theorem pderiv_eq_zero_of_dvd {σ : Type*} {P : MvPolynomial σ K} {v : σ}
    (h : P ∣ pderiv v P) : pderiv v P = 0 := by
  by_contra hn
  obtain ⟨R, hR⟩ := h
  have hP : P ≠ 0 := by rintro rfl; simp at hn
  have hR0 : R ≠ 0 := by intro hz; apply hn; rw [hR, hz, mul_zero]
  have hd := degreeOf_pderiv_lt hn
  rw [hR, degreeOf_mul_eq hP hR0] at hd
  omega

/-- In characteristic zero, a zero partial derivative means degree zero in that coordinate. -/
theorem degreeOf_eq_zero_of_pderiv_eq_zero [CharZero K] {σ : Type*}
    {P : MvPolynomial σ K} {v : σ} (h : pderiv v P = 0) : P.degreeOf v = 0 := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_eq_zero.mpr fun m hm ↦ ?_
  by_contra hmv
  let m' : σ →₀ ℕ := m - Finsupp.single v 1
  have he : m' + Finsupp.single v 1 = m := by
    ext j
    by_cases hj : j = v
    · subst j
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [m', hj]
  have hc := congrArg (fun f : MvPolynomial σ K ↦ f.coeff m') h
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, he] at hc
  have he' : m' v + 1 = m v := by
    have := congrArg (fun f : σ →₀ ℕ ↦ f v) he
    simpa using this
  have hcast : ((m' v : K) + 1) = (m v : K) := by exact_mod_cast he'
  rw [hcast] at hc
  rcases mul_eq_zero.mp hc with hz | hz
  · exact mem_support_iff.mp hm hz
  · exact hmv (Nat.cast_eq_zero.mp hz)

/-- The zero-derivative identity for a reduced fraction forces both polynomial derivatives
zero, over every characteristic. -/
theorem reduced_fraction_derivatives_zero {σ : Type*} {P D : MvPolynomial σ K}
    (hrel : IsRelPrime P D) {v : σ}
    (h : pderiv v P * D - P * pderiv v D = 0) :
    pderiv v P = 0 ∧ pderiv v D = 0 := by
  have he : pderiv v P * D = P * pderiv v D := sub_eq_zero.mp h
  have hp : P ∣ pderiv v P := hrel.dvd_of_dvd_mul_right ⟨pderiv v D, he⟩
  have hD : D ∣ pderiv v D := hrel.symm.dvd_of_dvd_mul_right
    ⟨pderiv v P, by linear_combination -he⟩
  exact ⟨pderiv_eq_zero_of_dvd hp, pderiv_eq_zero_of_dvd hD⟩

section RationalIndependence
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [CharZero K]
abbrev Rational := FractionRing (MvPolynomial σ K)

/-- Explicit numerator/denominator independence for a rational function with zero derivative. -/
theorem exists_omitting_fraction_of_fracDeriv_eq_zero (v : σ) (f : Rational (K := K) (σ := σ))
    (hf : fracDeriv v f = 0) :
    ∃ P D : MvPolynomial {w : σ // w ≠ v} K, D ≠ 0 ∧
      f = algebraMap (MvPolynomial σ K) (Rational (K := K) (σ := σ)) (rename Subtype.val P) /
        algebraMap (MvPolynomial σ K) (Rational (K := K) (σ := σ)) (rename Subtype.val D) := by
  obtain ⟨P, D, hrel, hfrac⟩ := IsFractionRing.exists_reduced_fraction (MvPolynomial σ K) f
  have hD : (D : MvPolynomial σ K) ≠ 0 := nonZeroDivisors.ne_zero D.property
  rw [IsFractionRing.mk'_eq_div] at hfrac
  have hzero : pderiv v P * D.val - P * pderiv v D.val = 0 := by
    have he := hf
    rw [← hfrac, fracDeriv_div v P D.val hD] at he
    have hmapD : algebraMap (MvPolynomial σ K) (Rational (K := K) (σ := σ)) D.val ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D.property
    have hz := (div_eq_zero_iff).mp he
    have hz' := hz.resolve_right (pow_ne_zero 2 hmapD)
    exact (IsFractionRing.injective (MvPolynomial σ K) (Rational (K := K) (σ := σ))) (by simpa using hz')
  obtain ⟨hp, hd⟩ := reduced_fraction_derivatives_zero hrel hzero
  have hvars (R : MvPolynomial σ K) (hR : pderiv v R = 0) :
      ↑R.vars ⊆ Set.range (Subtype.val : {w : σ // w ≠ v} → σ) := by
    intro w hw
    refine ⟨⟨w, ?_⟩, rfl⟩
    intro he
    subst w
    exact mem_vars_iff_degreeOf_ne_zero.mp hw (degreeOf_eq_zero_of_pderiv_eq_zero hR)
  obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset_range P Subtype.val
    Subtype.val_injective (hvars P hp)
  obtain ⟨D', hD'⟩ := exists_rename_eq_of_vars_subset_range D.val Subtype.val
    Subtype.val_injective (hvars D.val hd)
  refine ⟨P', D', ?_, ?_⟩
  · intro hz
    exact hD (by rw [← hD', hz, map_zero])
  · rw [hP', hD']
    exact hfrac.symm

/-- The rational subfield generated by every coordinate except `v`. -/
def omittingField (v : σ) : IntermediateField K (Rational (K := K) (σ := σ)) :=
  IntermediateField.adjoin K (Set.range fun w : {w : σ // w ≠ v} ↦
    algebraMap (MvPolynomial σ K) (Rational (K := K) (σ := σ)) (X w.val))

/-- Polynomial substitutions using only retained variables lie in the retained subfield. -/
theorem rename_mem_omittingField (v : σ) (P : MvPolynomial {w : σ // w ≠ v} K) :
    algebraMap (MvPolynomial σ K) (Rational (K := K) (σ := σ)) (rename Subtype.val P) ∈ omittingField v := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact (omittingField v).algebraMap_mem a
  | add p q hp hq => simpa using (omittingField v).add_mem hp hq
  | mul_X p w hp =>
    simp only [map_mul, rename_X]
    exact (omittingField v).mul_mem hp
      (IntermediateField.subset_adjoin K _ (Set.mem_range_self w))

/-- Characteristic-zero rational zero-derivative independence, with genuine subfield membership. -/
theorem mem_omittingField_of_fracDeriv_eq_zero (v : σ)
    (f : Rational (K := K) (σ := σ)) (hf : fracDeriv v f = 0) : f ∈ omittingField v := by
  obtain ⟨P, D, -, rfl⟩ := exists_omitting_fraction_of_fracDeriv_eq_zero v f hf
  exact (omittingField v).div_mem (rename_mem_omittingField v P) (rename_mem_omittingField v D)

end RationalIndependence
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap

#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap.indeterminacy_no_height_one
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap.normal_parallel_of_common_height_one_prime
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap.mem_omittingField_of_fracDeriv_eq_zero
