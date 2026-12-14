/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapCore
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Pure-algebra prime height bounds and Jacobian independence

This module supplies two reusable algebraic engines for the `Sing` bootstrap (both N12 and N01):
1. `height_le_card_compl_of_disjoint_subring`: if a prime ideal `p` of `K[X_σ]` intersects the
   subalgebra `K[X_S]` trivially, then `p.height ≤ |σ| - |S|` (via localization at nonzero
   polynomials in `K[X_S]` and `MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite`).
2. `algIndep_of_jacobian_det_ne_zero` and `jacobian_det_eq_zero_of_algDep`: in characteristic zero,
   any algebraic dependence among rational functions forces every square Jacobian minor to vanish.
3. `exists_rename_reduced_fraction_of_fracDeriv_eq_zero`: a rational function whose `fracDeriv`
   vanishes outside `Set.range ι` (for injective `ι`) admits a globally coprime fraction
   `rename ι R / rename ι S`.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial Matrix
open IntegrableSystems.BHCC.Quadric
variable {K : Type*} [Field K]

section HeightBounds

/-- If a prime ideal of `K[X_σ]` meets `K[X_S]` trivially, its height is at most `|σ| - |S|`. -/
theorem height_le_card_compl_of_disjoint_subring {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Finset σ) (p : Ideal (MvPolynomial σ K)) [p.IsPrime]
    (hdisj : ∀ f : MvPolynomial S K, rename Subtype.val f ∈ p → f = 0) :
    p.height ≤ ((Fintype.card σ - S.card : ℕ) : ℕ∞) := by
  classical
  let eσ : {x : σ // x ∉ S} ⊕ S ≃ σ :=
    (Equiv.sumComm {x : σ // x ∉ S} S).trans (Equiv.sumCompl (· ∈ S))
  let R := MvPolynomial S K
  let A := MvPolynomial {x : σ // x ∉ S} R
  let L := MvPolynomial {x : σ // x ∉ S} (FractionRing R)
  let e : MvPolynomial σ K ≃ₐ[K] A :=
    (renameEquiv K eσ.symm).trans (sumAlgEquiv K {x : σ // x ∉ S} S)
  let q : Ideal A := Ideal.map e.toRingHom p
  have : q.IsPrime := Ideal.map_isPrime_of_equiv e.toRingEquiv
  have hpeq : p.height = q.height :=
    (e.toRingEquiv.height_map p).symm
  -- Identify `C : R → A` with `e ∘ rename Subtype.val`
  have hC_eq : ∀ f : R, (C f : A) = e (rename Subtype.val f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp only [e, AlgEquiv.trans_apply, rename_C, renameEquiv_apply]
      exact (sumAlgEquiv_C_inl K {x : σ // x ∉ S} S a).symm
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X f s ih =>
      simp only [map_mul, ih, rename_X, e, AlgEquiv.trans_apply, renameEquiv_apply]
      congr 1
      have hs : eσ.symm s.val = Sum.inr s := by
        apply eσ.injective
        simp [eσ]
      rw [hs]
      exact (sumAlgEquiv_X_inr K {x : σ // x ∉ S} S s).symm
  -- Disjointness from `M := (nonZeroDivisors R).map C`
  let M : Submonoid A := (nonZeroDivisors R).map (C : R →+* A)
  have hMdisj : Disjoint (M : Set A) (q : Set A) := by
    rw [Set.disjoint_left]
    intro a haM haq
    rcases haM with ⟨f, hf, rfl⟩
    rw [hC_eq f] at haq
    have hmem : rename Subtype.val f ∈ p := by
      rcases (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp haq with ⟨g, hg, hge⟩
      have hfg : g = rename Subtype.val f := e.injective hge
      exact hfg ▸ hg
    exact nonZeroDivisors.ne_zero hf (hdisj f hmem)
  -- `L = MvPolynomial {x // x ∉ S} (FractionRing R)` is the localization of `A` at `M`
  let _ : Algebra A L := MvPolynomial.algebraMvPolynomial
  have : IsLocalization M L :=
    MvPolynomial.isLocalization (σ := {x : σ // x ∉ S}) (nonZeroDivisors R) (FractionRing R)
  let qL : Ideal L := Ideal.map (algebraMap A L) q
  have : qL.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M L q inferInstance hMdisj
  have hqL : q.height = qL.height :=
    (IsLocalization.height_map_of_disjoint (S := L) M q hMdisj).symm
  have hle_krull : (qL.height : WithBot ℕ∞) ≤ ringKrullDim L :=
    Ideal.height_le_ringKrullDim_of_isPrime (I := qL)
  have hkrull : ringKrullDim L =
      ringKrullDim (FractionRing R) + Nat.card {x : σ // x ∉ S} :=
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite
  have hfld : ringKrullDim (FractionRing R) = 0 :=
    ringKrullDim_eq_zero_of_field (FractionRing R)
  have hcard : Nat.card {x : σ // x ∉ S} = Fintype.card σ - S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hkrull, hfld, zero_add, hcard] at hle_krull
  rw [hpeq, hqL]
  exact WithBot.coe_le_coe.mp hle_krull

/-- Contrapositive: if `p.height > |σ| - |S|`, then `p` contains a nonzero polynomial in `K[X_S]`. -/
theorem exists_nonzero_dep_of_height_ge {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Finset σ) (p : Ideal (MvPolynomial σ K)) [p.IsPrime]
    (hh : ((Fintype.card σ - S.card : ℕ) : ℕ∞) < p.height) :
    ∃ f : MvPolynomial S K, f ≠ 0 ∧ rename Subtype.val f ∈ p := by
  by_contra h
  push Not at h
  have hle := height_le_card_compl_of_disjoint_subring S p (fun f hf ↦ by
    by_contra hf0
    exact h f hf0 hf)
  exact not_lt_of_ge hle hh

end HeightBounds

section PolynomialChainRule

/-- Polynomial chain rule for `pderiv` under an arbitrary coordinate substitution `f`. -/
theorem pderiv_rename_sum {α σ : Type*} [Fintype α] [DecidableEq σ]
    (f : α → σ) (P : MvPolynomial α K) (t : σ) :
    pderiv t (rename f P) =
      ∑ i : α, if f i = t then rename f (pderiv i P) else 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  | mul_X P k hP =>
    have hterm (i : α) :
        (if f i = t then rename f (pderiv i (P * X k)) else 0) =
          (if f i = t then rename f (pderiv i P) else 0) * X (f k) +
            if i = k then (if f k = t then rename f P else 0) else 0 := by
      by_cases hik : i = k
      · subst i
        by_cases hj : f k = t <;>
          simp [hj, pderiv_X, add_comm, mul_comm]
      · by_cases hj : f i = t <;>
          simp [hj, hik, Ne.symm hik, pderiv_X, mul_comm]
    calc
      pderiv t (rename f (P * X k)) =
          (∑ i : α, if f i = t then rename f (pderiv i P) else 0) * X (f k) +
            if f k = t then rename f P else 0 := by
        by_cases hj : f k = t <;>
          simp [map_mul, pderiv_X, hP, hj, add_comm, mul_comm]
      _ = ∑ i : α, ((if f i = t then rename f (pderiv i P) else 0) * X (f k) +
          if i = k then (if f k = t then rename f P else 0) else 0) := by
        simp [Finset.sum_add_distrib, Finset.sum_mul]
      _ = ∑ i : α, if f i = t then rename f (pderiv i (P * X k)) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ (hterm i).symm

end PolynomialChainRule

section JacobianCriterion

variable [CharZero K]

omit [CharZero K] in
private theorem totalDegree_pderiv_lt_h {n : ℕ} {F : MvPolynomial (Fin n) K}
    (i : Fin n) (hpi : pderiv i F ≠ 0) :
    (pderiv i F).totalDegree < F.totalDegree := by
  classical
  have hsup : (pderiv i F).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun he ↦ hpi (MvPolynomial.support_eq_empty.mp he)
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by
    obtain ⟨m, hm⟩ := hsup
    have hm' : m + Finsupp.single i 1 ∈ F.support := by
      have hc := mem_support_iff.mp hm
      rw [coeff_pderiv] at hc
      exact mem_support_iff.mpr (left_ne_zero_of_mul hc)
    have hlt : 0 < (m + Finsupp.single i 1).sum fun _ e ↦ e := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      omega
    exact lt_of_lt_of_le hlt (le_totalDegree hm'))]
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hm' : m + Finsupp.single i 1 ∈ F.support := mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have hle : (m + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ F.totalDegree := le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at hle
  omega

private theorem eq_C_of_pderiv_eq_zero_h {n : ℕ} {F : MvPolynomial (Fin n) K}
    (h : ∀ i : Fin n, pderiv i F = 0) : F = C (F.coeff 0) := by
  ext d
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [coeff_C, ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hd0]
    obtain ⟨i, hi⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd0
    have hdi : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let d' : Fin n →₀ ℕ := d - Finsupp.single i 1
    have hd_eq : d' + Finsupp.single i 1 = d := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [d']; omega
      · simp [d', hji]
    have hpi := congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff d') (h i)
    rw [coeff_pderiv, hd_eq, AddMonoidAlgebra.coeff_zero] at hpi
    have hne : ((d' i : K) + 1) ≠ 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact (mul_eq_zero.mp hpi).resolve_right hne

/-- **General characteristic-zero Jacobian criterion**: if an `n × n` Jacobian minor of
`z : Fin n → FractionRing (MvPolynomial σ K)` is nonzero, then `z` is algebraically independent
over `K`. -/
theorem algIndep_of_jacobian_det_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (z : Fin n → FractionRing (MvPolynomial σ K)) (cols : Fin n → σ)
    (hdet : (Matrix.of fun i j : Fin n ↦ fracDeriv (cols j) (z i)).det ≠ 0) :
    ∀ F : MvPolynomial (Fin n) K, aeval z F = 0 → F = 0 := by
  classical
  let J : Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial σ K)) :=
    Matrix.of fun i j ↦ fracDeriv (cols j) (z i)
  suffices hmain : ∀ d : ℕ, ∀ F : MvPolynomial (Fin n) K, F.totalDegree ≤ d →
      aeval z F = 0 → F = 0 by
    intro F hF
    exact hmain F.totalDegree F le_rfl hF
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro F hFd hFz
  by_cases hF0 : F = 0
  · exact hF0
  have hpderiv_zero : ∀ i : Fin n, pderiv i F = 0 := by
    have hvec : Matrix.vecMul (fun i : Fin n ↦ aeval z (pderiv i F)) J = 0 := by
      ext j
      have hch := congrArg (fracDeriv (cols j)) hFz
      have h0 : fracDeriv (cols j) (0 : FractionRing (MvPolynomial σ K)) = 0 := by
        simpa [map_zero] using fracDeriv_C (E := K) (σ := σ) (cols j) 0
      rw [h0, fracDeriv_aeval] at hch
      simpa [Matrix.vecMul, dotProduct, J] using hch
    have hadj := congrArg (fun w ↦ Matrix.vecMul w J.adjugate) hvec
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.zero_vecMul] at hadj
    intro i
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    have hpi_z : aeval z (pderiv i F) = 0 := (mul_eq_zero.mp hi).resolve_left hdet
    by_contra hpi_ne
    have hlt : (pderiv i F).totalDegree < d :=
      lt_of_lt_of_le (totalDegree_pderiv_lt_h i hpi_ne) hFd
    exact hpi_ne (ih (pderiv i F).totalDegree hlt (pderiv i F) le_rfl hpi_z)
  have hFC := eq_C_of_pderiv_eq_zero_h hpderiv_zero
  rw [hFC, aeval_C] at hFz
  have hc0 : F.coeff 0 = 0 :=
    (algebraMap K (FractionRing (MvPolynomial σ K))).injective (by rw [hFz, map_zero])
  rw [hFC, hc0, map_zero]

/-- Contrapositive: an algebraic dependence among `z` forces every square Jacobian minor to
vanish. -/
theorem jacobian_det_eq_zero_of_algDep {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (z : Fin n → FractionRing (MvPolynomial σ K))
    (hdep : ∃ F : MvPolynomial (Fin n) K, F ≠ 0 ∧ aeval z F = 0)
    (cols : Fin n → σ) :
    (Matrix.of fun i j : Fin n ↦ fracDeriv (cols j) (z i)).det = 0 := by
  by_contra hdet
  obtain ⟨F, hF0, hFz⟩ := hdep
  exact hF0 (algIndep_of_jacobian_det_ne_zero z cols hdet F hFz)

/-- If a rational function in `FractionRing (MvPolynomial σ K)` has zero partial derivative
along every coordinate outside `Set.range ι` (with `ι` injective), it admits a globally
coprime fraction `rename ι R / rename ι S`. -/
theorem exists_rename_reduced_fraction_of_fracDeriv_eq_zero
    {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (ι : α → σ) (hι : Function.Injective ι)
    (f : FractionRing (MvPolynomial σ K))
    (hf : ∀ v : σ, v ∉ Set.range ι → fracDeriv v f = 0) :
    ∃ R S : MvPolynomial α K, S ≠ 0 ∧
      IsRelPrime (rename ι R) (rename ι S) ∧
      f = algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (rename ι R) /
            algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (rename ι S) := by
  obtain ⟨P, D, hrel, hfrac⟩ := IsFractionRing.exists_reduced_fraction (MvPolynomial σ K) f
  have hD : (D : MvPolynomial σ K) ≠ 0 := nonZeroDivisors.ne_zero D.property
  rw [IsFractionRing.mk'_eq_div] at hfrac
  have hderiv : ∀ v : σ, v ∉ Set.range ι → pderiv v P = 0 ∧ pderiv v D.val = 0 := by
    intro v hv
    have he := hf v hv
    rw [← hfrac, fracDeriv_div v P D.val hD] at he
    have hmapD : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) D.val ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D.property
    have hz := (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero 2 hmapD)
    have hzero : pderiv v P * D.val - P * pderiv v D.val = 0 :=
      IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
        (by simpa using hz)
    exact reduced_fraction_derivatives_zero hrel hzero
  have hvars (Q : MvPolynomial σ K) (hQ : ∀ v, v ∉ Set.range ι → pderiv v Q = 0) :
      ↑Q.vars ⊆ Set.range ι := by
    intro v hv
    by_contra hvr
    exact mem_vars_iff_degreeOf_ne_zero.mp hv
      (degreeOf_eq_zero_of_pderiv_eq_zero (hQ v hvr))
  obtain ⟨R, hR⟩ := exists_rename_eq_of_vars_subset_range P ι hι
    (hvars P fun v hv ↦ (hderiv v hv).1)
  obtain ⟨S, hS⟩ := exists_rename_eq_of_vars_subset_range D.val ι hι
    (hvars D.val fun v hv ↦ (hderiv v hv).2)
  refine ⟨R, S, ?_, ?_, ?_⟩
  · intro hz
    exact hD (by rw [← hS, hz, map_zero])
  · rwa [hR, hS]
  · rw [hR, hS]
    exact hfrac.symm

end JacobianCriterion

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
