module

public import IntegrableSystems.Simplex.TrackT.AllOrderPolynomialExpansion
public import IntegrableSystems.Simplex.TrackT.RationalJetAlgebra

/-!
# Comparing polynomial residuals at the first differing coefficient

Two tuples agreeing below a positive order have polynomial residuals differing at that
order by the background Jacobian applied to their coefficient difference. This reuses
the exact all-order correction theorem; it does not assume either tuple solves an equation.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.FormalCoefficientComparison

open MvPolynomial
open Simplex.TrackT.AllOrderPolynomialExpansion Simplex.TrackT.RationalJetAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- Polynomial coefficient comparison at every positive order, with the actual background. -/
theorem coeff_eval_sub (p : MvPolynomial (Fin n) K) (N : ℕ) (hN : 0 < N)
    (x y : Fin n → PowerSeries K)
    (h : ∀ i k, k < N → PowerSeries.coeff k (x i) = PowerSeries.coeff k (y i)) :
    PowerSeries.coeff N (eval₂ PowerSeries.C x p) -
        PowerSeries.coeff N (eval₂ PowerSeries.C y p) =
      ∑ i, eval (PowerSeries.constantCoeff ∘ y) (pderiv i p) *
        (PowerSeries.coeff N (x i) - PowerSeries.coeff N (y i)) := by
  let w := fun i ↦ PowerSeries.coeff N (x i) - PowerSeries.coeff N (y i)
  have hp (i : Fin n) : AgreesThrough N (raiseOrder N y w i) (x i) := by
    intro k hk
    rw [coeff_raiseOrder]
    by_cases he : k = N
    · subst k
      simp [w]
    · simpa only [ite_eq_right he, add_zero] using (h i k (by omega)).symm
  have he := agreesThrough_eval N p (raiseOrder N y w) x hp N le_rfl
  rw [coeff_eval_raiseOrder p N hN y w] at he
  exact (eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using he)).symm

/-- A polynomial with zero background differential has the same next coefficient on
any two tuples agreeing at all lower orders. -/
theorem coeff_eval_eq_of_gradient_zero (p : MvPolynomial (Fin n) K) (N : ℕ) (hN : 0 < N)
    (x y : Fin n → PowerSeries K)
    (h : ∀ i k, k < N → PowerSeries.coeff k (x i) = PowerSeries.coeff k (y i))
    (hd : ∀ i, eval (PowerSeries.constantCoeff ∘ y) (pderiv i p) = 0) :
    PowerSeries.coeff N (eval₂ PowerSeries.C x p) =
      PowerSeries.coeff N (eval₂ PowerSeries.C y p) := by
  simpa only [hd, zero_mul, Finset.sum_const_zero, sub_eq_zero] using
    coeff_eval_sub p N hN x y h

/-- Zero-gradient coefficient comparison for an arbitrary finite set of variables.
Renaming to a finite ordinal preserves the actual background partial derivatives. -/
theorem coeff_eval_eq_of_gradient_zero_finite {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ K) (N : ℕ) (hN : 0 < N) (x y : σ → PowerSeries K)
    (h : ∀ i k, k < N → PowerSeries.coeff k (x i) = PowerSeries.coeff k (y i))
    (hd : ∀ i, eval (PowerSeries.constantCoeff ∘ y) (pderiv i p) = 0) :
    PowerSeries.coeff N (eval₂ PowerSeries.C x p) =
      PowerSeries.coeff N (eval₂ PowerSeries.C y p) := by
  classical
  let e := Fintype.equivFin σ
  have hd' (j : Fin (Fintype.card σ)) :
      eval (PowerSeries.constantCoeff ∘ y ∘ e.symm) (pderiv j (rename e p)) = 0 := by
    obtain ⟨i, rfl⟩ := e.surjective j
    simpa only [pderiv_rename e.injective, eval_rename, Function.comp_def,
      Equiv.symm_apply_apply] using hd i
  have he := coeff_eval_eq_of_gradient_zero (rename e p) N hN (x ∘ e.symm) (y ∘ e.symm)
    (fun i k hk ↦ h (e.symm i) k hk) hd'
  simpa only [eval₂_rename, Function.comp_def, Equiv.symm_apply_apply] using he

/-- Full first-differing-coefficient formula on any finite variable set. -/
theorem coeff_eval_sub_finite {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ K) (N : ℕ) (hN : 0 < N) (x y : σ → PowerSeries K)
    (h : ∀ i k, k < N → PowerSeries.coeff k (x i) = PowerSeries.coeff k (y i)) :
    PowerSeries.coeff N (eval₂ PowerSeries.C x p) -
        PowerSeries.coeff N (eval₂ PowerSeries.C y p) =
      ∑ i, eval (PowerSeries.constantCoeff ∘ y) (pderiv i p) *
        (PowerSeries.coeff N (x i) - PowerSeries.coeff N (y i)) := by
  classical
  let e := Fintype.equivFin σ
  have he := coeff_eval_sub (rename e p) N hN (x ∘ e.symm) (y ∘ e.symm)
    (fun i k hk ↦ h (e.symm i) k hk)
  rw [← e.sum_comp] at he
  simpa only [eval₂_rename, Function.comp_def, Equiv.symm_apply_apply,
    pderiv_rename e.injective, eval_rename] using he

/-- The first coefficient of a polynomial is its actual background Jacobian on the
first input coefficients, for arbitrary finite variable types and every field. -/
theorem coeff_one_eval {σ : Type*} [Fintype σ] (p : MvPolynomial σ K)
    (x : σ → PowerSeries K) :
    PowerSeries.coeff 1 (eval₂ PowerSeries.C x p) =
      ∑ i, eval (PowerSeries.constantCoeff ∘ x) (pderiv i p) *
        PowerSeries.coeff 1 (x i) := by
  have hc : eval₂ PowerSeries.C (PowerSeries.C ∘ PowerSeries.constantCoeff ∘ x) p =
      PowerSeries.C (eval (PowerSeries.constantCoeff ∘ x) p) := by
    simpa only [RingHom.comp_id, eval₂_id] using
      (eval₂_comp_left PowerSeries.C (RingHom.id K) (PowerSeries.constantCoeff ∘ x) p).symm
  have h := coeff_eval_sub_finite p 1 (by decide) x
    (PowerSeries.C ∘ PowerSeries.constantCoeff ∘ x) (by
      intro i k hk
      have hk' : k = 0 := by omega
      subst k
      simp [PowerSeries.coeff_zero_eq_constantCoeff, Function.comp_def])
  rw [hc] at h
  simpa [Function.comp_def] using h

end IntegrableSystems.FormalCoefficientComparison
