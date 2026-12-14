/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapN12Normals
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksGeoIndices

/-!
# Rational normals under coordinate substitutions

The chain rule includes coordinate identifications, so it applies to the symmetric
restriction as well as the two lower-face readings. Regular denominator hypotheses
are retained explicitly.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial
variable {K : Type*} [Field K]

/-- Evaluated polynomial chain rule, including noninjective coordinate substitutions. -/
theorem eval_pderiv_rename_sum {σ τ : Type*} [Fintype σ] [DecidableEq τ]
    (f : σ → τ) (x : τ → K) (P : MvPolynomial σ K) (j : τ) :
    eval x (pderiv j (rename f P)) =
      ∑ i, if f i = j then eval (x ∘ f) (pderiv i P) else 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  | mul_X P k hP =>
    have hterm (i : σ) :
        (if f i = j then eval (x ∘ f) (pderiv i (P * X k)) else 0) =
          (if f i = j then eval (x ∘ f) (pderiv i P) else 0) * x (f k) +
            if i = k then (if f k = j then eval (x ∘ f) P else 0) else 0 := by
      by_cases hik : i = k
      · subst i
        by_cases hj : f k = j <;>
          simp [hj, pderiv_mul, pderiv_X, Pi.single_apply, add_comm, mul_comm]
      · by_cases hj : f i = j <;>
          simp [hj, hik, Ne.symm hik, pderiv_mul, pderiv_X, Pi.single_apply, mul_comm]
    calc
      eval x (pderiv j (rename f (P * X k))) =
          (∑ i, if f i = j then eval (x ∘ f) (pderiv i P) else 0) * x (f k) +
            if f k = j then eval (x ∘ f) P else 0 := by
        by_cases hj : f k = j <;>
          simp [map_mul, pderiv_mul, pderiv_X, Pi.single_apply, eval_rename, hP,
            hj, apply_ite, add_comm, mul_comm]
      _ = ∑ i, ((if f i = j then eval (x ∘ f) (pderiv i P) else 0) * x (f k) +
          if i = k then (if f k = j then eval (x ∘ f) P else 0) else 0) := by
        simp [Finset.sum_add_distrib, Finset.sum_mul]
      _ = ∑ i, if f i = j then eval (x ∘ f) (pderiv i (P * X k)) else 0 :=
        Finset.sum_congr rfl (fun i _ ↦ (hterm i).symm)

/-- Formal chain rule for rational normals, including coordinate identifications. -/
theorem rationalNormal_rename {σ τ : Type*} [Fintype σ] [DecidableEq τ]
    (f : σ → τ) (N D : MvPolynomial σ K) (x : τ → K) (j : τ) :
    rationalNormal (rename f N) (rename f D) x j =
      ∑ i, if f i = j then rationalNormal N D (x ∘ f) i else 0 := by
  classical
  simp only [rationalNormal, eval_rename, eval_pderiv_rename_sum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- The normal of a difference of regular rational functions, in its concrete
cleared numerator and product-denominator presentation. -/
theorem rationalNormal_sub {σ : Type*} (N D R S : MvPolynomial σ K) (x : σ → K)
    (hD : eval x D ≠ 0) (hS : eval x S ≠ 0) :
    rationalNormal (N * S - R * D) (D * S) x =
      rationalNormal N D x - rationalNormal R S x := by
  funext j
  simp only [rationalNormal, pderiv_mul, map_sub, map_add, map_mul, Pi.sub_apply]
  field_simp
  ring

/-- Equal regular fractions have the same normal; the equality is an actual
polynomial cross identity, so it can be differentiated in every coordinate. -/
theorem rationalNormal_eq_of_cross {σ : Type*} (N D R S : MvPolynomial σ K)
    (hcross : N * S = R * D) (x : σ → K)
    (hD : eval x D ≠ 0) (hS : eval x S ≠ 0) :
    rationalNormal N D x = rationalNormal R S x := by
  funext j
  have h0 := congrArg (eval x) hcross
  have h1 := congrArg (eval x) (congrArg (pderiv j) hcross)
  simp only [pderiv_mul, map_mul, map_add] at h0 h1
  dsimp only [rationalNormal]
  field_simp
  linear_combination eval x D * eval x S * h1 -
    (eval x D * eval x (pderiv j S) + eval x S * eval x (pderiv j D)) * h0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
