/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreRank36

/-!
# The degree-two quotient kill for arbitrary multiaffine homogeneous polynomials

This connects the determinant-minus-one certificate to an arbitrary polynomial
in the nine remaining variables. It includes the squarefree expansion proof;
no external coefficient-space identification is a hypothesis.
-/

@[expose] public section

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial
variable {K : Type*} [Field K]

/-- Exponents of the 36 squarefree quadratic monomials. -/
def quadraticExponent (k : Fin 36) : Fin 9 →₀ ℕ :=
  Finsupp.single (quadraticPairs k).1 1 + Finsupp.single (quadraticPairs k).2 1

private theorem quadraticExponent_injective : Function.Injective quadraticExponent := by
  have hc : ∀ k l : Fin 36,
      (∀ i : Fin 9, (if i = (quadraticPairs k).1 then 1 else 0) +
          (if i = (quadraticPairs k).2 then 1 else 0) =
        (if i = (quadraticPairs l).1 then 1 else 0) +
          (if i = (quadraticPairs l).2 then (1 : ℕ) else 0)) → k = l := by decide
  intro k l h
  apply hc k l
  intro i
  have hi := congrArg (fun e : Fin 9 →₀ ℕ ↦ e i) h
  simpa [quadraticExponent, Finsupp.add_apply, Finsupp.single_apply, eq_comm] using hi

private theorem quadraticPairs_covers : ∀ i j : Fin 9, i < j →
    ∃ k : Fin 36, quadraticPairs k = (i,j) := by decide

private theorem exponent_of_quadratic {P : MvPolynomial (Fin 9) K}
    (hP : P.IsHomogeneous 2) (hma : ∀ i, P.degreeOf i ≤ 1)
    {d : Fin 9 →₀ ℕ} (hc : P.coeff d ≠ 0) : ∃ k, d = quadraticExponent k := by
  classical
  have hs : d ∈ P.support := mem_support_iff.mpr hc
  have hdeg : d.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hP hc
  have hdone (i : Fin 9) (hi : i ∈ d.support) : d i = 1 := by
    have hn : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hb := (le_degreeOf_of_mem_support i hs).trans (hma i)
    omega
  have hcard : d.support.card = 2 := by
    calc
      _ = ∑ i ∈ d.support, (1 : ℕ) := by simp
      _ = ∑ i ∈ d.support, d i := Finset.sum_congr rfl (fun i hi ↦ (hdone i hi).symm)
      _ = d.degree := rfl
      _ = 2 := hdeg
  obtain ⟨i,j,hij,hsupp⟩ := Finset.card_eq_two.mp hcard
  have hdij : d = Finsupp.single i 1 + Finsupp.single j 1 := by
    ext v
    by_cases hv : v ∈ d.support
    · rw [hdone v hv]
      have hcases : v = i ∨ v = j := by simpa [hsupp] using hv
      rcases hcases with rfl | rfl <;> simp [Finsupp.add_apply, Finsupp.single_apply, hij, hij.symm]
    · have hvi : v ≠ i := fun he ↦ hv (he ▸ (by simp [hsupp]))
      have hvj : v ≠ j := fun he ↦ hv (he ▸ (by simp [hsupp]))
      simp [Finsupp.notMem_support_iff.mp hv, Finsupp.add_apply, Finsupp.single_apply,
        hvi, hvj, Ne.symm hvi, Ne.symm hvj]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · obtain ⟨k,hk⟩ := quadraticPairs_covers i j hlt
    exact ⟨k, by simpa [quadraticExponent, hk] using hdij⟩
  · obtain ⟨k,hk⟩ := quadraticPairs_covers j i hgt
    exact ⟨k, by simpa [quadraticExponent, hk, add_comm] using hdij⟩

/-- Canonical squarefree quadratic expansion. -/
theorem homogeneous_quadratic_expansion {P : MvPolynomial (Fin 9) K}
    (hP : P.IsHomogeneous 2) (hma : ∀ i, P.degreeOf i ≤ 1) :
    P = ∑ k : Fin 36, monomial (quadraticExponent k) (P.coeff (quadraticExponent k)) := by
  classical
  ext d
  by_cases hc : P.coeff d = 0
  · rw [hc, coeff_sum]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : quadraticExponent k = d
    · simp [coeff_monomial, hk, hc]
    · simp [coeff_monomial, hk]
  · obtain ⟨k,rfl⟩ := exponent_of_quadratic hP hma hc
    simp [coeff_sum, coeff_monomial, quadraticExponent_injective.eq_iff]

/-- The coefficient expansion agrees with the actual quadratic form used by the certificate. -/
theorem eval_homogeneous_quadratic {P : MvPolynomial (Fin 9) K}
    (hP : P.IsHomogeneous 2) (hma : ∀ i, P.degreeOf i ≤ 1) (y : Fin 9 → K) :
    eval y P = quadratic9 (fun k ↦ P.coeff (quadraticExponent k)) y := by
  calc
    _ = eval y (∑ k : Fin 36, monomial (quadraticExponent k)
        (P.coeff (quadraticExponent k))) :=
      congrArg (eval y) (homogeneous_quadratic_expansion hP hma)
    _ = _ := by
      simp only [map_sum, quadratic9]
      apply Finset.sum_congr rfl
      intro k _
      rw [eval_monomial]
      simp [quadraticExponent, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
        (fun _ _ _ ↦ pow_add _ _ _), mul_assoc]

/-- The exact constant-phi quotient kill, now for arbitrary multiaffine homogeneous quadratics. -/
theorem homogeneous_quadratic_quotient_kill {P : MvPolynomial (Fin 9) K}
    (hP : P.IsHomogeneous 2) (hma : ∀ i, P.degreeOf i ≤ 1)
    (h01 : ∀ y, eval (sub01 (-1) y) P = 0)
    (h23 : ∀ y, eval (sub23 (-1) y) P = 0)
    (h12 : ∀ y, eval (sub12 y) P = 0) : P = 0 := by
  have ha := quadratic9_kill (fun k ↦ P.coeff (quadraticExponent k))
    (fun y ↦ (eval_homogeneous_quadratic hP hma _).symm.trans (h01 y))
    (fun y ↦ (eval_homogeneous_quadratic hP hma _).symm.trans (h23 y))
    (fun y ↦ (eval_homogeneous_quadratic hP hma _).symm.trans (h12 y))
  have hexp := homogeneous_quadratic_expansion hP hma
  rw [hexp]
  apply Finset.sum_eq_zero
  intro k _
  have hc : P.coeff (quadraticExponent k) = 0 := congrFun ha k
  simp [hc]

#print axioms homogeneous_quadratic_quotient_kill
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
