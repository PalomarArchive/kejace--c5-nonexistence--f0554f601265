/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreFactorHomogeneous
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreRank36

/-!
# Polynomial versions of the constant and linear quotient kills

These apply to arbitrary homogeneous quotient polynomials, rather than requiring
an independently supplied list of linear coefficients. The two restrictions are
the exact quotient graph tangents; the result is uniform in every `rho`.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial
variable {K : Type*} [Field K]

/-- Every homogeneous linear polynomial has its canonical coordinate expansion. -/
theorem homogeneous_one_expansion {P : MvPolynomial (Fin 9) K} (hP : P.IsHomogeneous 1) :
    P = ∑ i : Fin 9, monomial (Finsupp.single i 1) (P.coeff (Finsupp.single i 1)) := by
  classical
  ext d
  by_cases hd : d.degree = 1
  · obtain ⟨i, rfl⟩ := (show d ∈ Set.range (fun i : Fin 9 ↦ Finsupp.single i 1) by
      rw [Finsupp.range_single_one]; exact hd)
    simp [coeff_sum, coeff_monomial, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  · have hc : P.coeff d = 0 := hP.coeff_eq_zero hd
    have hne (i : Fin 9) : Finsupp.single i (1 : ℕ) ≠ d := by
      intro he
      have hh := congrArg Finsupp.degree he
      simp only [Finsupp.degree_single] at hh
      exact hd hh.symm
    simp [coeff_sum, coeff_monomial, hne, hc]

/-- The canonical linear coefficients recover evaluation of a homogeneous linear polynomial. -/
theorem eval_homogeneous_one {P : MvPolynomial (Fin 9) K} (hP : P.IsHomogeneous 1)
    (y : Fin 9 → K) : eval y P = linear9 (fun i ↦ P.coeff (Finsupp.single i 1)) y := by
  calc
    _ = eval y (∑ i : Fin 9, monomial (Finsupp.single i 1)
        (P.coeff (Finsupp.single i 1))) := congrArg (eval y) (homogeneous_one_expansion hP)
    _ = _ := by simp [linear9, eval_monomial]

/-- The degree-zero quotient cannot vanish on the first graph tangent unless zero. -/
theorem homogeneous_zero_quotient_kill (rho : K) {P : MvPolynomial (Fin 9) K}
    (hP : P.IsHomogeneous 0) (h01 : ∀ y, eval (sub01 rho y) P = 0) : P = 0 := by
  have hd : P.totalDegree = 0 := Nat.eq_zero_of_le_zero hP.totalDegree_le
  have hp := (totalDegree_eq_zero_iff_eq_C (p := P)).mp hd
  have hz := h01 0
  rw [hp, eval_C] at hz
  rw [hp, hz, C_0]

/-- The degree-one quotient kill for all ratios, including `rho=-1`. -/
theorem homogeneous_one_quotient_kill (rho : K) {P : MvPolynomial (Fin 9) K}
    (hP : P.IsHomogeneous 1)
    (h01 : ∀ y, eval (sub01 rho y) P = 0)
    (h23 : ∀ y, eval (sub23 rho y) P = 0) : P = 0 := by
  have ha := linear9_kill rho (fun i ↦ P.coeff (Finsupp.single i 1))
    (fun y ↦ (eval_homogeneous_one hP (sub01 rho y)).symm.trans (h01 y))
    (fun y ↦ (eval_homogeneous_one hP (sub23 rho y)).symm.trans (h23 y))
  have hexp := homogeneous_one_expansion hP
  rw [hexp]
  apply Finset.sum_eq_zero
  intro i _
  have hc : P.coeff (Finsupp.single i 1) = 0 := congrFun ha i
  simp [hc]

#print axioms homogeneous_zero_quotient_kill
#print axioms homogeneous_one_quotient_kill
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
