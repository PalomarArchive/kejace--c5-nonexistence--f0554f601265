module

public import IntegrableSystems.BHCC.MultiaffineFactor

/-!
# Finite coefficient coordinates for multiaffine polynomials

The exponent vectors have entries in `Fin 2`. Thus a polynomial in `n` variables has exactly
`2^n` available coordinates. These are coefficient encodings, not a BHCC classification.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.FiniteCoefficients

open MvPolynomial

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]

/-- A Boolean exponent vector, represented as a finitely supported natural exponent. -/
noncomputable def exponent (a : σ → Fin 2) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (a i).val)

omit [DecidableEq σ] in
@[simp] theorem exponent_apply (a : σ → Fin 2) (i : σ) : exponent a i = (a i).val := rfl

omit [Fintype σ] [DecidableEq σ] in
/-- Every exponent in the support of a multiaffine polynomial is at most one. -/
theorem coeff_eq_zero_of_one_lt {P : MvPolynomial σ K} (hma : ∀ i, P.degreeOf i ≤ 1)
    {m : σ →₀ ℕ} {i : σ} (hi : 1 < m i) : P.coeff m = 0 := by
  by_contra h
  exact (not_lt_of_ge ((monomial_le_degreeOf i (mem_support_iff.mpr h)).trans (hma i))) hi

omit [DecidableEq σ] in
/-- Distinct Boolean vectors index distinct monomials. -/
theorem exponent_injective : Function.Injective (exponent (σ := σ)) := by
  intro a b h
  exact funext fun i ↦ Fin.ext (congrArg (fun m : σ →₀ ℕ ↦ m i) h)

/-- Reconstruct a polynomial from its finite Boolean-indexed coefficient vector. -/
noncomputable def ofCoefficients (c : (σ → Fin 2) → K) : MvPolynomial σ K :=
  ∑ a, monomial (exponent a) (c a)

/-- Reconstruction has exactly the specified coefficient at each Boolean exponent. -/
@[simp] theorem coeff_ofCoefficients (c : (σ → Fin 2) → K) (a : σ → Fin 2) :
    (ofCoefficients c).coeff (exponent a) = c a := by
  classical
  simp [ofCoefficients, coeff_monomial, exponent_injective.eq_iff]

/-- Every finite coefficient vector represents a multiaffine polynomial. -/
theorem multiaffine_ofCoefficients (c : (σ → Fin 2) → K) (i : σ) :
    (ofCoefficients c).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_sum_le i Finset.univ _).trans (Finset.sup_le fun a _ ↦ ?_)
  by_cases ha : c a = 0
  · simp [ha]
  · rw [degreeOf_monomial_eq _ _ ha, exponent_apply]
    exact Nat.le_of_lt_succ (a i).isLt

/-- The finite vector contains all coefficients of any multiaffine polynomial. -/
theorem ofCoefficients_coeff {P : MvPolynomial σ K} (hma : ∀ i, P.degreeOf i ≤ 1) :
    ofCoefficients (fun a ↦ P.coeff (exponent a)) = P := by
  classical
  ext m
  by_cases hm : ∀ i, m i ≤ 1
  · let a : σ → Fin 2 := fun i ↦ ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    have ha : exponent a = m := Finsupp.ext fun _ ↦ rfl
    rw [← ha, coeff_ofCoefficients]
  · obtain ⟨i, hi⟩ := not_forall.mp hm
    rw [coeff_eq_zero_of_one_lt hma (lt_of_not_ge hi),
      coeff_eq_zero_of_one_lt (multiaffine_ofCoefficients _) (lt_of_not_ge hi)]

/-- Finite coefficient vectors and multiaffine polynomials are equivalent data. -/
noncomputable def coefficientEquiv : ((σ → Fin 2) → K) ≃
    {P : MvPolynomial σ K // ∀ i, P.degreeOf i ≤ 1} where
  toFun c := ⟨ofCoefficients c, multiaffine_ofCoefficients c⟩
  invFun P a := P.val.coeff (exponent a)
  left_inv c := funext (coeff_ofCoefficients c)
  right_inv P := Subtype.ext (ofCoefficients_coeff P.property)

/-- The full sixteen-vertex coefficient vector has 65,536 entries. -/
theorem card_cube4_coordinates : Fintype.card (Cube.Vertex 4 → Fin 2) = 65536 := by
  simp [Cube.Vertex]

/-- Splice two finite exponent vectors along a variable split. -/
def mix (A : Finset σ) (a b : σ → Fin 2) : σ → Fin 2 :=
  fun i ↦ if i ∈ A then a i else b i

/-- Splicing Boolean vectors agrees with filtering and adding natural exponents. -/
theorem exponent_mix (A : Finset σ) (a b : σ → Fin 2) :
    exponent (mix A a b) = (exponent a).filter (· ∈ A) + (exponent b).filter (· ∉ A) := by
  ext i
  by_cases hi : i ∈ A <;> simp [mix, hi]

/-- The explicitly finite coefficient-minor predicate for a variable split. -/
def SplitRankOneFinite (A : Finset σ) (c : (σ → Fin 2) → K) : Prop :=
  ∀ a b, c a * c b = c (mix A a b) * c (mix A b a)

omit [Fintype σ] in
private theorem split_identity_of_large_exponent {P : MvPolynomial σ K}
    (hma : ∀ i, P.degreeOf i ≤ 1) (A : Finset σ) (m n : σ →₀ ℕ)
    {i : σ} (hi : 1 < m i) :
    P.coeff m * P.coeff n =
      P.coeff (m.filter (· ∈ A) + n.filter (· ∉ A)) *
        P.coeff (n.filter (· ∈ A) + m.filter (· ∉ A)) := by
  rw [coeff_eq_zero_of_one_lt hma hi, zero_mul]
  by_cases hA : i ∈ A
  · rw [coeff_eq_zero_of_one_lt hma (i := i) (by simpa [hA] using hi), zero_mul]
  · rw [coeff_eq_zero_of_one_lt hma (m := n.filter (· ∈ A) + m.filter (· ∉ A))
      (i := i) (by simpa [hA] using hi), mul_zero]

/-- The existing split-rank-one predicate is exactly a finite list of coefficient minors. -/
theorem splitRankOne_iff_finite {P : MvPolynomial σ K} (hma : ∀ i, P.degreeOf i ≤ 1)
    (A : Finset σ) :
    SplitRankOne A P ↔ SplitRankOneFinite A (fun a ↦ P.coeff (exponent a)) := by
  constructor
  · intro h a b
    simpa only [exponent_mix] using h (exponent a) (exponent b)
  · intro h m n
    by_cases hm : ∀ i, m i ≤ 1
    · by_cases hn : ∀ i, n i ≤ 1
      · let a : σ → Fin 2 := fun i ↦ ⟨m i, Nat.lt_succ_of_le (hm i)⟩
        let b : σ → Fin 2 := fun i ↦ ⟨n i, Nat.lt_succ_of_le (hn i)⟩
        have ha : exponent a = m := Finsupp.ext fun _ ↦ rfl
        have hb : exponent b = n := Finsupp.ext fun _ ↦ rfl
        simpa only [exponent_mix, ha, hb] using h a b
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        simpa only [mul_comm] using split_identity_of_large_exponent hma A n m (lt_of_not_ge hi)
    · obtain ⟨i, hi⟩ := not_forall.mp hm
      exact split_identity_of_large_exponent hma A m n (lt_of_not_ge hi)

/-- Irreducibility reduces to a finite list of coefficient minors and proper variable splits. -/
theorem irreducible_iff_finite_split_minors {P : MvPolynomial σ K}
    (hP : P ≠ 0) (hunit : ¬ IsUnit P) (hma : ∀ i, P.degreeOf i ≤ 1) :
    Irreducible P ↔ ∀ A ⊆ P.vars, A.Nonempty → A ≠ P.vars →
      ¬ SplitRankOneFinite A (fun a ↦ P.coeff (exponent a)) := by
  simp only [irreducible_iff_not_splitRankOne hP hunit hma, splitRankOne_iff_finite hma]

omit [DecidableEq σ] in
/-- Occurrence of a variable is a finite disjunction of nonzero coefficients. -/
theorem mem_vars_iff_finite_coeff {P : MvPolynomial σ K} (hma : ∀ j, P.degreeOf j ≤ 1)
    (i : σ) : i ∈ P.vars ↔ ∃ a : σ → Fin 2, a i = 1 ∧ P.coeff (exponent a) ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
    have hbound (j : σ) : m j ≤ 1 := (monomial_le_degreeOf j hm).trans (hma j)
    let a : σ → Fin 2 := fun j ↦ ⟨m j, Nat.lt_succ_of_le (hbound j)⟩
    have ha : exponent a = m := Finsupp.ext fun _ ↦ rfl
    refine ⟨a, ?_, by simpa only [ha] using mem_support_iff.mp hm⟩
    apply Fin.ext
    exact Nat.le_antisymm (hbound i) (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmi))
  · rintro ⟨a, ha, hc⟩
    exact (mem_vars_iff_mem_support i).mpr ⟨exponent a, mem_support_iff.mpr hc,
      Finsupp.mem_support_iff.mpr (by simp [ha])⟩

/-- Every variable occurs in the finite coefficient vector. -/
def FullSupport (c : (σ → Fin 2) → K) : Prop :=
  ∀ i, ∃ a : σ → Fin 2, a i = 1 ∧ c a ≠ 0

/-- Full support agrees exactly with occurrence of every polynomial variable. -/
theorem fullSupport_iff (c : (σ → Fin 2) → K) :
    FullSupport c ↔ ∀ i, i ∈ (ofCoefficients c).vars := by
  simp only [FullSupport, mem_vars_iff_finite_coeff (multiaffine_ofCoefficients c),
    coeff_ofCoefficients]

/-- For full-support coefficients, irreducibility is a finite Boolean combination of scalar
quadratic coefficient equalities. No polynomial quantifier remains in this test. -/
theorem irreducible_ofCoefficients_iff [Nonempty σ] {c : (σ → Fin 2) → K}
    (hc : FullSupport c) :
    Irreducible (ofCoefficients c) ↔ ∀ A : Finset σ, A.Nonempty → A ≠ Finset.univ →
      ¬ SplitRankOneFinite A c := by
  classical
  have hall := (fullSupport_iff c).mp hc
  have hvars : (ofCoefficients c).vars = Finset.univ :=
    Finset.eq_univ_of_forall hall
  have hP : ofCoefficients c ≠ 0 := by
    intro h
    simpa [h] using hall (Classical.arbitrary σ)
  have hunit : ¬ IsUnit (ofCoefficients c) := by
    intro h
    obtain ⟨r, _, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp h
    simpa [hr] using hall (Classical.arbitrary σ)
  simpa only [hvars, Finset.subset_univ, forall_true_left, coeff_ofCoefficients] using
    irreducible_iff_finite_split_minors hP hunit (multiaffine_ofCoefficients c)

end IntegrableSystems.BHCC.FiniteCoefficients
