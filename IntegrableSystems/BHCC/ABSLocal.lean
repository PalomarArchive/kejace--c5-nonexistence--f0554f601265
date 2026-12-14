module

public import IntegrableSystems.BHCC.MultiaffineFactor
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Nullstellensatz

/-!
# The irreducibility condition of ABS 2012, Definition 1

`ABSLocal` is an algebraic (divisibility) reading of ABS 2012 Definition 1, pp. 3–4, for
polynomials; ABS state a condition on locally analytic `F` and solution branches. The owner's
`IsBHCCPoly` is unchanged.

For a multiaffine polynomial, ABS-local is absolute irreducibility together with the occurrence of
every variable (`absLocal_iff_of_multiaffine`, any field), equivalently absolute irreducibility
together with admissible data (`absLocal_iff_admissible_of_multiaffine`). The admissibility
correspondence is global (principal opens `∂_vP ≠ 0`), stronger than ABS's local branch
solvability. In characteristic zero absolute irreducibility with every variable implies ABS-local
(`absLocal_of_absIrreducible`, any degree), so `IsBHCCPoly → ABSLocal` (`IsBHCCPoly.absLocal`);
the converse fails (`absLocal_sumProd`, `not_absIrreducible_sumProd`, ABS's own `F = AB`
example), and ABS-local does not imply E1-edge (`exists_absLocal_not_e1Edge`).

Facet-lift regression: a facet lift is not ABS-local (`not_absLocal_facetLift`) and no admissible
domain of it meets the solution locus (`facetLift_solLocus_inter_domain_eq_empty`). For the lifted
Schwarzian BKP equation the unrepaired admissibility clause holds while genericity and ABS-local
fail (`sbkpLift_unrepaired_gap`). `sbkpLift_unrepaired_gap` does not prove that the lift passes
Consistent5 or E1-edge. The geometric reading via the Nullstellensatz is
`absLocal_iff_exists_point`.

No result here is a BHCC solution.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial

/-! ## Project-local Mathlib supplement — ABSLocal -/

section Derivative

variable {σ R : Type*}

/-- A factor free of `X_i` passes through `∂_i` (project-local: Lemma `lem:absl_deriv_mul`). -/
theorem pderiv_mul_of_notMem_vars [CommSemiring R] {i : σ} {B C : MvPolynomial σ R}
    (h : i ∉ B.vars) : pderiv i (B * C) = B * pderiv i C := by
  rw [pderiv_mul, pderiv_eq_zero_of_notMem_vars h, zero_mul, zero_add]

/-- Evaluation ignores the value at a variable that does not occur. -/
private lemma eval_update_of_notMem_vars [DecidableEq σ] [CommSemiring R]
    {g : MvPolynomial σ R} {i : σ}
    (h : i ∉ g.vars) (f : σ → R) (y : R) : eval (Function.update f i y) g = eval f g := by
  apply eval₂_congr
  intro j c hj hc
  have hji : j ≠ i := by
    rintro rfl
    exact h ((mem_vars_iff_mem_support j).2 ⟨c, mem_support_iff.2 hc, hj⟩)
  simp [Function.update_of_ne hji]

/-- The derivative of a polynomial of degree at most one in `X_i` is free of `X_i`. -/
private lemma notMem_vars_pderiv [CommSemiring R] {P : MvPolynomial σ R} {i : σ}
    (hma : P.degreeOf i ≤ 1) : i ∉ (pderiv i P).vars := by
  classical
  intro hi
  obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support i).1 hi
  rw [mem_support_iff, coeff_pderiv] at hm
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 him)
  have hc : P.coeff (m + Finsupp.single i 1) = 0 := by
    by_contra hc
    have := monomial_le_degreeOf i (mem_support_iff.2 hc)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  exact hm (by rw [hc, zero_mul])

/-- A polynomial of degree at most one in `X_i` is `X_i ∂_iP` plus a polynomial free of `X_i`. -/
private lemma exists_eq_X_mul_pderiv_add [CommRing R] {P : MvPolynomial σ R} {i : σ}
    (hma : P.degreeOf i ≤ 1) :
    ∃ Q : MvPolynomial σ R, i ∉ Q.vars ∧ P = X i * pderiv i P + Q := by
  classical
  refine ⟨P - X i * pderiv i P, ?_, by ring⟩
  intro hi
  obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support i).1 hi
  apply (mem_support_iff.1 hm)
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 him)
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.2 hmi
  rw [coeff_sub, coeff_X_mul', ite_eq_left_of_eq_true _ _ (eq_true him), coeff_pderiv, tsub_add_cancel_of_le hle,
    Finsupp.tsub_apply, Finsupp.single_eq_same]
  rcases Nat.lt_or_ge (m i) 2 with h2 | h2
  · have : m i - 1 = 0 := by omega
    rw [this]
    simp
  · have hc : P.coeff m = 0 := by
      by_contra hc
      have := monomial_le_degreeOf i (mem_support_iff.2 hc)
      omega
    rw [hc, zero_mul, sub_zero]

/-- A polynomial of degree at most one in `X_i` is affine in the value at `i`, with slope `∂_iP`. -/
theorem eval_update_of_degreeOf_le_one [DecidableEq σ] [CommRing R] {P : MvPolynomial σ R} {i : σ}
    (hma : P.degreeOf i ≤ 1) (f : σ → R) (y : R) :
    eval (Function.update f i y) P = y * eval f (pderiv i P) + eval (Function.update f i 0) P := by
  obtain ⟨Q, hQ, hPQ⟩ := exists_eq_X_mul_pderiv_add hma
  have hd := notMem_vars_pderiv hma
  generalize pderiv i P = D at hPQ hd ⊢
  subst hPQ
  simp only [map_add, map_mul, eval_X, Function.update_self, eval_update_of_notMem_vars hd,
    eval_update_of_notMem_vars hQ, zero_mul, zero_add]

/-- No polynomial of degree at most one in an occurring variable `X_i` divides its own derivative
`∂_iP`, and that derivative is nonzero (project-local: Lemma `lem:absl_not_dvd`). -/
theorem not_dvd_pderiv_of_multiaffine [CommRing R] [IsDomain R] {P : MvPolynomial σ R} {i : σ}
    (hma : P.degreeOf i ≤ 1) (hi : i ∈ P.vars) : pderiv i P ≠ 0 ∧ ¬ P ∣ pderiv i P := by
  classical
  have hne : pderiv i P ≠ 0 := by
    obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support i).1 hi
    have hmi : m i = 1 := by
      have := monomial_le_degreeOf i hm
      have := Finsupp.mem_support_iff.1 him
      omega
    have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.2 hmi.ge
    intro h0
    have hc := coeff_pderiv (i := i) P (m - Finsupp.single i 1)
    rw [h0, AddMonoidAlgebra.coeff_zero, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same,
      hmi] at hc
    exact (mem_support_iff.1 hm) (by simpa using hc.symm)
  refine ⟨hne, ?_⟩
  rintro ⟨q, hq⟩
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hi
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hne (by rw [hq, mul_zero])
  have h0 : (pderiv i P).degreeOf i = 0 := by
    by_contra h
    exact notMem_vars_pderiv hma (mem_vars_iff_degreeOf_ne_zero.2 h)
  rw [hq, degreeOf_mul_eq hP0 hq0] at h0
  exact mem_vars_iff_degreeOf_ne_zero.1 hi (by omega)

end Derivative

section Def

variable {σ K : Type*} [Field K]

/-- ABS-local irreducibility (algebraic reading of ABS 2012 Definition 1, pp. 3–4, for
polynomials): `P` is nonconstant and no irreducible factor of `P` over `AlgebraicClosure K` divides
a partial derivative `∂_iP`. ABS state the condition for locally analytic `F` and solution
branches; this divisibility form is the polynomial reading (project-local, `def:absl_def`). -/
def ABSLocal (P : MvPolynomial σ K) : Prop :=
  NonConst P ∧ ∀ i : σ, ∀ A : MvPolynomial σ (AlgebraicClosure K), Irreducible A →
    A ∣ MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P →
      ¬ A ∣ pderiv i (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P)

omit [Field K] in
private lemma degreeOf_map_of_injective {L : Type*} [CommSemiring K] [CommSemiring L]
    {φ : K →+* L} (hφ : Function.Injective φ) (P : MvPolynomial σ K) (i : σ) :
    (MvPolynomial.map φ P).degreeOf i = P.degreeOf i := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup, support_map_of_injective P hφ]

private lemma vars_nonempty_of_not_isUnit {L : Type*} [Field L] {g : MvPolynomial σ L}
    (hg : g ≠ 0) (hu : ¬ IsUnit g) : g.vars.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hv
  rw [vars_eq_empty_iff_eq_C] at hv
  refine hu (isUnit_iff_eq_C_of_isReduced.2 ⟨g.coeff 0, Ne.isUnit fun h0 ↦ hg ?_, hv⟩)
  rw [hv, h0, C_0]

private lemma NonConst.ne_zero {L : Type*} [Field L] {g : MvPolynomial σ L} (h : NonConst g) :
    g ≠ 0 := by
  rintro rfl
  obtain ⟨x, y, hxy⟩ := h
  simp at hxy

/-- The derivative of a multiaffine polynomial is multiaffine. -/
private lemma pderiv_multiaffine {R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    (hma : ∀ i, P.degreeOf i ≤ 1) (i j : σ) : (pderiv i P).degreeOf j ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hc : P.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hm
  have := monomial_le_degreeOf j (mem_support_iff.2 hc)
  have := hma j
  simp only [Finsupp.add_apply] at *
  omega

/-- A nonzero multiaffine polynomial in finitely many variables over a field is nonzero at some
point of `{0,1}^σ` (combinatorial Nullstellensatz; no infinitude of `K` is needed). -/
private lemma exists_eval_ne_zero_of_multiaffine [Finite σ] {g : MvPolynomial σ K}
    (hma : ∀ i, g.degreeOf i ≤ 1) (hg : g ≠ 0) : ∃ f : σ → K, eval f g ≠ 0 := by
  classical
  by_contra hall
  simp only [not_exists, not_not] at hall
  refine hg (eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ {0, 1}) (fun j ↦ ?_)
    (fun x _ ↦ hall x))
  rw [Finset.card_pair zero_ne_one]
  exact Nat.lt_succ_of_le (hma j)

/-- A multiaffine polynomial over a field (finitely many variables) with an occurring variable is
nonconstant as a function: its derivative is a nonzero multiaffine polynomial, hence nonzero at a
point of `{0,1}^σ` (combinatorial Nullstellensatz). -/
private lemma nonConst_of_multiaffine [Finite σ] {P : MvPolynomial σ K}
    (hma : ∀ i, P.degreeOf i ≤ 1) {i : σ} (hi : i ∈ P.vars) : NonConst P := by
  classical
  obtain ⟨f, hf⟩ := exists_eval_ne_zero_of_multiaffine (pderiv_multiaffine hma i)
    (not_dvd_pderiv_of_multiaffine (hma i) hi).1
  refine ⟨Function.update f i 1, Function.update f i 0, fun h ↦ hf ?_⟩
  rw [eval_update_of_degreeOf_le_one (hma i) f 1] at h
  simpa using h

/-- For a multiaffine polynomial over any field, ABS-local is absolute irreducibility together with
the occurrence of every variable (project-local: Theorem `thm:absl_iff_ma`). -/
theorem absLocal_iff_of_multiaffine {P : MvPolynomial σ K} (hma : ∀ i, P.degreeOf i ≤ 1) :
    ABSLocal P ↔ AbsIrreducible P ∧ ∀ i, i ∈ P.vars := by
  set φ := algebraMap K (AlgebraicClosure K)
  have hinj : Function.Injective φ := φ.injective
  have hvars : (MvPolynomial.map φ P).vars = P.vars := vars_map_of_injective P hinj
  have hmma : ∀ i, (MvPolynomial.map φ P).degreeOf i ≤ 1 := fun i ↦
    (degreeOf_map_of_injective hinj P i).trans_le (hma i)
  constructor
  · rintro ⟨hnc, habs⟩
    have hu := hnc.map.not_isUnit
    have h0 := hnc.map.ne_zero
    have hall : ∀ i, i ∈ P.vars := by
      intro i
      by_contra hi
      rw [← hvars] at hi
      obtain ⟨A, hA, hAP⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
      exact habs i A hA hAP (by rw [pderiv_eq_zero_of_notMem_vars hi]; exact dvd_zero A)
    refine ⟨⟨hu, fun B C hBC ↦ ?_⟩, hall⟩
    by_contra hnot
    obtain ⟨hBu, hCu⟩ := not_or.1 hnot
    have hB0 : B ≠ 0 := left_ne_zero_of_mul (hBC ▸ h0)
    have hC0 : C ≠ 0 := right_ne_zero_of_mul (hBC ▸ h0)
    have hdisj := disjoint_vars_of_mul_eq hBC hmma
    obtain ⟨i, hiC⟩ := vars_nonempty_of_not_isUnit hC0 hCu
    have hiB : i ∉ B.vars := Finset.disjoint_right.1 hdisj hiC
    obtain ⟨A, hA, hAB⟩ := WfDvdMonoid.exists_irreducible_factor hBu hB0
    refine habs i A hA (hBC ▸ hAB.mul_right C) ?_
    rw [hBC, pderiv_mul_of_notMem_vars hiB]
    exact hAB.mul_right _
  · rintro ⟨habs, hall⟩
    have : Finite σ := Finite.of_injective (fun i ↦ (⟨i, hall i⟩ : P.vars))
      fun a b h ↦ congrArg Subtype.val h
    obtain ⟨i, hi⟩ := vars_nonempty_of_not_isUnit
      (fun h ↦ habs.ne_zero h) habs.not_isUnit
    rw [hvars] at hi
    refine ⟨nonConst_of_multiaffine hma hi, fun j A hA hAP hAd ↦ ?_⟩
    have hPA : MvPolynomial.map φ P ∣ A := hA.dvd_symm habs hAP
    exact (not_dvd_pderiv_of_multiaffine (hmma j) (hvars ▸ hall j)).2 (hPA.trans hAd)

end Def

/-! ## ABS-local and the admissibility clause -/

section Admissible

variable {K : Type*} [Field K]

/-- A multiaffine equation is uniquely solvable at an occurring vertex `v` on the principal open set
`∂_vP ≠ 0` (project-local: Lemma `lem:absl_usolve`). The blueprint assumes `K` infinite; the
combinatorial Nullstellensatz makes that hypothesis unnecessary. -/
theorem uniquelySolvableAt_pderiv {P : MvPolynomial (Vertex 4) K} (hma : ∀ i, P.degreeOf i ≤ 1)
    {v : Vertex 4} (hv : v ∈ P.vars) : UniquelySolvableAt (polyFn P) v (pderiv v P) := by
  refine ⟨fun f y ↦ eval_update_of_notMem_vars (notMem_vars_pderiv (hma v)) f y,
    exists_eval_ne_zero_of_multiaffine (pderiv_multiaffine hma v)
      (not_dvd_pderiv_of_multiaffine (hma v) hv).1, fun f hf ↦ ?_⟩
  have hP : ∀ y, polyFn P (Function.update f v y) =
      y * eval f (pderiv v P) + eval (Function.update f v 0) P :=
    eval_update_of_degreeOf_le_one (hma v) f
  refine ⟨-eval (Function.update f v 0) P / eval f (pderiv v P), ?_, fun y hy ↦ ?_⟩
  · beta_reduce
    rw [hP]
    field_simp
    ring
  · beta_reduce at hy
    rw [hP] at hy
    field_simp
    linear_combination hy

/-- Unique solvability at `v` forces `v` to occur in `P`, over any field (project-local: Lemma
`lem:absl_vars`). -/
theorem mem_vars_of_uniquelySolvableAt {P : MvPolynomial (Vertex 4) K} {v : Vertex 4}
    {g : MvPolynomial (Vertex 4) K} (h : UniquelySolvableAt (polyFn P) v g) : v ∈ P.vars := by
  by_contra hv
  obtain ⟨-, ⟨f, hf⟩, hu⟩ := h
  obtain ⟨y, hy, huniq⟩ := hu f hf
  have h1 : polyFn P (Function.update f v (y + 1)) = 0 := by
    change eval _ P = 0 at hy ⊢
    rw [eval_update_of_notMem_vars hv] at hy ⊢
    exact hy
  have := huniq _ h1
  simp at this

/-- The derivatives `v ↦ ∂_vP` are admissible data for a multiaffine `P` in which every vertex
occurs (project-local: Theorem `thm:absl_admissible`; a global reading on the principal opens
`∂_vP ≠ 0`, stronger than ABS's local branch solvability). -/
noncomputable def admissibleData_of_multiaffine {P : MvPolynomial (Vertex 4) K}
    (hma : ∀ i, P.degreeOf i ≤ 1) (hall : ∀ v, v ∈ P.vars) : AdmissibleData (polyFn P) where
  witness v := pderiv v P
  solvable v := uniquelySolvableAt_pderiv hma (hall v)

/-- For multiaffine `P`, ABS-local is absolute irreducibility plus admissibility (project-local:
Theorem `thm:absl_admissible`). The admissibility correspondence is global (principal opens
`∂_vP ≠ 0`), stronger than ABS's local branch solvability. Any field. -/
theorem absLocal_iff_admissible_of_multiaffine {P : MvPolynomial (Vertex 4) K}
    (hma : ∀ i, P.degreeOf i ≤ 1) :
    ABSLocal P ↔ AbsIrreducible P ∧ Nonempty (AdmissibleData (polyFn P)) := by
  rw [absLocal_iff_of_multiaffine hma]
  refine and_congr_right fun _ ↦ ⟨fun hall ↦ ⟨admissibleData_of_multiaffine hma hall⟩, ?_⟩
  rintro ⟨A⟩ v
  exact mem_vars_of_uniquelySolvableAt (A.solvable v)

end Admissible

/-! ## Absolute irreducibility and ABS-local in characteristic zero -/

section CharZero

variable {σ R : Type*}

/-- In characteristic zero no polynomial divides its derivative in an occurring variable, and the
derivative is nonzero (any degree; fails in characteristic `p` for `X^p`). -/
theorem not_dvd_pderiv_of_charZero [CommRing R] [IsDomain R] [CharZero R]
    {P : MvPolynomial σ R} {i : σ} (hi : i ∈ P.vars) : pderiv i P ≠ 0 ∧ ¬ P ∣ pderiv i P := by
  classical
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hi
  set d := P.degreeOf i with hd
  have hd1 : d ≠ 0 := mem_vars_iff_degreeOf_ne_zero.1 hi
  obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 hP0)
    fun m ↦ m i
  rw [← degreeOf_eq_sup, ← hd] at hmd
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.2 (by omega)
  have hne : pderiv i P ≠ 0 := by
    intro h0
    have hc := coeff_pderiv (i := i) P (m - Finsupp.single i 1)
    rw [h0, AddMonoidAlgebra.coeff_zero, tsub_add_cancel_of_le hle, Finsupp.tsub_apply,
      Finsupp.single_eq_same, ← hmd] at hc
    have hcast : ((d - 1 : ℕ) : R) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    exact mul_ne_zero (mem_support_iff.1 hm) hcast hc.symm
  refine ⟨hne, ?_⟩
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hne (by rw [hq, mul_zero])
  have hdeg : (pderiv i P).degreeOf i ≤ d - 1 := by
    rw [degreeOf_le_iff]
    intro n hn
    rw [mem_support_iff, coeff_pderiv] at hn
    have := monomial_le_degreeOf i (mem_support_iff.2 (left_ne_zero_of_mul hn))
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  rw [hq, degreeOf_mul_eq hP0 hq0, ← hd] at hdeg
  omega

variable {K : Type*} [Field K]

/-- In characteristic zero, an absolutely irreducible polynomial in which every variable occurs is
ABS-local; no multiaffinity is assumed (project-local: Theorem `thm:absl_of_abs`). -/
theorem absLocal_of_absIrreducible [CharZero K] {P : MvPolynomial σ K} (h : AbsIrreducible P)
    (hall : ∀ i, i ∈ P.vars) : ABSLocal P := by
  set φ := algebraMap K (AlgebraicClosure K)
  have hvars : (MvPolynomial.map φ P).vars = P.vars := vars_map_of_injective P φ.injective
  obtain ⟨i, hi⟩ := vars_nonempty_of_not_isUnit (fun h0 ↦ h.ne_zero h0) h.not_isUnit
  rw [hvars] at hi
  refine ⟨?_, fun j A hA hAP hAd ↦ ?_⟩
  · by_contra hnc
    have hconst : ∀ x, eval x P = eval x (C (eval 0 P)) := fun x ↦ by
      rw [eval_C]
      by_contra hx
      exact hnc ⟨x, 0, hx⟩
    have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    have hPC := MvPolynomial.funext hconst
    rw [hPC, vars_C] at hi
    simp at hi
  · have hPA : MvPolynomial.map φ P ∣ A := hA.dvd_symm h hAP
    exact (not_dvd_pderiv_of_charZero (hvars ▸ hall j)).2 (hPA.trans hAd)

/-- The repaired specification implies ABS-local in characteristic zero; no multiaffinity is
assumed (project-local: Theorem `thm:absl_isbhcc`). -/
theorem IsBHCCPoly.absLocal [CharZero K] {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    ABSLocal P := by
  obtain ⟨habs, A, -⟩ := h
  exact absLocal_of_absIrreducible habs fun v ↦ mem_vars_of_uniquelySolvableAt (A.solvable v)

end CharZero

/-! ## ABS-local and the essential-dimension clauses -/

section Linear

variable {σ K : Type*} [Field K]

/-- A nonconstant polynomial of total degree at most one over a field is irreducible. -/
private lemma irreducible_of_totalDegree_le_one {g : MvPolynomial σ K} (h1 : g.totalDegree ≤ 1)
    (hnc : NonConst g) : Irreducible g := by
  have hconst : ∀ {p : MvPolynomial σ K}, p.totalDegree = 0 → p ≠ 0 → IsUnit p := by
    intro p hp hp0
    rw [totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp] at hp0 ⊢
    exact (Ne.isUnit fun h0 ↦ hp0 (by rw [h0, C_0])).map C
  refine ⟨hnc.not_isUnit, fun B C hBC ↦ ?_⟩
  have h0 := hnc.ne_zero
  have hB0 : B ≠ 0 := left_ne_zero_of_mul (hBC ▸ h0)
  have hC0 : C ≠ 0 := right_ne_zero_of_mul (hBC ▸ h0)
  have hdeg := totalDegree_mul_of_isDomain hB0 hC0
  rw [← hBC] at hdeg
  rcases Nat.eq_zero_or_pos B.totalDegree with hB | hB
  · exact Or.inl (hconst hB hB0)
  · exact Or.inr (hconst (by omega) hC0)

private lemma totalDegree_sum_C_mul_X_le [Fintype σ] (c : σ → K) :
    (∑ v, C (c v) * X v : MvPolynomial σ K).totalDegree ≤ 1 :=
  (totalDegree_finsetSum _ _).trans <| Finset.sup_le fun v _ ↦
    (totalDegree_mul _ _).trans (by simp)

/-- The linear rank-one control with nonzero weights is ABS-local (project-local: Theorem
`thm:absl_not_e1`); by `not_e1Edge_linearRankOne` it fails E1-edge. -/
theorem absLocal_linearRankOnePoly (w : Fin 4 → Bool → K) (hw : ∀ i b, w i b ≠ 0) :
    ABSLocal (linearRankOnePoly w) := by
  classical
  have hdeg : (linearRankOnePoly w).totalDegree ≤ 1 := totalDegree_sum_C_mul_X_le _
  have hma : ∀ v, (linearRankOnePoly w).degreeOf v ≤ 1 := fun v ↦
    (degreeOf_le_totalDegree _ v).trans hdeg
  have hcw : ∀ v : Vertex 4, ∏ i, w i (v i) ≠ 0 := fun v ↦
    Finset.prod_ne_zero_iff.2 fun i _ ↦ hw i (v i)
  have hcoeff : ∀ v : Vertex 4, (linearRankOnePoly w).coeff (Finsupp.single v 1) ≠ 0 := by
    intro v
    rw [linearRankOnePoly, coeff_sum]
    simp only [coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hcw v
  have hall : ∀ v, v ∈ (linearRankOnePoly w).vars := fun v ↦
    (mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 (hcoeff v), by simp⟩
  have hnc : NonConst (linearRankOnePoly w) := by
    refine ⟨Pi.single (fun _ ↦ false) 1, 0, ?_⟩
    simpa [linearRankOnePoly, Pi.single_apply] using hcw (fun _ ↦ false)
  rw [absLocal_iff_of_multiaffine hma, absIrreducible_iff_irreducible_of_multiaffine hma]
  exact ⟨irreducible_of_totalDegree_le_one hdeg hnc, hall⟩

/-- Over every field, ABS-local does not imply E1-edge (project-local: Theorem `thm:absl_not_e1`;
witness the linear rank-one control with `w ≡ 1`). -/
theorem exists_absLocal_not_e1Edge :
    ∃ P : MvPolynomial (Vertex 4) K, ABSLocal P ∧ ¬ E1Edge (polyFn P) :=
  ⟨linearRankOnePoly fun _ _ ↦ 1, absLocal_linearRankOnePoly _ fun _ _ ↦ one_ne_zero,
    fun h ↦ not_e1Edge_linearRankOne _ (polyFn_linearRankOnePoly (K := K) _ ▸ h)⟩

end Linear

/-! ## The converse fails: a product of two full factors -/

section SumProd

variable {K : Type*} [Field K]

/-- ABS's own example `F = AB` with both factors depending on all variables:
`A = ∑_v X_v`, `B = A + X_{v₀}`, `sumProd v₀ = A · B` (project-local, `thm:absl_product`). -/
noncomputable def sumProd (v₀ : Vertex 4) : MvPolynomial (Vertex 4) K :=
  (∑ v, X v) * (∑ v, X v + X v₀)

private lemma pderiv_sumX {L : Type*} [Field L] (i : Vertex 4) :
    pderiv i (∑ v, X v : MvPolynomial (Vertex 4) L) = 1 := by
  classical
  rw [map_sum]
  simp [pderiv_X, Pi.single_apply]

private lemma totalDegree_sumX_le {L : Type*} [Field L] :
    (∑ v, X v : MvPolynomial (Vertex 4) L).totalDegree ≤ 1 :=
  (totalDegree_finsetSum _ _).trans <| Finset.sup_le fun v _ ↦ (totalDegree_X v).le

/-- The vertex opposite to `v₀` (differs from `v₀`). -/
private lemma opp_ne (v₀ : Vertex 4) : (fun j ↦ !v₀ j) ≠ v₀ := by
  intro h
  have := congrFun h 0
  cases hv : v₀ 0 <;> simp [hv] at this

/-- The core of `thm:absl_product` over any field with `2 ≠ 0`: no irreducible factor of `A · B`
divides `∂_i(A · B)`. -/
private lemma sumProd_core {L : Type*} [Field L] (h2 : (2 : L) ≠ 0) (v₀ i : Vertex 4)
    (D : MvPolynomial (Vertex 4) L) (hD : Irreducible D)
    (hDAB : D ∣ (∑ v, X v) * (∑ v, X v + X v₀)) :
    ¬ D ∣ pderiv i ((∑ v, X v) * (∑ v, X v + X v₀)) := by
  classical
  set A : MvPolynomial (Vertex 4) L := ∑ v, X v with hAdef
  set B : MvPolynomial (Vertex 4) L := A + X v₀ with hBdef
  set u : Vertex 4 := fun j ↦ !v₀ j
  have hu : u ≠ v₀ := opp_ne v₀
  have hnA : NonConst A := ⟨Pi.single v₀ 1, 0, by simp [hAdef]⟩
  have hnB : NonConst B := ⟨Pi.single u 1, 0, by
    simp [hBdef, hAdef, Pi.single_apply, hu.symm]⟩
  have hdA : A.totalDegree ≤ 1 := totalDegree_sumX_le
  have hdB : B.totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le hdA (totalDegree_X v₀).le)
  have hA := irreducible_of_totalDegree_le_one hdA hnA
  have hB := irreducible_of_totalDegree_le_one hdB hnB
  have hpA : pderiv i A = 1 := pderiv_sumX i
  have hpB : IsUnit (pderiv i B) := by
    rw [hBdef, map_add, hpA]
    by_cases h : v₀ = i
    · subst h
      rw [pderiv_X_self, ← C_1, ← map_add]
      exact (Ne.isUnit (by norm_num [h2] : (1 + 1 : L) ≠ 0)).map C
    · rw [pderiv_X_of_ne h, add_zero]
      exact isUnit_one
  have hpAB : pderiv i (A * B) = B + A * pderiv i B := by
    rw [pderiv_mul, hpA, one_mul]
  rw [hpAB]
  rcases hD.prime.dvd_or_dvd hDAB with hDA | hDB
  · have hAD : A ∣ D := hD.dvd_symm hA hDA
    intro hd
    have hAB : A ∣ B := (dvd_add_left (dvd_mul_right A _)).1 (hAD.trans hd)
    have hAX : A ∣ X v₀ := (dvd_add_right (dvd_refl A)).1 hAB
    obtain ⟨q, hq⟩ := hAX
    have := congrArg (eval (Pi.single v₀ 1 - Pi.single u 1)) hq
    simp [hAdef, Finset.sum_sub_distrib, hu.symm] at this
  · have hBD : B ∣ D := hD.dvd_symm hB hDB
    intro hd
    have hBA : B ∣ A := hpB.dvd_mul_right.1 ((dvd_add_right (dvd_refl B)).1 (hBD.trans hd))
    obtain ⟨q, hq⟩ := hBA
    have := congrArg (eval (Pi.single v₀ 1 + Pi.single u (-2))) hq
    simp [hAdef, hBdef, Finset.sum_add_distrib, hu.symm] at this
    norm_num at this

/-- ABS's product example is ABS-local in characteristic zero (project-local:
Theorem `thm:absl_product`). -/
theorem absLocal_sumProd [CharZero K] (v₀ : Vertex 4) : ABSLocal (sumProd (K := K) v₀) := by
  refine ⟨⟨Pi.single v₀ 1, 0, ?_⟩, fun i D hD hDP ↦ ?_⟩
  · simp [sumProd]
  · have hmap : MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (sumProd v₀) =
        (∑ v, X v) * (∑ v, X v + X v₀) := by
      simp [sumProd]
    rw [hmap] at hDP ⊢
    exact sumProd_core two_ne_zero v₀ i D hD hDP

/-- ABS's product example is not absolutely irreducible (project-local: Theorem `thm:absl_product`);
with `absLocal_sumProd`, ABS-local does not imply absolute irreducibility. -/
theorem not_absIrreducible_sumProd [CharZero K] (v₀ : Vertex 4) :
    ¬ AbsIrreducible (sumProd (K := K) v₀) := by
  refine not_absIrreducible_mul ⟨Pi.single v₀ 1, 0, by simp⟩ ⟨Pi.single v₀ 1, 0, ?_⟩
  simp

end SumProd

/-! ## The facet-lift regression against the unrepaired predicates -/

section FacetLift

variable {K : Type*} [Field K]

/-- The embedding of the `3`-cube as the facet `x₃ = b` of the `4`-cube. -/
private abbrev facetEmb (b : Bool) : Vertex 3 → Vertex 4 := fun w ↦ Fin.insertNth 3 b w

private lemma facetEmb_injective (b : Bool) : Function.Injective (facetEmb b) := by
  intro w w' h
  funext j
  simpa using congrFun h ((3 : Fin 4).succAbove j)

/-- Every variable of the facet copy `rename (facetEmb b) F` lies on the facet `x₃ = b`. -/
private lemma apply_three_of_mem_vars_rename {R : Type*} [CommSemiring R] {b : Bool}
    {F : MvPolynomial (Vertex 3) R} {v : Vertex 4} (hv : v ∈ (rename (facetEmb b) F).vars) :
    v 3 = b := by
  classical
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ F hv)
  simp [facetEmb]

private lemma notMem_vars_rename {R : Type*} [CommSemiring R] {b : Bool}
    {F : MvPolynomial (Vertex 3) R} {v : Vertex 4} (hv : v 3 ≠ b) :
    v ∉ (rename (facetEmb b) F).vars := fun h ↦ hv (apply_three_of_mem_vars_rename h)

/-- The facet lift with nonconstant lower factor is not ABS-local (any `G`): ABS's own exclusion of
`F = AB` with a factor not depending on some variable (project-local: Theorem `thm:absl_facet`;
the blueprint also assumes `G` nonconstant, which is not needed). -/
theorem not_absLocal_facetLift {F : MvPolynomial (Vertex 3) K} (hF : NonConst F)
    (G : MvPolynomial (Vertex 3) K) : ¬ ABSLocal (facetLift F G) := by
  rintro ⟨-, habs⟩
  set φ := algebraMap K (AlgebraicClosure K)
  set F' := MvPolynomial.map φ (rename (facetEmb false) F)
  set G' := MvPolynomial.map φ (rename (facetEmb true) G)
  have hF' : NonConst F' := (hF.rename (facetEmb_injective false)).map
  obtain ⟨A, hA, hAF⟩ := WfDvdMonoid.exists_irreducible_factor hF'.not_isUnit hF'.ne_zero
  have hmap : MvPolynomial.map φ (facetLift F G) = F' * G' := by
    simp only [facetLift, map_mul, F', G']
  set u : Vertex 4 := fun _ ↦ true
  have hu : u ∉ F'.vars := fun h ↦ notMem_vars_rename (b := false) (F := F) (v := u)
    (by simp [u]) (vars_map _ φ h)
  refine habs u A hA (by rw [hmap]; exact hAF.mul_right _) ?_
  rw [hmap, pderiv_mul_of_notMem_vars hu]
  exact hAF.mul_right _

/-- If the equation `Q = 0` holds for every value at `v`, it is not uniquely solvable there. -/
private lemma not_existsUnique_of_forall {Q : K → Prop} (h : ∀ y, Q y) : ¬ ∃! y, Q y := by
  rintro ⟨y, -, hy⟩
  have := hy (y + 1) (h _)
  simp at this

/-- For any admissible data of a facet lift, the domain misses the solution locus (project-local:
Theorem `thm:absl_facet_domain`; any field, any `F`, `G`). -/
theorem facetLift_solLocus_inter_domain_eq_empty (F G : MvPolynomial (Vertex 3) K)
    (A : AdmissibleData (polyFn (facetLift F G))) :
    SolLocus (polyFn (facetLift F G)) 1 false ∩ A.Domain = ∅ := by
  classical
  refine Set.eq_empty_of_forall_notMem fun f ⟨hZ, hD⟩ ↦ ?_
  rw [solLocus_one] at hZ
  change eval f (facetLift F G) = 0 at hZ
  have hsolve : ∀ v, ¬ ∀ y, polyFn (facetLift F G) (Function.update f v y) = 0 :=
    fun v h ↦ not_existsUnique_of_forall h ((A.solvable v).2.2 f (hD v))
  simp only [facetLift, map_mul, mul_eq_zero] at hZ
  rcases hZ with hZ | hZ
  · refine hsolve (fun _ ↦ true) fun y ↦ ?_
    change eval _ (facetLift F G) = 0
    rw [facetLift, map_mul, eval_update_of_notMem_vars
      (notMem_vars_rename (b := false) (by simp)), hZ, zero_mul]
  · refine hsolve (fun _ ↦ false) fun y ↦ ?_
    change eval _ (facetLift F G) = 0
    rw [facetLift, map_mul, eval_update_of_notMem_vars (g := rename (facetEmb true) G)
      (notMem_vars_rename (b := true) (by simp)) f y, hZ, mul_zero]

/-- No admissible data of a facet lift has a domain generic in the solution locus (project-local:
Theorem `thm:absl_facet_domain`). -/
theorem not_genericIn_facetLift (F G : MvPolynomial (Vertex 3) K)
    (A : AdmissibleData (polyFn (facetLift F G))) :
    ¬ GenericIn A.Domain (SolLocus (polyFn (facetLift F G)) 1 false) :=
  not_genericIn_of_disjoint (facetLift_solLocus_inter_domain_eq_empty F G A)

private lemma degreeOf_eq_zero_of_notMem_vars {R σ : Type*} [CommSemiring R]
    {g : MvPolynomial σ R} {i : σ} (h : i ∉ g.vars) : g.degreeOf i = 0 := by
  by_contra h'
  exact h (mem_vars_iff_degreeOf_ne_zero.2 h')

private lemma rename_multiaffine {R : Type*} [CommSemiring R] {b : Bool}
    {F : MvPolynomial (Vertex 3) R} (hF : ∀ w, F.degreeOf w ≤ 1) (v : Vertex 4) :
    (rename (facetEmb b) F).degreeOf v ≤ 1 := by
  classical
  by_cases hv : v ∈ (rename (facetEmb b) F).vars
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ F hv)
    rw [degreeOf_rename_of_injective (facetEmb_injective b)]
    exact hF w
  · rw [degreeOf_eq_zero_of_notMem_vars hv]
    exact zero_le_one

/-- The facet lift of two multiaffine polynomials is multiaffine (the two facet copies have
disjoint variables). -/
theorem facetLift_multiaffine {F G : MvPolynomial (Vertex 3) K} (hF : ∀ w, F.degreeOf w ≤ 1)
    (hG : ∀ w, G.degreeOf w ≤ 1) (v : Vertex 4) : (facetLift F G).degreeOf v ≤ 1 := by
  refine (degreeOf_mul_le v _ _).trans ?_
  cases hv : v 3
  · rw [degreeOf_eq_zero_of_notMem_vars (notMem_vars_rename (b := true) (by simp [hv])),
      add_zero]
    exact rename_multiaffine hF v
  · rw [degreeOf_eq_zero_of_notMem_vars (notMem_vars_rename (b := false) (by simp [hv])),
      zero_add]
    exact rename_multiaffine hG v

private lemma mem_vars_rename_facet {R : Type*} [CommSemiring R] {b : Bool}
    {F : MvPolynomial (Vertex 3) R} (hF : ∀ w, w ∈ F.vars) {v : Vertex 4} (hv : v 3 = b) :
    (rename (facetEmb b) F).degreeOf v ≠ 0 := by
  have hv' : facetEmb b (Fin.removeNth 3 v) = v := by
    rw [← hv]
    exact Fin.insertNth_self_removeNth 3 v
  rw [← hv', degreeOf_rename_of_injective (facetEmb_injective b)]
  exact mem_vars_iff_degreeOf_ne_zero.1 (hF _)

/-- Every vertex occurs in the facet lift of two polynomials in which every vertex occurs. -/
theorem facetLift_mem_vars {F G : MvPolynomial (Vertex 3) K} (hF : ∀ w, w ∈ F.vars)
    (hG : ∀ w, w ∈ G.vars) (v : Vertex 4) : v ∈ (facetLift F G).vars := by
  have hne : ∀ {b : Bool} {H : MvPolynomial (Vertex 3) K}, (∀ w, w ∈ H.vars) →
      rename (facetEmb b) H ≠ 0 := by
    intro b H hH h0
    have h1 : H = 0 := rename_injective _ (facetEmb_injective b) (by rw [h0, map_zero])
    have := hH (fun _ ↦ false)
    simp [h1] at this
  rw [mem_vars_iff_degreeOf_ne_zero]
  unfold facetLift
  rw [degreeOf_mul_eq (hne hF) (hne hG)]
  cases hv : v 3
  · have := mem_vars_rename_facet hF hv
    omega
  · have := mem_vars_rename_facet hG hv
    omega

open MultiplicativeMixedDifference in
private lemma eval_sbkpPoly (x : Vertex 3 → K) :
    eval x (sbkpPoly (K := K)) = CubeType.SchwarzianBKP.S8 (x (enc3 0)) (x (enc3 1))
      (x (enc3 2)) (x (enc3 3)) (x (enc3 4)) (x (enc3 5)) (x (enc3 6)) (x (enc3 7)) := by
  simp [sbkpPoly, CubeType.SchwarzianBKP.S8]

open MultiplicativeMixedDifference in
private lemma enc3_surjective : ∀ w : Vertex 3, ∃ k, enc3 k = w := by decide

open MultiplicativeMixedDifference in
/-- The Schwarzian BKP polynomial is multiaffine (project-local: Theorem `thm:absl_sbkp_gap`). -/
theorem sbkpPoly_multiaffine (w : Vertex 3) : (sbkpPoly (K := K)).degreeOf w ≤ 1 := by
  classical
  set m : Fin 8 → Fin 8 → ℕ := fun a b ↦
    max (if w = enc3 a then 1 else 0) (if w = enc3 b then 1 else 0)
  have hXX : ∀ a b : Fin 8,
      (X (enc3 a) - X (enc3 b) : MvPolynomial (Vertex 3) K).degreeOf w ≤ m a b := fun a b ↦
    (degreeOf_sub_le w _ _).trans (by rw [degreeOf_X, degreeOf_X])
  have hprod : ∀ a b c d e f g h : Fin 8,
      ((X (enc3 a) - X (enc3 b)) * (X (enc3 c) - X (enc3 d)) * (X (enc3 e) - X (enc3 f)) *
        (X (enc3 g) - X (enc3 h)) : MvPolynomial (Vertex 3) K).degreeOf w ≤
        m a b + m c d + m e f + m g h := by
    intro a b c d e f g h
    have h1 := degreeOf_mul_le w ((X (enc3 a) - X (enc3 b)) * (X (enc3 c) - X (enc3 d)) *
      (X (enc3 e) - X (enc3 f)) : MvPolynomial (Vertex 3) K) (X (enc3 g) - X (enc3 h))
    have h2 := degreeOf_mul_le w ((X (enc3 a) - X (enc3 b)) * (X (enc3 c) - X (enc3 d)) :
      MvPolynomial (Vertex 3) K) (X (enc3 e) - X (enc3 f))
    have h3 := degreeOf_mul_le w (X (enc3 a) - X (enc3 b) : MvPolynomial (Vertex 3) K)
      (X (enc3 c) - X (enc3 d))
    have := hXX a b
    have := hXX c d
    have := hXX e f
    have := hXX g h
    omega
  have hbound : (sbkpPoly (K := K)).degreeOf w ≤
      max (m 1 3 + m 2 7 + m 5 4 + m 6 0) (m 0 5 + m 4 6 + m 3 2 + m 7 1) :=
    (degreeOf_sub_le w _ _).trans (max_le_max (hprod _ _ _ _ _ _ _ _) (hprod _ _ _ _ _ _ _ _))
  refine hbound.trans ?_
  obtain ⟨k, rfl⟩ := enc3_surjective w
  fin_cases k <;> decide

/-- A variable occurs if changing its value alone changes the value of the polynomial. -/
private lemma mem_vars_of_eval_ne {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    {g : MvPolynomial σ R} {i : σ} (x y : σ → R) (hxy : ∀ j, j ≠ i → x j = y j)
    (hne : eval x g ≠ eval y g) : i ∈ g.vars := by
  by_contra hi
  have hx : x = Function.update y i (x i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj, hxy j hj]
  rw [hx, eval_update_of_notMem_vars hi] at hne
  exact hne rfl

open MultiplicativeMixedDifference in
/-- The index of a vertex of the `3`-cube in the order `enc3`. -/
private def idx3 (w : Vertex 3) : Fin 8 :=
  ((List.finRange 8).find? fun k ↦ enc3 k = w).getD 0

open MultiplicativeMixedDifference in
private lemma enc3_idx3 : ∀ w : Vertex 3, enc3 (idx3 w) = w := by decide

open MultiplicativeMixedDifference in
private lemma idx3_enc3 : ∀ k : Fin 8, idx3 (enc3 k) = k := by decide

open MultiplicativeMixedDifference in
/-- Every vertex of the `3`-cube occurs in the Schwarzian BKP polynomial (project-local: Theorem
`thm:absl_sbkp_gap`). -/
theorem sbkpPoly_mem_vars (w : Vertex 3) : w ∈ (sbkpPoly (K := K)).vars := by
  classical
  obtain ⟨k, rfl⟩ := enc3_surjective w
  have key : ∀ a : Fin 8 → K, ∀ k : Fin 8,
      CubeType.SchwarzianBKP.S8 (Function.update a k 1 0) (Function.update a k 1 1)
        (Function.update a k 1 2) (Function.update a k 1 3) (Function.update a k 1 4)
        (Function.update a k 1 5) (Function.update a k 1 6) (Function.update a k 1 7) ≠
      CubeType.SchwarzianBKP.S8 (Function.update a k 0 0) (Function.update a k 0 1)
        (Function.update a k 0 2) (Function.update a k 0 3) (Function.update a k 0 4)
        (Function.update a k 0 5) (Function.update a k 0 6) (Function.update a k 0 7) →
      enc3 k ∈ (sbkpPoly (K := K)).vars := by
    intro a k h
    refine mem_vars_of_eval_ne (Function.update a k 1 ∘ idx3) (Function.update a k 0 ∘ idx3)
      (fun j hj ↦ ?_) ?_
    · have hjk : idx3 j ≠ k := fun h ↦ hj (by rw [← h, enc3_idx3])
      simp [Function.update_of_ne hjk]
    · rw [eval_sbkpPoly, eval_sbkpPoly]
      simpa only [Function.comp_apply, idx3_enc3] using h
  fin_cases k
  · refine key ![1, 1, 1, 0, 0, 1, 0, 0] 0 ?_
    simp [CubeType.SchwarzianBKP.S8]
  · refine key ![1, 1, 1, 0, 0, 1, 0, 0] 1 ?_
    simp [CubeType.SchwarzianBKP.S8]
  · refine key ![1, 1, 1, 0, 0, 1, 0, 0] 2 ?_
    simp [CubeType.SchwarzianBKP.S8]
  · refine key ![1, 0, 1, 1, 0, 1, 0, 0] 3 ?_
    simp [CubeType.SchwarzianBKP.S8]
  · refine key ![0, 1, 0, 0, 1, 0, 1, 1] 4 ?_
    simp [CubeType.SchwarzianBKP.S8]
  · refine key ![0, 1, 0, 0, 0, 1, 1, 1] 5 ?_
    simp [CubeType.SchwarzianBKP.S8]
  · refine key ![0, 0, 1, 1, 0, 1, 1, 0] 6 ?_
    simp [CubeType.SchwarzianBKP.S8]
  · refine key ![1, 1, 0, 0, 0, 1, 0, 1] 7 ?_
    simp [CubeType.SchwarzianBKP.S8]

/-- The unrepaired gap for the lifted Schwarzian BKP equation `Q = facetLift sbkp sbkp`, over any
field (project-local: Theorem `thm:absl_sbkp_gap`): `Q̂` has admissible data (the unrepaired
admissibility clause holds), no admissible data has a domain generic in the solution locus, and
`Q` is not ABS-local. This does not prove that the lift passes Consistent5 or E1-edge; those
unrepaired clauses stay open. The blueprint assumes `K` infinite; that is not needed. -/
theorem sbkpLift_unrepaired_gap :
    Nonempty (AdmissibleData (polyFn (facetLift (sbkpPoly (K := K)) sbkpPoly))) ∧
      (∀ A : AdmissibleData (polyFn (facetLift (sbkpPoly (K := K)) sbkpPoly)),
        ¬ GenericIn A.Domain (SolLocus (polyFn (facetLift (sbkpPoly (K := K)) sbkpPoly)) 1 false)) ∧
      ¬ ABSLocal (facetLift (sbkpPoly (K := K)) sbkpPoly) :=
  ⟨⟨admissibleData_of_multiaffine (facetLift_multiaffine sbkpPoly_multiaffine sbkpPoly_multiaffine)
      (facetLift_mem_vars sbkpPoly_mem_vars sbkpPoly_mem_vars)⟩,
    not_genericIn_facetLift _ _, not_absLocal_facetLift sbkpPoly_nonConst _⟩

end FacetLift

/-! ## The geometric reading -/

section Geometric

variable {σ K : Type*} [Field K]

/-- Over an algebraically closed field with finitely many variables, an irreducible `A` divides `g`
iff `g` vanishes on the zero set of `A` (Hilbert's Nullstellensatz; `(A)` is prime). -/
private lemma dvd_iff_forall_eval_eq_zero {L : Type*} [Field L] [IsAlgClosed L] [Finite σ]
    {A : MvPolynomial σ L} (hA : Irreducible A) (g : MvPolynomial σ L) :
    A ∣ g ↔ ∀ f : σ → L, eval f A = 0 → eval f g = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ f hf
    rw [map_mul, hf, zero_mul]
  · intro h
    have hprime : (Ideal.span {A}).IsPrime := (Ideal.span_singleton_prime hA.ne_zero).2 hA.prime
    have hg : g ∈ vanishingIdeal L (zeroLocus L (Ideal.span {A})) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      have hxA := (mem_zeroLocus_iff.1 hx) A (Ideal.subset_span rfl)
      exact h x hxA
    rw [vanishingIdeal_zeroLocus_eq_radical, hprime.radical, Ideal.mem_span_singleton] at hg
    exact hg

/-- Geometric reading of ABS-local (project-local: Theorem `thm:absl_geom`): for finitely many
variables and nonconstant `P`, `P` is ABS-local iff on the zero set of every irreducible factor
`A` of `P` over `AlgebraicClosure K` each partial derivative `∂_i P` is somewhere nonzero. -/
theorem absLocal_iff_exists_point [Finite σ] {P : MvPolynomial σ K} (hP : NonConst P) :
    ABSLocal P ↔ ∀ i : σ, ∀ A : MvPolynomial σ (AlgebraicClosure K), Irreducible A →
      A ∣ MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P →
        ∃ f : σ → AlgebraicClosure K, eval f A = 0 ∧
          eval f (pderiv i (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P)) ≠ 0 := by
  unfold ABSLocal
  simp only [hP, true_and]
  refine forall_congr' fun i ↦ forall_congr' fun A ↦ forall_congr' fun hA ↦
    forall_congr' fun _ ↦ ?_
  rw [dvd_iff_forall_eval_eq_zero hA]
  push Not
  rfl

end Geometric

end IntegrableSystems.BHCC
