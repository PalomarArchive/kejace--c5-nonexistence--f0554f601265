module

public import IntegrableSystems.BHCC.ABSLocal
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Generic unique solvability forces multiaffinity

Infrastructure for the finite autonomous scalar BHCC programme over algebraically closed
characteristic-zero fields. The original unique-solvability predicate is retained.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GenericUniqueSolvability

open MvPolynomial

variable {K : Type*} [Field K]

/-- A univariate polynomial with only one possible root, which is simple, has degree at most
one over an algebraically closed field. -/
theorem natDegree_le_one_of_unique_simple_root [IsAlgClosed K] {p : Polynomial K} {x : K}
    (hu : ∀ y, p.eval y = 0 → y = x) (hd : p.derivative.eval x ≠ 0) :
    p.natDegree ≤ 1 := by
  classical
  have hp : p ≠ 0 := fun h ↦ hd (by simp [h])
  have hm : p.rootMultiplicity x ≤ 1 :=
    le_of_not_gt fun h ↦ hd ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).mp h).2
  have hr : p.roots.count x = p.roots.card := Multiset.count_eq_card.mpr
    fun y hy ↦ (hu y ((Polynomial.mem_roots hp).mp hy)).symm
  simp only [Polynomial.count_roots, IsAlgClosed.card_roots_eq_natDegree] at hr
  exact hr ▸ hm

/-- An irreducible hypersurface meets every principal open whose defining polynomial is
not divisible by the hypersurface equation. -/
theorem exists_zero_avoiding [IsAlgClosed K] {σ : Type*} [Finite σ] {P G : MvPolynomial σ K}
    (hP : Irreducible P) (hG : ¬ P ∣ G) :
    ∃ f : σ → K, eval f P = 0 ∧ eval f G ≠ 0 := by
  by_contra! h
  have hprime : (Ideal.span {P}).IsPrime := (Ideal.span_singleton_prime hP.ne_zero).2 hP.prime
  have hmem : G ∈ vanishingIdeal K (zeroLocus K (Ideal.span {P})) :=
    mem_vanishingIdeal_iff.mpr fun f hf ↦
      h f ((mem_zeroLocus_iff.mp hf) P (Ideal.subset_span rfl))
  exact hG (by simpa only [vanishingIdeal_zeroLocus_eq_radical, hprime.radical,
    Ideal.mem_span_singleton] using hmem)

/-- Separating one variable commutes with differentiating in that variable. -/
theorem optionEquivLeft_pderiv {σ : Type*} (P : MvPolynomial (Option σ) K) :
    optionEquivLeft K σ (pderiv none P) = (optionEquivLeft K σ P).derivative := by
  induction P using MvPolynomial.induction_on
  case mul_X p v ih =>
    cases v <;> simp [Polynomial.derivative_mul, ih, mul_comm]
  all_goals simp_all

/-- A polynomial involving the distinguished variable cannot divide a nonzero polynomial
in the remaining variables. -/
theorem not_dvd_rename_some {σ : Type*} {P : MvPolynomial (Option σ) K}
    (hP : P ≠ 0) (hv : none ∈ P.vars) {G : MvPolynomial σ K} (hG : G ≠ 0) :
    ¬ P ∣ rename some G := by
  classical
  have hG' : rename (some : σ → Option σ) G ≠ 0 :=
    fun h ↦ hG ((rename_eq_zero_iff_of_injective G (Option.some_injective σ)).mp h)
  have hdeg : (rename (some : σ → Option σ) G).degreeOf none = 0 :=
    not_not.mp fun h ↦
      (mem_vars_rename some G (mem_vars_iff_degreeOf_ne_zero.mpr h)).elim
        fun x hi ↦ (Option.some_ne_none x) hi.2
  rintro ⟨H, hH⟩
  have hH0 : H ≠ 0 := right_ne_zero_of_mul (hH ▸ hG')
  rw [hH, degreeOf_mul_eq hP hH0] at hdeg
  exact (mem_vars_iff_degreeOf_ne_zero.mp hv) (Nat.eq_zero_of_add_eq_zero_right hdeg)

/-- Generic unique solvability in the distinguished variable forces degree at most one.
The open witness is a polynomial only in the other variables. -/
theorem degreeOf_none_le_one [IsAlgClosed K] [CharZero K] {σ : Type*} [Finite σ]
    {P : MvPolynomial (Option σ) K} (hP : Irreducible P) (hv : none ∈ P.vars)
    {g : MvPolynomial σ K} (hg : g ≠ 0)
    (hu : ∀ s : σ → K, eval s g ≠ 0 →
      ∃! x : K, eval (fun v ↦ v.elim x s) P = 0) : P.degreeOf none ≤ 1 := by
  classical
  let q := optionEquivLeft K σ P
  have hq : q ≠ 0 := fun h ↦ hP.ne_zero ((optionEquivLeft K σ).injective
    (h.trans (map_zero (optionEquivLeft K σ)).symm))
  have hnd : ¬ P ∣ rename some g * rename some q.leadingCoeff * pderiv none P :=
    hP.prime.not_dvd_mul
      (hP.prime.not_dvd_mul (not_dvd_rename_some hP.ne_zero hv hg)
        (not_dvd_rename_some hP.ne_zero hv (Polynomial.leadingCoeff_ne_zero.mpr hq)))
      (not_dvd_pderiv_of_charZero hv).2
  obtain ⟨f, hfP, hf⟩ := exists_zero_avoiding hP hnd
  simp only [map_mul, eval_rename, mul_ne_zero_iff] at hf
  have heta : (fun v : Option σ ↦ v.elim (f none) (f ∘ some)) = f :=
    funext fun v ↦ Option.casesOn v rfl (fun _ ↦ rfl)
  have hd : (q.map (eval (f ∘ some))).derivative.eval (f none) ≠ 0 := by
    simpa only [q, Polynomial.derivative_map, ← optionEquivLeft_pderiv,
      ← optionEquivLeft_elim_eval, heta] using hf.2
  have huniq : ∀ y, (q.map (eval (f ∘ some))).eval y = 0 → y = f none :=
    fun y hy ↦ (hu (f ∘ some) hf.1.1).unique
      ((optionEquivLeft_elim_eval (R := K) (S₁ := σ) (f ∘ some) y P).trans hy)
      (heta ▸ hfP)
  simpa only [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hf.1.2,
    q, natDegree_optionEquivLeft] using natDegree_le_one_of_unique_simple_root huniq hd

/-- Evaluation after isolating one coordinate is evaluation with that coordinate updated. -/
theorem eval_rename_optionSubtypeNe {σ : Type*} [DecidableEq σ]
    (i : σ) (P : MvPolynomial σ K) (f : σ → K) (y : K) :
    eval (fun v : Option {j // j ≠ i} ↦ v.elim y (fun j ↦ f j.val))
      (rename (Equiv.optionSubtypeNe i).symm P) = eval (Function.update f i y) P := by
  rw [eval_rename]
  apply congrArg (fun h : σ → K ↦ eval h P)
  funext j
  by_cases hj : j = i <;> simp [Equiv.optionSubtypeNe_symm_apply, hj]

/-- The constant coefficient after separating one variable evaluates by setting that variable
to zero. -/
theorem eval_option_coeff_zero {σ : Type*} (G : MvPolynomial (Option σ) K) (s : σ → K) :
    eval s ((optionEquivLeft K σ G).coeff 0) = eval (fun v ↦ v.elim 0 s) G := by
  simpa only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] using
    (optionEquivLeft_elim_eval (R := K) (S₁ := σ) s 0 G).symm

/-- A multiaffine polynomial has total degree at most its number of variables. -/
theorem totalDegree_le_card_of_multiaffine {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ K} (hma : ∀ i, P.degreeOf i ≤ 1) :
    P.totalDegree ≤ Fintype.card σ := by
  classical
  exact Finset.sup_le fun m hm ↦
    (Finset.sum_le_sum fun i _ ↦ (monomial_le_degreeOf i hm).trans (hma i)).trans
      (by simpa using Finset.card_le_univ m.support)

/-- The original generic unique-solvability predicate forces degree at most one at its vertex
for an irreducible polynomial over an algebraically closed characteristic-zero field. -/
theorem degreeOf_le_one_of_uniquelySolvableAt [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : Irreducible P) {v : Cube.Vertex 4}
    {g : MvPolynomial (Cube.Vertex 4) K} (h : UniquelySolvableAt (polyFn P) v g) :
    P.degreeOf v ≤ 1 := by
  classical
  let e := Equiv.optionSubtypeNe v
  let Q := rename e.symm P
  let g₀ := (optionEquivLeft K {w // w ≠ v} (rename e.symm g)).coeff 0
  have hg_eval (f : Cube.Vertex 4 → K) : eval (fun w : {w // w ≠ v} ↦ f w.val) g₀ =
      eval f g :=
    ((eval_option_coeff_zero (rename e.symm g) (fun w ↦ f w.val)).trans
      (eval_rename_optionSubtypeNe v g f 0)).trans (h.1 f 0)
  have hg₀ : g₀ ≠ 0 := fun hz ↦ h.2.1.elim fun f hf ↦
    hf (by simpa only [hz, map_zero] using (hg_eval f).symm)
  have hQ : Irreducible Q := hP.map (renameEquiv K e.symm).toMulEquiv
  have hdegree : Q.degreeOf none = P.degreeOf v := by
    simpa [Q, e, Equiv.optionSubtypeNe_symm_apply] using
      (degreeOf_rename_of_injective (p := P) e.symm.injective v)
  have hvar : none ∈ Q.vars := mem_vars_iff_degreeOf_ne_zero.mpr
    (hdegree ▸ mem_vars_iff_degreeOf_ne_zero.mp (mem_vars_of_uniquelySolvableAt h))
  suffices hu : ∀ s : {w // w ≠ v} → K, eval s g₀ ≠ 0 →
      ∃! x : K, eval (fun w ↦ w.elim x s) Q = 0 from
    hdegree ▸ degreeOf_none_le_one hQ hvar hg₀ hu
  intro s hs
  let f : Cube.Vertex 4 → K := fun w ↦ (e.symm w).elim 0 s
  have hfs : (fun w : {w // w ≠ v} ↦ f w.val) = s :=
    funext fun w ↦ by simp [f, e, Equiv.optionSubtypeNe_symm_apply, w.property]
  have hfg : eval f g ≠ 0 := by simpa only [← hg_eval f, hfs] using hs
  have heq (x : K) : eval (fun w ↦ w.elim x s) Q = polyFn P (Function.update f v x) := by
    simpa only [Q, e, hfs, polyFn] using eval_rename_optionSubtypeNe v P f x
  simpa only [heq] using h.2.2 f hfg

end IntegrableSystems.BHCC.GenericUniqueSolvability

namespace IntegrableSystems.BHCC

open MvPolynomial

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

omit [CharZero K] in
/-- Over an algebraically closed field, absolute irreducibility implies irreducibility over
the original coefficient field, without a degree assumption. -/
theorem irreducible_of_absIrreducible_of_isAlgClosed {σ : Type*} {P : MvPolynomial σ K}
    (h : AbsIrreducible P) : Irreducible P := by
  let e := RingEquiv.ofBijective (algebraMap K (AlgebraicClosure K))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact (MulEquiv.irreducible_iff (mapEquiv σ e)).mp h

/-- Over an algebraically closed characteristic-zero field, admissibility of an irreducible
polynomial forces multiaffinity in all sixteen vertices. -/
theorem multiaffine_of_irreducible_admissible {P : MvPolynomial (Cube.Vertex 4) K}
    (hP : Irreducible P) (A : AdmissibleData (polyFn P)) : ∀ v, P.degreeOf v ≤ 1 :=
  fun v ↦ GenericUniqueSolvability.degreeOf_le_one_of_uniquelySolvableAt hP (A.solvable v)

/-- The repaired autonomous scalar BHCC specification forces multiaffinity over every
algebraically closed characteristic-zero field; multiaffinity is a conclusion, not a premise. -/
theorem IsBHCCPoly.multiaffine {P : MvPolynomial (Cube.Vertex 4) K} (h : IsBHCCPoly P) :
    ∀ v, P.degreeOf v ≤ 1 :=
  let ⟨hirr, A, _⟩ := h
  multiaffine_of_irreducible_admissible (irreducible_of_absIrreducible_of_isAlgClosed hirr) A

/-- Every vertex occurs with degree exactly one in a repaired BHCC polynomial over an
algebraically closed characteristic-zero field. -/
theorem IsBHCCPoly.degreeOf_eq_one {P : MvPolynomial (Cube.Vertex 4) K} (h : IsBHCCPoly P)
    (v : Cube.Vertex 4) : P.degreeOf v = 1 :=
  let ⟨_, A, _⟩ := h
  Nat.le_antisymm (h.multiaffine v) (Nat.one_le_iff_ne_zero.mpr
    (mem_vars_iff_degreeOf_ne_zero.mp (mem_vars_of_uniquelySolvableAt (A.solvable v))))

/-- A polynomial satisfying the repaired autonomous scalar BHCC specification has total degree
at most sixteen over an algebraically closed characteristic-zero field. -/
theorem IsBHCCPoly.totalDegree_le_sixteen {P : MvPolynomial (Cube.Vertex 4) K}
    (h : IsBHCCPoly P) : P.totalDegree ≤ 16 := by
  simpa [Cube.Vertex] using GenericUniqueSolvability.totalDegree_le_card_of_multiaffine h.multiaffine

end IntegrableSystems.BHCC
