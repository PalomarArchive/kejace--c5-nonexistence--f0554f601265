module

public import IntegrableSystems.BHCC.GenericUniqueSolvability
public import IntegrableSystems.BHCC.EdgeControl

/-!
# Generic admissible domains for irreducible polynomial equations

Domain bridges for the finite autonomous scalar BHCC programme. The original admissible-data
and generic-in-solutions definitions are retained.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial

variable {K : Type*} [Field K]

/-- An original unique-solvability witness cannot be divisible by its equation polynomial.
The witness open contains an actual solution because it is independent of the solved vertex. -/
theorem UniquelySolvableAt.not_dvd_witness {P : MvPolynomial (Vertex 4) K} {v : Vertex 4}
    {g : MvPolynomial (Vertex 4) K} (h : UniquelySolvableAt (polyFn P) v g) : ¬ P ∣ g := by
  rintro ⟨q, hq⟩
  obtain ⟨f, hf⟩ := h.2.1
  obtain ⟨y, hy, _⟩ := h.2.2 f hf
  have hz : eval (Function.update f v y) g = 0 := by
    simp only [hq, map_mul, show eval (Function.update f v y) P = 0 from hy, zero_mul]
  exact hf ((h.1 f y).symm.trans hz)

/-- On an irreducible hypersurface over an algebraically closed field, avoiding a nondivisible
polynomial gives a domain generic in the original principal-open sense. -/
theorem genericIn_zeroLocus_of_not_dvd [IsAlgClosed K] {P G : MvPolynomial (Vertex 4) K}
    (hP : Irreducible P) (hG : ¬ P ∣ G) :
    GenericIn {f | eval f G ≠ 0} {f | eval f P = 0} := by
  refine ⟨GenericUniqueSolvability.exists_zero_avoiding hP hG, ?_⟩
  intro q hq
  have hnq : ¬ P ∣ q := fun ⟨r, hr⟩ ↦ hq.elim fun f hf ↦
    hf.2 (by simp only [hr, map_mul, show eval f P = 0 from hf.1, zero_mul])
  obtain ⟨f, hfP, hf⟩ := GenericUniqueSolvability.exists_zero_avoiding hP
    (hP.prime.not_dvd_mul hG hnq)
  exact ⟨f, ⟨hfP, left_ne_zero_of_mul (by simpa only [map_mul] using hf)⟩,
    right_ne_zero_of_mul (by simpa only [map_mul] using hf)⟩

/-- Every original admissible domain of an irreducible polynomial is generic in its solution
locus over an algebraically closed field. No multiaffinity or characteristic assumption is used. -/
theorem AdmissibleData.genericIn_domain [IsAlgClosed K] {P : MvPolynomial (Vertex 4) K}
    (A : AdmissibleData (polyFn P)) (hP : Irreducible P) :
    GenericIn A.Domain (SolLocus (polyFn P) 1 false) := by
  classical
  have hprod : ¬ P ∣ ∏ v, A.witness v := by
    exact hP.prime.not_dvd_finsetProd fun v _ ↦ (A.solvable v).not_dvd_witness
  simpa [solLocus_one, polyFn, AdmissibleData.Domain, map_prod, Finset.prod_ne_zero_iff] using
    genericIn_zeroLocus_of_not_dvd hP hprod

/-- On a multiaffine equation, any point in an original solvability witness open has nonzero
solving derivative. Thus the derivative witnesses give the largest admissible domain. -/
theorem UniquelySolvableAt.eval_pderiv_ne_zero {P : MvPolynomial (Vertex 4) K} {v : Vertex 4}
    {g : MvPolynomial (Vertex 4) K} (h : UniquelySolvableAt (polyFn P) v g)
    (hma : P.degreeOf v ≤ 1) {f : Vertex 4 → K} (hf : eval f g ≠ 0) :
    eval f (pderiv v P) ≠ 0 := by
  intro hd
  obtain ⟨y, hy, huniq⟩ := h.2.2 f hf
  have heq (z : K) : polyFn P (Function.update f v z) = polyFn P (Function.update f v y) := by
    change eval (Function.update f v z) P = eval (Function.update f v y) P
    rw [eval_update_of_degreeOf_le_one hma f z, eval_update_of_degreeOf_le_one hma f y, hd]
    simp only [mul_zero, zero_add]
  simpa using huniq (y + 1) ((heq (y + 1)).trans hy)

/-- The canonical derivative witnesses have the largest original admissible domain. -/
theorem AdmissibleData.domain_subset_canonical {P : MvPolynomial (Vertex 4) K}
    (A : AdmissibleData (polyFn P)) (hma : ∀ v, P.degreeOf v ≤ 1)
    (hall : ∀ v, v ∈ P.vars) :
    A.Domain ⊆ (admissibleData_of_multiaffine hma hall).Domain := by
  exact fun f hf v ↦ (A.solvable v).eval_pderiv_ne_zero (hma v) (hf v)

/-- An invertible fractional-linear transformation has a nonzero denominator polynomial. -/
theorem mob_denominator_ne_zero (g : GL (Fin 2) K) (v : Vertex 4) :
    (C (g 1 0) * X v + C (g 1 1) : MvPolynomial (Vertex 4) K) ≠ 0 := by
  intro h
  have hd : g 1 1 = 0 := by
    simpa using congrArg (eval (fun _ ↦ (0 : K))) h
  have hc : g 1 0 = 0 := by
    simpa [hd] using congrArg (eval (fun _ ↦ (1 : K))) h
  exact g.det_ne_zero (by simp [Matrix.det_fin_two, hc, hd])

/-- The product excluding all Möbius poles is a nonzero polynomial. -/
theorem polePoly_ne_zero (γ : MobPair K) (b : Bool) : polePoly γ b ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun v _ ↦
    mob_denominator_ne_zero (component γ (vertexParity b v))⁻¹ v

/-- Every transported original admissible domain has a point over an infinite field.
This is ambient nonemptiness, as required by `LinearOn`, not genericity in solutions. -/
theorem AdmissibleData.transDomain_nonempty [Infinite K] {Q : (Vertex 4 → K) → K}
    (A : AdmissibleData Q) (γ : MobPair K) (b : Bool) :
    (TransDomain A γ b).Nonempty := by
  classical
  have hw (v : Vertex 4) : A.witness v ≠ 0 := by
    obtain ⟨f, hf⟩ := (A.solvable v).2.1
    exact fun hz ↦ hf (by simp [hz])
  have hp : (∏ v, A.witness v) * polePoly γ⁻¹ b ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hw v) (polePoly_ne_zero γ⁻¹ b)
  have hex : ∃ u, eval u ((∏ v, A.witness v) * polePoly γ⁻¹ b) ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun u ↦ by simpa using h u)
  obtain ⟨u, hu, hpf⟩ : ∃ u, u ∈ A.Domain ∧ LocalPoleFree γ⁻¹ b u := by
    simpa [AdmissibleData.Domain, map_mul, mul_ne_zero_iff, map_prod,
      Finset.prod_ne_zero_iff, eval_polePoly_ne_zero_iff] using hex
  have hnp (v : Vertex 4) : NonPole (component γ (vertexParity b v)) (u v) := by
    have hv := hpf v
    cases hb : vertexParity b v <;> simpa [component, hb] using hv
  refine ⟨fun v ↦ mob (component γ (vertexParity b v)) (u v),
    (fun v ↦ nonPole_inv_mob (hnp v)), ?_⟩
  have hpull : pull γ b (fun v ↦ mob (component γ (vertexParity b v)) (u v)) = u :=
    funext fun v ↦ mob_inv_mob (hnp v)
  rwa [hpull]

/-- Enlarging an admissible domain preserves E3-core over an infinite field. -/
theorem E3Core.mono_domain [Infinite K] {Q : (Vertex 4 → K) → K}
    {A B : AdmissibleData Q} (h : E3Core Q A) (hAB : A.Domain ⊆ B.Domain) : E3Core Q B := by
  intro γ b c₀ ℓ hlin
  obtain ⟨f, hf⟩ := A.transDomain_nonempty γ b
  exact h γ b c₀ ℓ ⟨hlin.1, ⟨f, hf, hf.1⟩,
    fun u hu hp ↦ hlin.2.2 u ⟨hu.1, hAB hu.2⟩ hp⟩

/-- For a full-support multiaffine polynomial over an algebraically closed field, the original
repaired predicate is exactly its canonical derivative-domain version, including E3-core. -/
theorem isBHCCPoly_iff_canonical_of_multiaffine [IsAlgClosed K]
    {P : MvPolynomial (Vertex 4) K} (hma : ∀ v, P.degreeOf v ≤ 1)
    (hall : ∀ v, v ∈ P.vars) :
    IsBHCCPoly P ↔ Irreducible P ∧ Consistent5 (polyFn P) ∧ E1Edge (polyFn P) ∧
      E3Core (polyFn P) (admissibleData_of_multiaffine hma hall) := by
  constructor
  · rintro ⟨hirr, A, _, hc, he, h3⟩
    exact ⟨irreducible_of_absIrreducible_of_isAlgClosed hirr, hc, he,
      h3.mono_domain (A.domain_subset_canonical hma hall)⟩
  · rintro ⟨hirr, hc, he, h3⟩
    exact ⟨(absIrreducible_iff_irreducible_of_multiaffine hma).mpr hirr,
      admissibleData_of_multiaffine hma hall,
      (admissibleData_of_multiaffine hma hall).genericIn_domain hirr, hc, he, h3⟩

/-- Exact canonical-domain normal form for the original autonomous scalar polynomial BHCC
predicate over an algebraically closed characteristic-zero field. The multiaffinity bound is
derived, and the existential search over arbitrary polynomial witnesses is eliminated. -/
theorem isBHCCPoly_iff_canonical [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} :
    IsBHCCPoly P ↔ ∃ hma : ∀ v, P.degreeOf v ≤ 1, ∃ hall : ∀ v, v ∈ P.vars,
      Irreducible P ∧ Consistent5 (polyFn P) ∧ E1Edge (polyFn P) ∧
        E3Core (polyFn P) (admissibleData_of_multiaffine hma hall) := by
  constructor
  · intro h
    have hall : ∀ v, v ∈ P.vars := fun v ↦
      mem_vars_iff_degreeOf_ne_zero.mpr (by rw [h.degreeOf_eq_one v]; exact one_ne_zero)
    exact ⟨h.multiaffine, hall, (isBHCCPoly_iff_canonical_of_multiaffine h.multiaffine hall).mp h⟩
  · rintro ⟨hma, hall, h⟩
    exact (isBHCCPoly_iff_canonical_of_multiaffine hma hall).mpr h

end IntegrableSystems.BHCC
