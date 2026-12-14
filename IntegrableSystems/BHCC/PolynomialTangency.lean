module

public import IntegrableSystems.BHCC.GenericUniqueSolvability

/-!
# Algebraic tangency from a principal-open zero-set inclusion

The geometric step needed by the E1/rank argument can be proved with irreducible factorization
and the Nullstellensatz. No smooth-fibre theorem is assumed: at a singular point of the source
equation its gradient already vanishes.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.PolynomialTangency

open MvPolynomial

variable {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]

/-- Vanishing on a nonempty principal open of an irreducible hypersurface forces divisibility. -/
theorem dvd_of_vanishes_on_open {P Q G : MvPolynomial σ K} (hP : Irreducible P)
    (hG : ¬ P ∣ G)
    (h : ∀ f : σ → K, eval f P = 0 → eval f G ≠ 0 → eval f Q = 0) : P ∣ Q := by
  by_contra hQ
  obtain ⟨f, hf, hgq⟩ := GenericUniqueSolvability.exists_zero_avoiding hP
    (hP.prime.not_dvd_mul hG hQ)
  have hn : eval f G * eval f Q ≠ 0 := by simpa only [map_mul] using hgq
  exact right_ne_zero_of_mul hn (h f hf (left_ne_zero_of_mul hn))

/-- If `F=0` implies `Q=0` on a principal open containing a zero of F, the gradients of F and
Q at that point have every two-by-two minor zero. Reducible and singular F are allowed. -/
theorem gradient_minor_eq_zero_of_open_imp (F Q G : MvPolynomial σ K) (p : σ → K)
    (hF : eval p F = 0) (hG : eval p G ≠ 0)
    (himp : ∀ f : σ → K, eval f F = 0 → eval f G ≠ 0 → eval f Q = 0) (i j : σ) :
    eval p (pderiv i F) * eval p (pderiv j Q) -
      eval p (pderiv j F) * eval p (pderiv i Q) = 0 := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => exact (hu.map (eval p)).ne_zero hF |>.elim
  | mul a r ha hr ih =>
    by_cases hrp : eval p r = 0
    · have hrg : ¬ r ∣ G := by
        rintro ⟨s, rfl⟩
        exact hG (by simp [hrp])
      obtain ⟨s, hs⟩ := dvd_of_vanishes_on_open hr hrg
        (fun f hf hg ↦ himp f (by simp [hf]) hg)
      simp only [hs, pderiv_mul, map_add, map_mul, hrp, zero_mul, add_zero]
      ring
    · have hap : eval p a = 0 := (mul_eq_zero.mp (by simpa only [map_mul] using hF)).resolve_left hrp
      have hiha := ih hap (fun f hf hg ↦ himp f (by simp [hf]) hg)
      simp only [pderiv_mul, map_add, map_mul, hap, mul_zero, zero_add]
      linear_combination eval p r * hiha

/-- The polynomial numerator of the derivative of a rational function `N / D`. -/
noncomputable def differentialNumerator (N D : MvPolynomial σ K) (i : σ) : MvPolynomial σ K :=
  D * pderiv i N - N * pderiv i D

/-- Saturation along a rational fibre implies algebraic tangency. The fibre may be reducible
or singular; no degree bound on its numerator or denominator is assumed. -/
theorem rational_fibre_tangent (N D Q G : MvPolynomial σ K) (p : σ → K)
    (hG : eval p G ≠ 0)
    (himp : ∀ f : σ → K, eval f G ≠ 0 →
      eval f N * eval p D = eval p N * eval f D → eval f Q = 0) (i j : σ) :
    eval p (differentialNumerator N D i) * eval p (pderiv j Q) -
      eval p (differentialNumerator N D j) * eval p (pderiv i Q) = 0 := by
  have h := gradient_minor_eq_zero_of_open_imp
    (N * C (eval p D) - C (eval p N) * D) Q G p
    (by simp) hG
    (fun f hf hg ↦ himp f hg (sub_eq_zero.mp (by simpa only [map_sub, map_mul, eval_C] using hf)))
    i j
  simpa [differentialNumerator, pderiv_mul, mul_comm] using h

omit [IsAlgClosed K] [Finite σ] in
/-- A substitution commutes with a partial derivative when exactly one substituted coordinate
has derivative one and every other coordinate has derivative zero. -/
theorem pderiv_aeval_of_coordinate {τ : Type*} [DecidableEq σ]
    (g : σ → MvPolynomial τ K) (i : τ) (j : σ)
    (hg : ∀ k, pderiv i (g k) = if k = j then 1 else 0) (P : MvPolynomial σ K) :
    pderiv i (aeval g P) = aeval g (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P k ih => by_cases hk : k = j <;> simp [ih, hg, hk]

omit [IsAlgClosed K] [Finite σ] in
/-- Partial differentiation cannot increase the degree in any variable. -/
theorem degreeOf_pderiv_le (P : MvPolynomial σ K) (i j : σ) :
    (pderiv j P).degreeOf i ≤ P.degreeOf i := by
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  have hc : P.coeff (m + Finsupp.single j 1) ≠ 0 := by
    exact left_ne_zero_of_mul (by simpa only [coeff_pderiv] using mem_support_iff.mp hm)
  exact (Nat.le_add_right (m i) _).trans (monomial_le_degreeOf i (mem_support_iff.mpr hc))

end IntegrableSystems.BHCC.PolynomialTangency
