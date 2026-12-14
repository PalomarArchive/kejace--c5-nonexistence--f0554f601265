module

public import IntegrableSystems.BHCC.AllMinusAllDeg.Defs
public import IntegrableSystems.BHCC.AllMinusAllDeg.LinearFaces
public import IntegrableSystems.BHCC.PolynomialJetTower
public import IntegrableSystems.BHCC.PolynomialSeriesCompletion

/-!
# Formal jet bridge for the all-degree alternating background classification

Connects `Consistent5 (polyFn P)` (via `HasFormalCompletion`) to the linear defect operator
`defectEval` on homogeneous squarefree parts of `P`:
- `hasFormalCompletion_of_consistent5`: original consistency supplies formal power-series
  completions around `0` when `P(0) = 0` and `∇P(0) = g4`.
- `first_diff_defectEval_zero`: if two multiaffine equations with formal completions agree below
  degree `d ≥ 2`, then `homogSqPart d (P - Q)` lies in the kernel of `defectEval`.
- `deg2_defectEval_zero`: corollary for `homogSqPart 2 P` (comparing with `linPoly4`).
- `deg3_joint_defect_zero`: exact degree-3 compatibility equation
  `defectEval (homogSqPart 3 P) z i + deg3Forcing (homogSqPart 2 P) z i = 0`, together with the
  bilinearity / quadratic expansion of `deg3Forcing` in a basis of quadratic polynomials.
- `mobiusTransform_low_degrees`: exact cancellation of the degree-2 Möbius term `t * M_poly` and
  degree-3 Möbius term `t² * CM_poly` under `mobiusTransform (-t)`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC PolynomialJetTower

/-! ## Basic properties of `homogSqPart` and low-degree coefficients -/

section HomogSqPartLemmas

variable {σ R : Type*} [Fintype σ] [CommRing R]

omit [Fintype σ] in
theorem eval_zero_eq_coeff_zero (P : MvPolynomial σ R) :
    eval (0 : σ → R) P = P.coeff 0 := by
  rw [eval_zero, constantCoeff_eq]

omit [Fintype σ] in
theorem eval_zero_pderiv_eq_coeff_single (P : MvPolynomial σ R) (v : σ) :
    eval (0 : σ → R) (pderiv v P) = P.coeff (sqExp ({v} : Finset σ)) := by
  classical
  have hsq : sqExp ({v} : Finset σ) = Finsupp.single v 1 := by simp [sqExp]
  rw [hsq]
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hne : Finsupp.single v 1 ≠ (0 : σ →₀ ℕ) := by
      intro h
      have := congrArg (fun f : σ →₀ ℕ ↦ f v) h
      simp at this
    simp [coeff_C, hne.symm]
  | add p q ihp ihq =>
    rw [map_add, map_add, ihp, ihq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | mul_X p u ihp =>
    rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      eval_X, Pi.zero_apply, zero_mul, add_zero, coeff_mul_X']
    by_cases huv : u = v
    · subst huv
      simp [constantCoeff_eq]
    · simp [huv]

theorem coeff_homogSqPart_sqExp (d : ℕ) (P : MvPolynomial σ R) (U : Finset σ) :
    (homogSqPart d P).coeff (sqExp U) = if U.card = d then P.coeff (sqExp U) else 0 := by
  classical
  unfold homogSqPart
  rw [coeff_sum]
  simp only [coeff_C_mul, ← monomial_sqExp, coeff_monomial]
  by_cases hU : U.card = d
  · rw [ite_eq_left hU, Finset.sum_eq_single U]
    · simp
    · intro S _ hSU
      have hne : sqExp S ≠ sqExp U := fun h ↦ hSU (sqExp_injective h)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hU⟩) hnot
  · rw [ite_eq_right hU]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    have hne : sqExp S ≠ sqExp U := fun h ↦ hU (by rw [← sqExp_injective h, hcard])
    simp [hne]

theorem homogSqPart_add (d : ℕ) (P Q : MvPolynomial σ R) :
    homogSqPart d (P + Q) = homogSqPart d P + homogSqPart d Q := by
  unfold homogSqPart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul]

theorem homogSqPart_sub (d : ℕ) (P Q : MvPolynomial σ R) :
    homogSqPart d (P - Q) = homogSqPart d P - homogSqPart d Q := by
  unfold homogSqPart
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [coeff_sub, map_sub, sub_mul]

theorem homogSqPart_C_mul (d : ℕ) (c : R) (P : MvPolynomial σ R) :
    homogSqPart d (C c * P) = C c * homogSqPart d P := by
  unfold homogSqPart
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [coeff_C_mul, map_mul, mul_assoc]

theorem homogSqPart_zero_deg (P : MvPolynomial σ R) :
    homogSqPart 0 P = C (eval (0 : σ → R) P) := by
  classical
  unfold homogSqPart
  have hpow : (Finset.univ : Finset σ).powersetCard 0 = {∅} := by
    ext S; simp
  rw [hpow, Finset.sum_singleton, Finset.prod_empty, mul_one, eval_zero_eq_coeff_zero]
  simp [sqExp]

theorem homogSqPart_one_deg (P : MvPolynomial σ R) :
    homogSqPart 1 P = ∑ v : σ, C (eval (0 : σ → R) (pderiv v P)) * X v := by
  classical
  unfold homogSqPart
  symm
  refine Finset.sum_bij (fun v _ ↦ ({v} : Finset σ))
    (fun v _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton v⟩)
    (fun v₁ _ v₂ _ h ↦ Finset.singleton_injective h)
    (fun S hS ↦ ?_) (fun v _ ↦ ?_)
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
    exact ⟨v, Finset.mem_univ v, rfl⟩
  · rw [eval_zero_pderiv_eq_coeff_single, Finset.prod_singleton]

theorem homogSqPart_homogSqPart (d : ℕ) (P : MvPolynomial σ R) :
    homogSqPart d (homogSqPart d P) = homogSqPart d P := by
  unfold homogSqPart
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  change C ((homogSqPart d P).coeff (sqExp S)) * ∏ v ∈ S, X v = _
  rw [coeff_homogSqPart_sqExp, ite_eq_left hcard]

theorem eval_zero_linPoly4 : eval (0 : Vertex 4 → R) (linPoly4 (R := R)) = 0 := by
  simp [linPoly4]

theorem eval_zero_pderiv_linPoly4 (v : Vertex 4) :
    eval (0 : Vertex 4 → R) (pderiv v (linPoly4 (R := R))) = g4 v := by
  classical
  simp only [linPoly4, map_sum, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv; simp [Pi.single_eq_of_ne huv]
  · intro h; exact absurd (Finset.mem_univ v) h

theorem degreeOf_linPoly4_le_one (v : Vertex 4) : (linPoly4 (R := R)).degreeOf v ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun u _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_X_le_one u v)

theorem homogSqPart_linPoly4_of_ge_two {d : ℕ} (hd : 2 ≤ d) :
    homogSqPart d (linPoly4 (R := R)) = 0 := by
  classical
  unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  have hcoeff : (linPoly4 (R := R)).coeff (sqExp S) = 0 := by
    unfold linPoly4
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [coeff_C_mul, X, coeff_monomial]
    have hne : Finsupp.single v 1 ≠ sqExp S := by
      intro h
      have h1 : ({v} : Finset (Vertex 4)) = S := sqExp_injective (by simpa [sqExp] using h)
      have := congrArg Finset.card h1
      simp only [Finset.card_singleton, hcard] at this
      omega
    simp [hne]
  rw [hcoeff, map_zero, zero_mul]

end HomogSqPartLemmas

/-! ## Power-series coefficient extraction on homogeneous squarefree parts -/

section PowerSeriesOrder

variable {σ K : Type*} [Field K]

/-- Product of `|S|` power series with zero constant term has vanishing coefficients below `|S|`. -/
theorem coeff_prod_eq_zero_of_lt {S : Finset σ} {f : σ → PowerSeries K}
    (hf : ∀ v ∈ S, PowerSeries.constantCoeff (f v) = 0) {N : ℕ} (hN : N < S.card) :
    PowerSeries.coeff N (∏ v ∈ S, f v) = 0 := by
  classical
  induction S using Finset.induction_on generalizing N with
  | empty => simp at hN
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    rw [Finset.card_insert_of_notMem ha] at hN
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1 + p.2 = N := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hf a (Finset.mem_insert_self a S),
        zero_mul]
    · have hp2 : p.2 < S.card := by omega
      rw [ih (fun v hv ↦ hf v (Finset.mem_insert_of_mem hv)) hp2, mul_zero]

/-- Leading coefficient (at order `|S|`) of a product of `|S|` series with zero constant term. -/
theorem coeff_prod_eq_card {S : Finset σ} {f : σ → PowerSeries K}
    (hf : ∀ v ∈ S, PowerSeries.constantCoeff (f v) = 0) :
    PowerSeries.coeff S.card (∏ v ∈ S, f v) = ∏ v ∈ S, PowerSeries.coeff 1 (f v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
      PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (1, S.card)]
    · rw [ih (fun v hv ↦ hf v (Finset.mem_insert_of_mem hv))]
    · intro p hp hne
      have hsum : p.1 + p.2 = S.card + 1 := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hf a (Finset.mem_insert_self a S),
          zero_mul]
      · have hp1_ne : p.1 ≠ 1 := by
          intro h1
          apply hne
          ext
          · exact h1
          · omega
        have hp2 : p.2 < S.card := by omega
        rw [coeff_prod_eq_zero_of_lt (fun v hv ↦ hf v (Finset.mem_insert_of_mem hv)) hp2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot

/-- Homogeneous squarefree parts of degree `> N` vanish at `PowerSeries.coeff N`. -/
theorem coeff_eval₂_homogSqPart_of_lt [Fintype σ] {P : MvPolynomial σ K} {f : σ → PowerSeries K}
    (hf : ∀ v, PowerSeries.constantCoeff (f v) = 0) {N k : ℕ} (hNk : N < k) :
    PowerSeries.coeff N (eval₂ PowerSeries.C f (homogSqPart k P)) = 0 := by
  unfold homogSqPart
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_prod, eval₂_X, map_sum, PowerSeries.coeff_C_mul]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  rw [coeff_prod_eq_zero_of_lt (fun v _ ↦ hf v) (by omega), mul_zero]

/-- At order `d`, `homogSqPart d P` evaluates at the order-1 jet `coeff 1 ∘ f`. -/
theorem coeff_eval₂_homogSqPart_self [Fintype σ] {P : MvPolynomial σ K} {f : σ → PowerSeries K}
    (hf : ∀ v, PowerSeries.constantCoeff (f v) = 0) (d : ℕ) :
    PowerSeries.coeff d (eval₂ PowerSeries.C f (homogSqPart d P)) =
      eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogSqPart d P) := by
  unfold homogSqPart
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_prod, eval₂_X, map_sum, PowerSeries.coeff_C_mul,
    eval_mul, eval_C, eval_prod, eval_X]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  rw [← hcard, coeff_prod_eq_card (fun v _ ↦ hf v)]

/-- At `N ≥ 1`, `homogSqPart 1 P` evaluated on `jetPrefix N f` has zero `N`-th coefficient. -/
theorem coeff_eval₂_homogSqPart_one_prefix [Fintype σ] {P : MvPolynomial σ K} (f : σ → PowerSeries K)
    {N : ℕ} (_hN : 1 ≤ N) :
    PowerSeries.coeff N (eval₂ PowerSeries.C (jetPrefix N f) (homogSqPart 1 P)) = 0 := by
  rw [homogSqPart_one_deg]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, map_sum, PowerSeries.coeff_C_mul,
    coeff_prefix, lt_self_iff_false, ite_false, mul_zero, Finset.sum_const_zero]

/-- Polarized bilinear form of a polynomial `H`: `H(x + y) - H(x) - H(y)`. -/
def bilinH {R : Type*} [CommRing R] (H : MvPolynomial (Vertex 4) R)
    (x y : Vertex 4 → R) : R :=
  eval (x + y) H - eval x H - eval y H

/-- At order `3`, a homogeneous squarefree quadratic evaluates to `bilinH` on `(coeff 1, coeff 2)`. -/
theorem coeff_three_eval₂_homogSqPart_two {P : MvPolynomial (Vertex 4) K}
    {f : Vertex 4 → PowerSeries K}
    (hf : ∀ v, PowerSeries.constantCoeff (f v) = 0) :
    PowerSeries.coeff 3 (eval₂ PowerSeries.C f (homogSqPart 2 P)) =
      bilinH (homogSqPart 2 P)
        (fun v ↦ PowerSeries.coeff 1 (f v)) (fun v ↦ PowerSeries.coeff 2 (f v)) := by
  unfold bilinH homogSqPart
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_prod, eval₂_X, map_sum, PowerSeries.coeff_C_mul,
    eval_mul, eval_C, eval_prod, eval_X, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
  simp only [Finset.prod_pair hab, Pi.add_apply]
  have hmul : PowerSeries.coeff 3 (f a * f b) =
      PowerSeries.coeff 1 (f a) * PowerSeries.coeff 2 (f b) +
      PowerSeries.coeff 2 (f a) * PowerSeries.coeff 1 (f b) := by
    rw [PowerSeries.coeff_mul]
    have hant : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
    rw [hant]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Finset.sum_singleton, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      and_false, or_self, not_false_eq_true, PowerSeries.coeff_zero_eq_constantCoeff, hf a, hf b,
      zero_mul, mul_zero, zero_add, add_zero]
  rw [hmul]
  ring

end PowerSeriesOrder

/-! ## Formal completions and the jet comparison theorems -/

section JetComparison

variable {K : Type*} [Field K]

/-- Existence of a formal power-series completion around `0` for all initial series with zero
constant term. -/
def HasFormalCompletion (P : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ a : InitialData 4 (PowerSeries K),
    (∀ v, PowerSeries.constantCoeff (a v) = 0) →
    ∃ x : Vertex 5 → PowerSeries K,
      (∀ v : InitialVertex 4, x v.val = a v) ∧
      (∀ v, PowerSeries.constantCoeff (x v) = 0) ∧
      ∀ (i : Fin 5) (b : Bool),
        eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0

/-- Original 5-cube consistency supplies `HasFormalCompletion P` whenever `P(0) = 0` and
`∇P(0) = g4`. -/
theorem hasFormalCompletion_of_consistent5 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = g4 v) :
    HasFormalCompletion P := by
  intro a ha
  have hroot : polyFn P (fun _ ↦ 0) = 0 := h0
  have hreg : slope4 (polyFn P) (fun _ ↦ 0) ≠ 0 := by
    rw [ConstantGradient.slope_eq_gradient (hP top4V) 0]
    change eval 0 (pderiv top4V P) ≠ 0
    rw [hg top4V, g4_top]
    exact one_ne_zero
  exact PolynomialSource.exists_series_completion hP hc hroot hreg a ha

/-- The alternating linear polynomial `linPoly4` has formal completions over every field. -/
theorem hasFormalCompletion_linPoly4 : HasFormalCompletion (linPoly4 (R := K)) := by
  intro a ha
  refine ⟨linSol a, fun v ↦ linSol_initial a v, fun x ↦ ?_, fun i b ↦ ?_⟩
  · rw [← linSol_map PowerSeries.constantCoeff a x]
    have ha0 : (fun v ↦ PowerSeries.constantCoeff (a v)) = (0 : InitialData 4 K) :=
      funext ha
    rw [ha0, linSol_zero]
  · simp only [linPoly4, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
    have hg : ∀ v : Vertex 4, PowerSeries.C (g4 v) = g4 (R := PowerSeries K) v := fun v ↦ by
      simp [g4, altSign]
    simp_rw [hg]
    exact linSol_face a i b

/-- For a multiaffine `P` with `P(0) = 0` and `∇P(0) = g4`, the first jet of any completion of
`a_z v = C (z v) * X` is `linSol z`. -/
private theorem coeff_one_eq_linSol {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (h0 : eval 0 P = 0) (hg : ∀ v, eval 0 (pderiv v P) = g4 v)
    {z : InitialData 4 K} {x : Vertex 5 → PowerSeries K}
    (hinit : ∀ v : InitialVertex 4, x v.val = PowerSeries.C (z v) * PowerSeries.X)
    (hconst : ∀ v, PowerSeries.constantCoeff (x v) = 0)
    (hface : ∀ (i : Fin 5) (b : Bool),
      eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0) :
    (fun v ↦ PowerSeries.coeff 1 (x v)) = linSol z := by
  have hgrad : ConstantGradient.gradient P 0 = g4 := funext hg
  have hforcing (i : Fin 5) (b : Bool) : faceJetForcing P 1 x i b = 0 := by
    unfold faceJetForcing
    rw [← sum_homogSqPart_of_multiaffine hP]
    simp only [eval₂_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with _ | _ | k
    · rw [homogSqPart_zero_deg, h0, map_zero, eval₂_zero, map_zero]
    · exact coeff_eval₂_homogSqPart_one_prefix _ le_rfl
    · refine coeff_eval₂_homogSqPart_of_lt (fun v ↦ ?_) (by omega)
      have := congrFun (constant_prefix (N := 1) (by omega) (fun w ↦ x (Fin.insertNth i b w))) v
      simpa [Function.comp_apply, hconst] using this
  have hlin (i : Fin 5) (b : Bool) :
      ∑ v : Vertex 4, g4 v * PowerSeries.coeff 1 (x (Fin.insertNth i b v)) = 0 := by
    have hrec := face_jet_recurrence hconst i b (hface i b) 1 (by omega)
    rw [hforcing i b, zero_add, hgrad] at hrec
    exact hrec
  refine linSol_unique (fun v ↦ ?_) (fun j ↦ hlin j false) (hlin 0 true)
  rw [hinit v, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one]

/-- **Core jet comparison theorem.** If two multiaffine equations with `P(0) = Q(0) = 0`,
`∇P(0) = ∇Q(0) = g4`, and formal completions agree in all degrees `< d` (`2 ≤ d`), then
`homogSqPart d (P - Q)` lies in the kernel of `defectEval`. -/
theorem first_diff_defectEval_zero {P Q : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hQ : ∀ v, Q.degreeOf v ≤ 1)
    (hP0 : eval 0 P = 0) (_hQ0 : eval 0 Q = 0)
    (hPg : ∀ v, eval 0 (pderiv v P) = g4 v) (hQg : ∀ v, eval 0 (pderiv v Q) = g4 v)
    (hcP : HasFormalCompletion P) (hcQ : HasFormalCompletion Q)
    {d : ℕ} (hd : 2 ≤ d) (hagree : ∀ k < d, homogSqPart k P = homogSqPart k Q)
    (z : InitialData 4 K) (i : Fin 5) :
    defectEval (homogSqPart d (P - Q)) z i = 0 := by
  let a : InitialData 4 (PowerSeries K) := fun v ↦ PowerSeries.C (z v) * PowerSeries.X
  have ha0 : ∀ v, PowerSeries.constantCoeff (a v) = 0 := fun v ↦ by simp [a]
  obtain ⟨xP, hxPi, hxPc, hxPf⟩ := hcP a ha0
  obtain ⟨xQ, hxQi, hxQc, hxQf⟩ := hcQ a ha0
  have hx1P : (fun v ↦ PowerSeries.coeff 1 (xP v)) = linSol z :=
    coeff_one_eq_linSol hP hP0 hPg hxPi hxPc hxPf
  have hPgrad : ConstantGradient.gradient P 0 = g4 := funext hPg
  have hQgrad : ConstantGradient.gradient Q 0 = g4 := funext hQg
  -- Strong induction: `xP` and `xQ` agree through order `d - 1`.
  have hcoeff_eq : ∀ N < d, ∀ v : Vertex 5,
      PowerSeries.coeff N (xP v) = PowerSeries.coeff N (xQ v) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro hNd
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · intro v
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hxPc v, hxQc v]
      · have hpref (j : Fin 5) (b : Bool) :
            jetPrefix N (fun v ↦ xP (Fin.insertNth j b v)) =
              jetPrefix N (fun v ↦ xQ (Fin.insertNth j b v)) := by
          funext v
          ext m
          rw [coeff_prefix, coeff_prefix]
          split_ifs with hm
          · exact ih m hm (hm.trans hNd) _
          · rfl
        have hforc (j : Fin 5) (b : Bool) :
            faceJetForcing P N xP j b = faceJetForcing Q N xQ j b := by
          unfold faceJetForcing
          rw [hpref j b, ← sum_homogSqPart_of_multiaffine hP, ← sum_homogSqPart_of_multiaffine hQ]
          simp only [eval₂_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkN : k ≤ N
          · rw [hagree k (Nat.lt_of_le_of_lt hkN hNd)]
          · have hNk : N < k := by omega
            have hconstPref : ∀ v,
                PowerSeries.constantCoeff (jetPrefix N (fun w ↦ xQ (Fin.insertNth j b w)) v) = 0 := by
              intro v
              have := congrFun (constant_prefix hNpos (fun w ↦ xQ (Fin.insertNth j b w))) v
              simpa [Function.comp_apply, hxQc] using this
            rw [coeff_eval₂_homogSqPart_of_lt hconstPref hNk,
              coeff_eval₂_homogSqPart_of_lt hconstPref hNk]
        let δ : Vertex 5 → K := fun v ↦ PowerSeries.coeff N (xP v) - PowerSeries.coeff N (xQ v)
        have hδ0 : δ = linSol (0 : InitialData 4 K) := by
          refine linSol_unique (fun v ↦ ?_) (fun j ↦ ?_) ?_
          · simp [δ, hxPi v, hxQi v]
          · have h1 := face_jet_recurrence hxPc j false (hxPf j false) N hNpos
            have h2 := face_jet_recurrence hxQc j false (hxQf j false) N hNpos
            rw [hPgrad] at h1
            rw [hQgrad, ← hforc j false] at h2
            have hsub : ∑ v : Vertex 4, g4 v * δ (Fin.insertNth j false v) =
                (faceJetForcing P N xP j false +
                  ∑ v : Vertex 4, g4 v * PowerSeries.coeff N (xP (Fin.insertNth j false v))) -
                (faceJetForcing P N xP j false +
                  ∑ v : Vertex 4, g4 v * PowerSeries.coeff N (xQ (Fin.insertNth j false v))) := by
              simp only [δ, mul_sub, Finset.sum_sub_distrib]
              ring
            rw [hsub, h1, h2, sub_self]
          · have h1 := face_jet_recurrence hxPc 0 true (hxPf 0 true) N hNpos
            have h2 := face_jet_recurrence hxQc 0 true (hxQf 0 true) N hNpos
            rw [hPgrad] at h1
            rw [hQgrad, ← hforc 0 true] at h2
            have hsub : ∑ v : Vertex 4, g4 v * δ (Fin.insertNth 0 true v) =
                (faceJetForcing P N xP 0 true +
                  ∑ v : Vertex 4, g4 v * PowerSeries.coeff N (xP (Fin.insertNth 0 true v))) -
                (faceJetForcing P N xP 0 true +
                  ∑ v : Vertex 4, g4 v * PowerSeries.coeff N (xQ (Fin.insertNth 0 true v))) := by
              simp only [δ, mul_sub, Finset.sum_sub_distrib]
              ring
            rw [hsub, h1, h2, sub_self]
        intro v
        have hv : δ v = 0 := by rw [congrFun hδ0 v, linSol_zero]
        exact sub_eq_zero.mp hv
  -- Order `d` forcing difference equals `eval (linFace) (homogSqPart d (P - Q))`.
  have hpref_d (j : Fin 5) (b : Bool) :
      jetPrefix d (fun v ↦ xP (Fin.insertNth j b v)) =
        jetPrefix d (fun v ↦ xQ (Fin.insertNth j b v)) := by
    funext v
    ext m
    rw [coeff_prefix, coeff_prefix]
    split_ifs with hm
    · exact hcoeff_eq m hm _
    · rfl
  have hd_pos : 0 < d := by omega
  have hforc_diff (j : Fin 5) (b : Bool) :
      faceJetForcing P d xP j b - faceJetForcing Q d xQ j b =
        eval (fun v ↦ linSol z (Fin.insertNth j b v)) (homogSqPart d (P - Q)) := by
    unfold faceJetForcing
    rw [← hpref_d j b]
    conv_lhs => rw [← sum_homogSqPart_of_multiaffine hP, ← sum_homogSqPart_of_multiaffine hQ]
    simp only [eval₂_sum, map_sum, ← Finset.sum_sub_distrib]
    have hconstPref : ∀ v,
        PowerSeries.constantCoeff (jetPrefix d (fun w ↦ xP (Fin.insertNth j b w)) v) = 0 := by
      intro v
      have := congrFun (constant_prefix hd_pos (fun w ↦ xP (Fin.insertNth j b w))) v
      simpa [Function.comp_apply, hxPc] using this
    have hcoeff1Pref : (fun v ↦
        PowerSeries.coeff 1 (jetPrefix d (fun w ↦ xP (Fin.insertNth j b w)) v)) =
        fun v ↦ linSol z (Fin.insertNth j b v) := by
      funext v
      rw [coeff_prefix, ite_eq_left (by omega)]
      exact congrFun hx1P (Fin.insertNth j b v)
    by_cases hd_mem : d ∈ Finset.range (Fintype.card (Vertex 4) + 1)
    · rw [Finset.sum_eq_single d]
      · rw [coeff_eval₂_homogSqPart_self hconstPref d, coeff_eval₂_homogSqPart_self hconstPref d,
          hcoeff1Pref, homogSqPart_sub, map_sub]
      · intro k _ hkd
        rcases Nat.lt_or_gt_of_ne hkd with hlt | hgt
        · rw [hagree k hlt, sub_self]
        · rw [coeff_eval₂_homogSqPart_of_lt hconstPref hgt,
            coeff_eval₂_homogSqPart_of_lt hconstPref hgt, sub_self]
      · intro hnot; exact absurd hd_mem hnot
    · have hd_gt : Fintype.card (Vertex 4) < d := by
        simp only [Finset.mem_range] at hd_mem; omega
      have hzero_lhs : ∑ k ∈ Finset.range (Fintype.card (Vertex 4) + 1),
          (PowerSeries.coeff d
              (eval₂ PowerSeries.C (jetPrefix d (fun v ↦ xP (Fin.insertNth j b v)))
                (homogSqPart k P)) -
           PowerSeries.coeff d
              (eval₂ PowerSeries.C (jetPrefix d (fun v ↦ xP (Fin.insertNth j b v)))
                (homogSqPart k Q))) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkd : k < d := by simp only [Finset.mem_range] at hk; omega
        rw [hagree k hkd, sub_self]
      have hzero_rhs : homogSqPart d (P - Q) = 0 := by
        unfold homogSqPart
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hle := Finset.card_le_univ S
        have hcard := (Finset.mem_powersetCard.mp hS).2
        omega
      rw [hzero_lhs, hzero_rhs, map_zero]
  -- Extract `δ = coeff d xP - coeff d xQ` on lower and upper faces.
  let δ : Vertex 5 → K := fun v ↦ PowerSeries.coeff d (xP v) - PowerSeries.coeff d (xQ v)
  have hδ_init : ∀ v : InitialVertex 4, δ v.val = 0 := fun v ↦ by
    simp [δ, hxPi v, hxQi v]
  have hδ_face (j : Fin 5) (b : Bool) :
      eval (fun v ↦ linSol z (Fin.insertNth j b v)) (homogSqPart d (P - Q)) +
        ∑ v : Vertex 4, g4 v * δ (Fin.insertNth j b v) = 0 := by
    have h1 := face_jet_recurrence hxPc j false (hxPf j false) d hd_pos
    have hP_f := face_jet_recurrence hxPc j b (hxPf j b) d hd_pos
    have hQ_f := face_jet_recurrence hxQc j b (hxQf j b) d hd_pos
    rw [hPgrad] at hP_f
    rw [hQgrad] at hQ_f
    rw [← hforc_diff j b]
    have hsum : ∑ v : Vertex 4, g4 v * δ (Fin.insertNth j b v) =
        (∑ v : Vertex 4, g4 v * PowerSeries.coeff d (xP (Fin.insertNth j b v))) -
        (∑ v : Vertex 4, g4 v * PowerSeries.coeff d (xQ (Fin.insertNth j b v))) := by
      simp only [δ, mul_sub, Finset.sum_sub_distrib]
    rw [hsum]
    linear_combination hP_f - hQ_f
  have hδ_low (j : Fin 5) :
      δ (Fin.insertNth j false top4V) = -eval (linLower z j) (homogSqPart d (P - Q)) := by
    have h := hδ_face j false
    rw [sum_lower_of_initial_zero hδ_init j] at h
    exact eq_neg_of_add_eq_zero_right h
  have hδ_up (k : Fin 5) :
      eval (linUpper z k) (homogSqPart d (P - Q)) + δ top5V +
        ((∑ j : Fin 5, eval (linLower z j) (homogSqPart d (P - Q))) -
          eval (linLower z k) (homogSqPart d (P - Q))) = 0 := by
    have h := hδ_face k true
    rw [sum_upper_of_initial_zero hδ_init k] at h
    have hsum :
        ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
            (-1 : K) * δ (Fin.insertNth j false top4V) =
          (∑ j : Fin 5, eval (linLower z j) (homogSqPart d (P - Q))) -
            eval (linLower z k) (homogSqPart d (P - Q)) := by
      have hcongr :
          ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
              (-1 : K) * δ (Fin.insertNth j false top4V) =
            ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
              eval (linLower z j) (homogSqPart d (P - Q)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hδ_low j]; ring
      rw [hcongr]
      have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 5))
        (fun j ↦ eval (linLower z j) (homogSqPart d (P - Q))) (Finset.mem_univ k)
      linear_combination htot
    rw [hsum] at h
    unfold linUpper
    linear_combination h
  have hi := hδ_up i
  have h0 := hδ_up 0
  unfold defectEval
  linear_combination h0 - hi

/-- **Degree-2 defect corollary:** `homogSqPart 2 P` always lies in the kernel of `defectEval`. -/
theorem deg2_defectEval_zero {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = g4 v)
    (hc : HasFormalCompletion P)
    (z : InitialData 4 K) (i : Fin 5) :
    defectEval (homogSqPart 2 P) z i = 0 := by
  have hagree : ∀ k < 2, homogSqPart k P = homogSqPart k (linPoly4 (R := K)) := by
    intro k hk
    rcases k with _ | _ | k
    · rw [homogSqPart_zero_deg, homogSqPart_zero_deg, h0, eval_zero_linPoly4]
    · rw [homogSqPart_one_deg, homogSqPart_one_deg]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hg v, eval_zero_pderiv_linPoly4 v]
    · omega
  have h := first_diff_defectEval_zero hP degreeOf_linPoly4_le_one h0 eval_zero_linPoly4
    hg eval_zero_pderiv_linPoly4 hc hasFormalCompletion_linPoly4 (d := 2) le_rfl hagree z i
  rwa [homogSqPart_sub, homogSqPart_linPoly4_of_ge_two le_rfl, sub_zero] at h

end JetComparison

/-! ## Degree-3 joint defect and quadraticity of `deg3Forcing` -/

section Deg3Forcing

variable {R : Type*} [CommRing R]

/-- Second-jet lower-face top value driven by a quadratic part `H`. -/
def low2 (H : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (j : Fin 5) : R :=
  -eval (linLower z j) H

/-- Second-jet values off `top5V` (zero on initial vertices, `low2` on weight-4 vertices). -/
def ext2 (H : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (x : Vertex 5) : R :=
  if weight x = 4 then low2 H z (missCoord x) else 0

/-- Second-jet upper face `i` driven by a quadratic part `H`. -/
def up2Face (H : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) : Vertex 4 → R :=
  Function.update (fun v ↦ ext2 H z (Fin.insertNth i true v)) top4V
    (-∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        g4 v * ext2 H z (Fin.insertNth i true v) - eval (linUpper z i) H)

/-- Bilinearized third-jet lower-face forcing `H₁(L_j, low2 H₂)`. -/
def low3ForcingBilin (H₁ H₂ : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (j : Fin 5) : R :=
  -bilinH H₁ (linLower z j) (Function.update 0 top4V (low2 H₂ z j))

/-- Bilinearized third-jet upper-face forcing. -/
def up3ForcingBilin (H₁ H₂ : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) : R :=
  -∑ j ∈ (Finset.univ : Finset (Fin 5)).erase i, (-1 : R) * low3ForcingBilin H₁ H₂ z j -
    bilinH H₁ (linUpper z i) (up2Face H₂ z i)

/-- Bilinearized degree-3 compatibility forcing `up3ForcingBilin(i) - up3ForcingBilin(0)`. -/
def deg3ForcingBilin (H₁ H₂ : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) : R :=
  up3ForcingBilin H₁ H₂ z i - up3ForcingBilin H₁ H₂ z 0

/-- Third-jet lower-face forcing driven by `H`. -/
def low3Forcing (H : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (j : Fin 5) : R :=
  low3ForcingBilin H H z j

/-- Third-jet upper-face forcing driven by `H`. -/
def up3Forcing (H : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) : R :=
  up3ForcingBilin H H z i

/-- Degree-3 compatibility forcing driven by `H`: `up3Forcing H z i - up3Forcing H z 0`. -/
def deg3Forcing (H : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) : R :=
  deg3ForcingBilin H H z i

/-! ### Exact degree-3 joint defect theorem -/

/-- **Degree-3 joint defect theorem:** for any multiaffine equation with `P(0) = 0`, `∇P(0) = g4`,
and formal completions, `defectEval (homogSqPart 3 P) z i + deg3Forcing (homogSqPart 2 P) z i = 0`. -/
theorem deg3_joint_defect_zero {K : Type*} [Field K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = g4 v)
    (hc : HasFormalCompletion P)
    (z : InitialData 4 K) (i : Fin 5) :
    defectEval (homogSqPart 3 P) z i + deg3Forcing (homogSqPart 2 P) z i = 0 := by
  let a : InitialData 4 (PowerSeries K) := fun v ↦ PowerSeries.C (z v) * PowerSeries.X
  have ha0 : ∀ v, PowerSeries.constantCoeff (a v) = 0 := fun v ↦ by simp [a]
  obtain ⟨x, hxi, hxc, hxf⟩ := hc a ha0
  have hx1 : (fun v ↦ PowerSeries.coeff 1 (x v)) = linSol z :=
    coeff_one_eq_linSol hP h0 hg hxi hxc hxf
  have hgrad : ConstantGradient.gradient P 0 = g4 := funext hg
  let H := homogSqPart 2 P
  let C3 := homogSqPart 3 P
  let x₂ : Vertex 5 → K := fun v ↦ PowerSeries.coeff 2 (x v)
  let x₃ : Vertex 5 → K := fun v ↦ PowerSeries.coeff 3 (x v)
  have hx₂_init : ∀ v : InitialVertex 4, x₂ v.val = 0 := fun v ↦ by
    simp [x₂, hxi v, a]
  have hx₃_init : ∀ v : InitialVertex 4, x₃ v.val = 0 := fun v ↦ by
    simp [x₃, hxi v, a]
  -- Order 2 forcing = `eval (linFace z) H`.
  have hforc2 (j : Fin 5) (b : Bool) :
      faceJetForcing P 2 x j b = eval (fun v ↦ linSol z (Fin.insertNth j b v)) H := by
    unfold faceJetForcing
    rw [← sum_homogSqPart_of_multiaffine hP]
    simp only [eval₂_sum, map_sum]
    have hconstPref : ∀ v,
        PowerSeries.constantCoeff (jetPrefix 2 (fun w ↦ x (Fin.insertNth j b w)) v) = 0 := by
      intro v
      have := congrFun (constant_prefix (N := 2) (by omega) (fun w ↦ x (Fin.insertNth j b w))) v
      simpa [Function.comp_apply, hxc] using this
    rw [Finset.sum_eq_single 2]
    · rw [coeff_eval₂_homogSqPart_self hconstPref 2]
      have hc1 : (fun v ↦ PowerSeries.coeff 1 (jetPrefix 2 (fun w ↦ x (Fin.insertNth j b w)) v)) =
          fun v ↦ linSol z (Fin.insertNth j b v) := by
        funext v
        rw [coeff_prefix, ite_eq_left (by omega)]
        exact congrFun hx1 (Fin.insertNth j b v)
      rw [hc1]
    · intro k _ hk2
      rcases k with _ | _ | _ | k
      · rw [homogSqPart_zero_deg, h0, map_zero, eval₂_zero, map_zero]
      · exact coeff_eval₂_homogSqPart_one_prefix _ (by omega)
      · exact absurd rfl hk2
      · exact coeff_eval₂_homogSqPart_of_lt hconstPref (by omega)
    · intro hnot
      have hcard : Fintype.card (Vertex 4) = 16 := by decide
      exact absurd (by simp [hcard]) hnot
  -- Order 2 solution on lower and upper faces.
  have hx₂_lowTop (j : Fin 5) : x₂ (Fin.insertNth j false top4V) = low2 H z j := by
    have hrec := face_jet_recurrence hxc j false (hxf j false) 2 (by omega)
    rw [hgrad, hforc2 j false, sum_lower_of_initial_zero hx₂_init j] at hrec
    exact eq_neg_of_add_eq_zero_right hrec
  have hx₂_off (v : Vertex 5) (hv : v ≠ top5V) : x₂ v = ext2 H z v := by
    rcases weight_cases v with hlt | heq4 | htop
    · rw [hx₂_init ⟨v, hlt⟩]
      simp [ext2, show weight v ≠ 4 by omega]
    · rw [eq_insertNth_missCoord v heq4, hx₂_lowTop]
      simp [ext2, weight_insertNth_false_top, missCoord_insertNth_false_top]
    · exact absurd htop hv
  have hx₂_lowFace (j : Fin 5) :
      (fun v ↦ x₂ (Fin.insertNth j false v)) =
        Function.update (0 : Vertex 4 → K) top4V (low2 H z j) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [hx₂_lowTop j]
    · rw [Function.update_of_ne hv, Pi.zero_apply]
      exact hx₂_init ⟨_, lower4_of_ne_top j hv⟩
  have hx₂_upFace (k : Fin 5) :
      (fun v ↦ x₂ (Fin.insertNth k true v)) = up2Face H z k := by
    have hrec := face_jet_recurrence hxc k true (hxf k true) 2 (by omega)
    rw [hgrad, hforc2 k true, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V),
      g4_top, one_mul] at hrec
    have hsum :
        ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 v * x₂ (Fin.insertNth k true v) =
          ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 v * ext2 H z (Fin.insertNth k true v) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : Fin.insertNth k true v ≠ top5V := fun h ↦
        (Finset.ne_of_mem_erase hv) ((insertNth_eq_top5_iff k true v).1 h).2
      rw [hx₂_off _ hne]
    rw [hsum] at hrec
    funext v
    by_cases hv : v = top4V
    · subst hv
      rw [up2Face, Function.update_self]
      unfold linUpper
      linear_combination hrec
    · rw [up2Face, Function.update_of_ne hv]
      have hne : Fin.insertNth k true v ≠ top5V := fun h ↦
        hv ((insertNth_eq_top5_iff k true v).1 h).2
      exact hx₂_off _ hne
  -- Order 3 forcing = `bilinH H x₁ x₂ + eval x₁ C3`.
  have hforc3 (j : Fin 5) (b : Bool) :
      faceJetForcing P 3 x j b =
        bilinH H (fun v ↦ linSol z (Fin.insertNth j b v))
          (fun v ↦ x₂ (Fin.insertNth j b v)) +
        eval (fun v ↦ linSol z (Fin.insertNth j b v)) C3 := by
    unfold faceJetForcing
    rw [← sum_homogSqPart_of_multiaffine hP]
    simp only [eval₂_sum, map_sum]
    have hconstPref : ∀ v,
        PowerSeries.constantCoeff (jetPrefix 3 (fun w ↦ x (Fin.insertNth j b w)) v) = 0 := by
      intro v
      have := congrFun (constant_prefix (N := 3) (by omega) (fun w ↦ x (Fin.insertNth j b w))) v
      simpa [Function.comp_apply, hxc] using this
    have hc1 : (fun v ↦
        PowerSeries.coeff 1 (jetPrefix 3 (fun w ↦ x (Fin.insertNth j b w)) v)) =
        fun v ↦ linSol z (Fin.insertNth j b v) := by
      funext v
      rw [coeff_prefix, ite_eq_left (by omega)]
      exact congrFun hx1 (Fin.insertNth j b v)
    have hc2 : (fun v ↦
        PowerSeries.coeff 2 (jetPrefix 3 (fun w ↦ x (Fin.insertNth j b w)) v)) =
        fun v ↦ x₂ (Fin.insertNth j b v) := by
      funext v
      rw [coeff_prefix, ite_eq_left (by omega)]
    have hcard : Fintype.card (Vertex 4) = 16 := by decide
    have h23 : ({2, 3} : Finset ℕ) ⊆ Finset.range (Fintype.card (Vertex 4) + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_range, hcard]
      omega
    rw [← Finset.sum_subset h23]
    · rw [Finset.sum_pair (by omega : (2 : ℕ) ≠ 3)]
      rw [coeff_three_eval₂_homogSqPart_two hconstPref,
        coeff_eval₂_homogSqPart_self hconstPref 3, hc1, hc2]
    · intro k _ hknot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot
      rcases k with _ | _ | _ | _ | k
      · rw [homogSqPart_zero_deg, h0, map_zero, eval₂_zero, map_zero]
      · exact coeff_eval₂_homogSqPart_one_prefix _ (by omega)
      · exact absurd rfl hknot.1
      · exact absurd rfl hknot.2
      · exact coeff_eval₂_homogSqPart_of_lt hconstPref (by omega)
  -- Order 3 lower-face top values.
  have hx₃_low (j : Fin 5) :
      x₃ (Fin.insertNth j false top4V) = -eval (linLower z j) C3 + low3Forcing H z j := by
    have hrec := face_jet_recurrence hxc j false (hxf j false) 3 (by omega)
    rw [hgrad, hforc3 j false, hx₂_lowFace j, sum_lower_of_initial_zero hx₃_init j] at hrec
    unfold low3Forcing low3ForcingBilin linLower
    change x₃ (Fin.insertNth j false top4V) = _
    linear_combination hrec
  -- Order 3 upper-face compatibility equation.
  have hx₃_up (k : Fin 5) :
      eval (linUpper z k) C3 + x₃ top5V +
        ((∑ j : Fin 5, eval (linLower z j) C3) - eval (linLower z k) C3) -
        up3Forcing H z k = 0 := by
    have hrec := face_jet_recurrence hxc k true (hxf k true) 3 (by omega)
    rw [hgrad, hforc3 k true, hx₂_upFace k, sum_upper_of_initial_zero hx₃_init k] at hrec
    have hsum :
        ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
            (-1 : K) * x₃ (Fin.insertNth j false top4V) =
          ((∑ j : Fin 5, eval (linLower z j) C3) - eval (linLower z k) C3) +
            ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k, (-1 : K) * low3Forcing H z j := by
      have hcongr :
          ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
              (-1 : K) * x₃ (Fin.insertNth j false top4V) =
            ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
              (eval (linLower z j) C3 + (-1 : K) * low3Forcing H z j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hx₃_low j]; ring
      rw [hcongr, Finset.sum_add_distrib]
      have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin 5))
        (fun j ↦ eval (linLower z j) C3) (Finset.mem_univ k)
      linear_combination htot
    rw [hsum] at hrec
    unfold up3Forcing up3ForcingBilin linUpper
    change _ + _ + _ - (-∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
        (-1 : K) * low3Forcing H z j -
        bilinH H (fun v ↦ linSol z (Fin.insertNth k true v)) (up2Face H z k)) = 0
    linear_combination hrec
  have hi := hx₃_up i
  have h0_up := hx₃_up 0
  unfold defectEval deg3Forcing deg3ForcingBilin
  change eval (linLower z i) C3 - eval (linLower z 0) C3 -
      eval (linUpper z i) C3 + eval (linUpper z 0) C3 +
      (up3Forcing H z i - up3Forcing H z 0) = 0
  linear_combination h0_up - hi

/-! ### Bilinearity, functoriality, and quadratic expansion of `deg3Forcing` -/

theorem bilinH_add_left (H₁ H₂ : MvPolynomial (Vertex 4) R) (x y : Vertex 4 → R) :
    bilinH (H₁ + H₂) x y = bilinH H₁ x y + bilinH H₂ x y := by
  simp only [bilinH, map_add]; ring

theorem bilinH_C_mul_left (c : R) (H : MvPolynomial (Vertex 4) R) (x y : Vertex 4 → R) :
    bilinH (C c * H) x y = c * bilinH H x y := by
  simp only [bilinH, map_mul, eval_C]; ring

theorem bilinH_zero_left (x y : Vertex 4 → R) :
    bilinH (0 : MvPolynomial (Vertex 4) R) x y = 0 := by
  simp [bilinH]

theorem bilinH_add_right {H : MvPolynomial (Vertex 4) R} (hH : homogSqPart 2 H = H)
    (x y₁ y₂ : Vertex 4 → R) :
    bilinH H x (y₁ + y₂) = bilinH H x y₁ + bilinH H x y₂ := by
  rw [← hH]
  unfold bilinH homogSqPart
  simp only [eval_sum, eval_mul, eval_C, eval_prod, eval_X, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
  simp only [Finset.prod_pair hab, Pi.add_apply]
  ring

theorem bilinH_smul_right {H : MvPolynomial (Vertex 4) R} (hH : homogSqPart 2 H = H)
    (c : R) (x y : Vertex 4 → R) :
    bilinH H x (fun v ↦ c * y v) = c * bilinH H x y := by
  rw [← hH]
  unfold bilinH homogSqPart
  simp only [eval_sum, eval_mul, eval_C, eval_prod, eval_X, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
  simp only [Finset.prod_pair hab, Pi.add_apply]
  ring

theorem bilinH_zero_right (H : MvPolynomial (Vertex 4) R) (x : Vertex 4 → R) :
    bilinH H x 0 = -eval 0 H := by
  simp [bilinH]

theorem bilinH_zero_right_of_homog2 {H : MvPolynomial (Vertex 4) R} (hH : homogSqPart 2 H = H)
    (x : Vertex 4 → R) :
    bilinH H x 0 = 0 := by
  rw [bilinH_zero_right, ← hH]
  unfold homogSqPart
  simp only [eval_sum, eval_mul, eval_C, eval_prod, eval_X, Pi.zero_apply]
  have hzero : ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 2,
      H.coeff (sqExp S) * ∏ _v ∈ S, (0 : R) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    simp [Finset.prod_pair hab]
  rw [hzero, neg_zero]

theorem low2_add (H₁ H₂ : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (j : Fin 5) :
    low2 (H₁ + H₂) z j = low2 H₁ z j + low2 H₂ z j := by
  simp only [low2, map_add]; ring

theorem low2_C_mul (c : R) (H : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (j : Fin 5) :
    low2 (C c * H) z j = c * low2 H z j := by
  simp only [low2, map_mul, eval_C]; ring

theorem low2_zero (z : InitialData 4 R) (j : Fin 5) :
    low2 (0 : MvPolynomial (Vertex 4) R) z j = 0 := by
  simp [low2]

theorem ext2_add (H₁ H₂ : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (x : Vertex 5) :
    ext2 (H₁ + H₂) z x = ext2 H₁ z x + ext2 H₂ z x := by
  unfold ext2; split_ifs <;> simp [low2_add]

theorem ext2_C_mul (c : R) (H : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (x : Vertex 5) :
    ext2 (C c * H) z x = c * ext2 H z x := by
  unfold ext2; split_ifs <;> simp [low2_C_mul]

theorem ext2_zero (z : InitialData 4 R) (x : Vertex 5) :
    ext2 (0 : MvPolynomial (Vertex 4) R) z x = 0 := by
  unfold ext2; split_ifs <;> simp [low2_zero]

theorem up2Face_add (H₁ H₂ : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    up2Face (H₁ + H₂) z i = up2Face H₁ z i + up2Face H₂ z i := by
  funext v
  unfold up2Face
  by_cases hv : v = top4V
  · subst hv
    simp only [Function.update_self, Pi.add_apply, ext2_add, mul_add, Finset.sum_add_distrib,
      map_add]
    ring
  · simp only [Function.update_of_ne hv, Pi.add_apply, ext2_add]

theorem up2Face_C_mul (c : R) (H : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    up2Face (C c * H) z i = fun v ↦ c * up2Face H z i v := by
  funext v
  unfold up2Face
  by_cases hv : v = top4V
  · subst hv
    simp only [Function.update_self, ext2_C_mul, map_mul, eval_C]
    have hsum :
        ∑ w ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 w * (c * ext2 H z (Fin.insertNth i true w)) =
          c * ∑ w ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            g4 w * ext2 H z (Fin.insertNth i true w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hsum]; ring
  · simp only [Function.update_of_ne hv, ext2_C_mul]

theorem up2Face_zero (z : InitialData 4 R) (i : Fin 5) :
    up2Face (0 : MvPolynomial (Vertex 4) R) z i = 0 := by
  funext v
  unfold up2Face
  by_cases hv : v = top4V
  · subst hv; simp [ext2_zero]
  · simp [Function.update_of_ne hv, ext2_zero]

theorem deg3ForcingBilin_add_left (H₁ H₁' H₂ : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (i : Fin 5) :
    deg3ForcingBilin (H₁ + H₁') H₂ z i =
      deg3ForcingBilin H₁ H₂ z i + deg3ForcingBilin H₁' H₂ z i := by
  simp only [deg3ForcingBilin, up3ForcingBilin, low3ForcingBilin, bilinH_add_left, neg_add,
    mul_add, Finset.sum_add_distrib]
  ring

theorem deg3ForcingBilin_C_mul_left (c : R) (H₁ H₂ : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (i : Fin 5) :
    deg3ForcingBilin (C c * H₁) H₂ z i = c * deg3ForcingBilin H₁ H₂ z i := by
  simp only [deg3ForcingBilin, up3ForcingBilin, low3ForcingBilin, bilinH_C_mul_left]
  have hsum (k : Fin 5) :
      ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
          (-1 : R) * -(c * bilinH H₁ (linLower z j) (Function.update 0 top4V (low2 H₂ z j))) =
        c * ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
          (-1 : R) * -bilinH H₁ (linLower z j) (Function.update 0 top4V (low2 H₂ z j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum i, hsum 0]
  ring

theorem deg3ForcingBilin_zero_left (H₂ : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (i : Fin 5) :
    deg3ForcingBilin 0 H₂ z i = 0 := by
  simp [deg3ForcingBilin, up3ForcingBilin, low3ForcingBilin, bilinH_zero_left]

theorem deg3ForcingBilin_add_right {H₁ : MvPolynomial (Vertex 4) R} (hH₁ : homogSqPart 2 H₁ = H₁)
    (H₂ H₂' : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    deg3ForcingBilin H₁ (H₂ + H₂') z i =
      deg3ForcingBilin H₁ H₂ z i + deg3ForcingBilin H₁ H₂' z i := by
  have hupd (j : Fin 5) :
      Function.update (0 : Vertex 4 → R) top4V (low2 (H₂ + H₂') z j) =
        Function.update (0 : Vertex 4 → R) top4V (low2 H₂ z j) +
        Function.update (0 : Vertex 4 → R) top4V (low2 H₂' z j) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [low2_add]
    · simp [Function.update_of_ne hv]
  simp only [deg3ForcingBilin, up3ForcingBilin, low3ForcingBilin, hupd, up2Face_add,
    bilinH_add_right hH₁, neg_add, mul_add, Finset.sum_add_distrib]
  ring

theorem deg3ForcingBilin_C_mul_right {H₁ : MvPolynomial (Vertex 4) R} (hH₁ : homogSqPart 2 H₁ = H₁)
    (c : R) (H₂ : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    deg3ForcingBilin H₁ (C c * H₂) z i = c * deg3ForcingBilin H₁ H₂ z i := by
  have hupd (j : Fin 5) :
      Function.update (0 : Vertex 4 → R) top4V (low2 (C c * H₂) z j) =
        fun v ↦ c * Function.update (0 : Vertex 4 → R) top4V (low2 H₂ z j) v := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [low2_C_mul]
    · simp [Function.update_of_ne hv]
  simp only [deg3ForcingBilin, up3ForcingBilin, low3ForcingBilin, hupd, up2Face_C_mul,
    bilinH_smul_right hH₁]
  have hsum (k : Fin 5) :
      ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
          (-1 : R) * -(c * bilinH H₁ (linLower z j) (Function.update 0 top4V (low2 H₂ z j))) =
        c * ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase k,
          (-1 : R) * -bilinH H₁ (linLower z j) (Function.update 0 top4V (low2 H₂ z j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum i, hsum 0]
  ring

theorem deg3ForcingBilin_zero_right {H₁ : MvPolynomial (Vertex 4) R} (hH₁ : homogSqPart 2 H₁ = H₁)
    (z : InitialData 4 R) (i : Fin 5) :
    deg3ForcingBilin H₁ 0 z i = 0 := by
  have hupd (j : Fin 5) : Function.update (0 : Vertex 4 → R) top4V (low2 0 z j) = 0 := by
    funext v; by_cases hv : v = top4V <;> simp [hv, low2_zero]
  simp [deg3ForcingBilin, up3ForcingBilin, low3ForcingBilin, hupd, up2Face_zero,
    bilinH_zero_right_of_homog2 hH₁]

theorem deg3ForcingBilin_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Vertex 4) R) (H₂ : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (i : Fin 5) :
    deg3ForcingBilin (∑ a ∈ s, f a) H₂ z i = ∑ a ∈ s, deg3ForcingBilin (f a) H₂ z i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deg3ForcingBilin_zero_left]
  | @insert a s ha ih => simp [Finset.sum_insert ha, deg3ForcingBilin_add_left, ih]

theorem deg3ForcingBilin_sum_right {ι : Type*} (s : Finset ι)
    {H₁ : MvPolynomial (Vertex 4) R} (hH₁ : homogSqPart 2 H₁ = H₁)
    (f : ι → MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    deg3ForcingBilin H₁ (∑ b ∈ s, f b) z i = ∑ b ∈ s, deg3ForcingBilin H₁ (f b) z i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deg3ForcingBilin_zero_right hH₁]
  | @insert b s hb ih => simp [Finset.sum_insert hb, deg3ForcingBilin_add_right hH₁, ih]

/-- Functoriality of `deg3ForcingBilin` under ring homomorphisms `φ : R →+* S`. -/
theorem deg3ForcingBilin_map {S : Type*} [CommRing S] (φ : R →+* S)
    (H₁ H₂ : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    deg3ForcingBilin (MvPolynomial.map φ H₁) (MvPolynomial.map φ H₂) (fun v ↦ φ (z v)) i =
      φ (deg3ForcingBilin H₁ H₂ z i) := by
  have heval (P : MvPolynomial (Vertex 4) R) (f : Vertex 4 → R) :
      eval (fun v ↦ φ (f v)) (MvPolynomial.map φ P) = φ (eval f P) :=
    eval_map_comp φ f P
  have hbilin (P : MvPolynomial (Vertex 4) R) (x y : Vertex 4 → R) :
      bilinH (MvPolynomial.map φ P) (fun v ↦ φ (x v)) (fun v ↦ φ (y v)) = φ (bilinH P x y) := by
    unfold bilinH
    have hadd : (fun v ↦ φ (x v)) + (fun v ↦ φ (y v)) = fun v ↦ φ ((x + y) v) := by
      funext v; simp [Pi.add_apply]
    rw [hadd, heval, heval, heval, map_sub, map_sub]
  have hL (j : Fin 5) : linLower (fun v ↦ φ (z v)) j = fun v ↦ φ (linLower z j v) :=
    funext fun v ↦ linLower_map φ z j v
  have hU (j : Fin 5) : linUpper (fun v ↦ φ (z v)) j = fun v ↦ φ (linUpper z j v) :=
    funext fun v ↦ linUpper_map φ z j v
  have hlow2 (j : Fin 5) :
      low2 (MvPolynomial.map φ H₂) (fun v ↦ φ (z v)) j = φ (low2 H₂ z j) := by
    simp only [low2, hL j, heval, map_neg]
  have hext2 (x : Vertex 5) :
      ext2 (MvPolynomial.map φ H₂) (fun v ↦ φ (z v)) x = φ (ext2 H₂ z x) := by
    unfold ext2; split_ifs <;> simp [hlow2]
  have hup2 (k : Fin 5) :
      up2Face (MvPolynomial.map φ H₂) (fun v ↦ φ (z v)) k = fun v ↦ φ (up2Face H₂ z k v) := by
    funext v
    unfold up2Face
    by_cases hv : v = top4V
    · subst hv
      simp only [Function.update_self, hext2, hU k, heval, map_sub, map_neg, map_sum, map_mul,
        g4_map]
    · simp only [Function.update_of_ne hv, hext2]
  have hlow3 (j : Fin 5) :
      low3ForcingBilin (MvPolynomial.map φ H₁) (MvPolynomial.map φ H₂) (fun v ↦ φ (z v)) j =
        φ (low3ForcingBilin H₁ H₂ z j) := by
    unfold low3ForcingBilin
    have hupd : Function.update (0 : Vertex 4 → S) top4V (φ (low2 H₂ z j)) =
        fun v ↦ φ (Function.update (0 : Vertex 4 → R) top4V (low2 H₂ z j) v) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [Function.update_of_ne hv]
    rw [hL j, hlow2 j, hupd, hbilin, map_neg]
  have hup3 (k : Fin 5) :
      up3ForcingBilin (MvPolynomial.map φ H₁) (MvPolynomial.map φ H₂) (fun v ↦ φ (z v)) k =
        φ (up3ForcingBilin H₁ H₂ z k) := by
    unfold up3ForcingBilin
    simp only [hlow3, hU k, hup2 k, hbilin, map_sub, map_neg, map_sum, map_mul, map_one]
  simp only [deg3ForcingBilin, hup3, map_sub]

/-- **Quadraticity of `deg3Forcing`:** on any linear combination `∑ a, C (u a) * B a` of
homogeneous squarefree quadratics `B a`, `deg3Forcing` is an explicit quadratic form in `u`. -/
theorem deg3Forcing_sum_C_mul {ι : Type*} [Fintype ι]
    (B : ι → MvPolynomial (Vertex 4) R) (hB : ∀ a, homogSqPart 2 (B a) = B a)
    (u : ι → R) (z : InitialData 4 R) (i : Fin 5) :
    deg3Forcing (∑ a : ι, C (u a) * B a) z i =
      ∑ a : ι, ∑ b : ι, (u a * u b) * deg3ForcingBilin (B a) (B b) z i := by
  unfold deg3Forcing
  rw [deg3ForcingBilin_sum_left]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [deg3ForcingBilin_C_mul_left, deg3ForcingBilin_sum_right _ (hB a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [deg3ForcingBilin_C_mul_right (hB a)]
  ring

/-- Symmetrized upper-triangular (`a ≤ b`) quadratic expansion of `deg3Forcing` for an integer
basis `B : ι → MvPolynomial (Vertex 4) ℤ` and integer initial data `z : InitialData 4 ℤ`. -/
theorem deg3Forcing_sum_C_mul_int {ι : Type*} [Fintype ι] [LinearOrder ι]
    (B : ι → MvPolynomial (Vertex 4) ℤ) (hB : ∀ a, homogSqPart 2 (B a) = B a)
    (u : ι → R) (z : InitialData 4 ℤ) (i : Fin 5) :
    deg3Forcing (∑ a : ι, C (u a) * MvPolynomial.map (Int.castRingHom R) (B a))
        (fun v ↦ (z v : R)) i =
      ∑ a : ι, ∑ b ∈ Finset.univ.filter (fun b : ι ↦ a ≤ b),
        (u a * u b) *
          ((if a = b then deg3ForcingBilin (R := ℤ) (B a) (B a) z i
            else deg3ForcingBilin (R := ℤ) (B a) (B b) z i +
              deg3ForcingBilin (R := ℤ) (B b) (B a) z i : ℤ) : R) := by
  have hBmap (a : ι) :
      homogSqPart 2 (MvPolynomial.map (Int.castRingHom R) (B a)) =
        MvPolynomial.map (Int.castRingHom R) (B a) := by
    have hmap : homogSqPart 2 (MvPolynomial.map (Int.castRingHom R) (B a)) =
        MvPolynomial.map (Int.castRingHom R) (homogSqPart 2 (B a)) := by
      unfold homogSqPart
      simp only [map_sum, map_mul, map_C, map_prod, map_X, coeff_map]
    rw [hmap, hB a]
  rw [deg3Forcing_sum_C_mul _ hBmap u (fun v ↦ (z v : R)) i]
  have hcast (a b : ι) :
      deg3ForcingBilin (MvPolynomial.map (Int.castRingHom R) (B a))
        (MvPolynomial.map (Int.castRingHom R) (B b)) (fun v ↦ (z v : R)) i =
        (deg3ForcingBilin (R := ℤ) (B a) (B b) z i : R) :=
    deg3ForcingBilin_map (Int.castRingHom R) (B a) (B b) z i
  simp_rw [hcast]
  let c : ι → ι → R := fun a b ↦ (deg3ForcingBilin (R := ℤ) (B a) (B b) z i : R)
  have hrhs :
      ∑ a : ι, ∑ b ∈ Finset.univ.filter (fun b : ι ↦ a ≤ b),
        (u a * u b) *
          ((if a = b then deg3ForcingBilin (R := ℤ) (B a) (B a) z i
            else deg3ForcingBilin (R := ℤ) (B a) (B b) z i +
              deg3ForcingBilin (R := ℤ) (B b) (B a) z i : ℤ) : R) =
      ∑ a : ι, ∑ b ∈ Finset.univ.filter (fun b : ι ↦ a ≤ b),
        u a * u b * (if a = b then c a a else c a b + c b a) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a = b <;> simp [hab, c]
  rw [hrhs]
  change ∑ a : ι, ∑ b : ι, u a * u b * c a b = _
  -- Split `∑_{a, b}` into `a ≤ b` and `b < a`, then swap indices in the `b < a` part.
  have hsplit (a : ι) :
      ∑ b : ι, u a * u b * c a b =
        (∑ b ∈ Finset.univ.filter (fun b : ι ↦ a ≤ b), u a * u b * c a b) +
        (∑ b ∈ Finset.univ.filter (fun b : ι ↦ b < a), u a * u b * c a b) := by
    rw [← Finset.sum_union]
    · congr 1; ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (le_or_gt a b).symm.imp id id |> fun h ↦ by simpa [or_comm] using h
    · rw [Finset.disjoint_left]
      intro b h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact (not_le_of_gt h2.2) h1.2
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      ∑ a : ι, ∑ b ∈ Finset.univ.filter (fun b : ι ↦ b < a), u a * u b * c a b =
        ∑ a : ι, ∑ b ∈ Finset.univ.filter (fun b : ι ↦ a ≤ b),
          if a = b then 0 else u a * u b * c b a := by
    have h1 : ∀ a : ι,
        ∑ b ∈ Finset.univ.filter (fun b : ι ↦ b < a), u a * u b * c a b =
          ∑ b : ι, if b < a then u a * u b * c a b else 0 := fun a ↦
      Finset.sum_filter _ _
    have h2 : ∀ a : ι,
        ∑ b ∈ Finset.univ.filter (fun b : ι ↦ a ≤ b),
            (if a = b then 0 else u a * u b * c b a) =
          ∑ b : ι, if a < b then u a * u b * c b a else 0 := by
      intro a
      rw [← Finset.sum_filter (p := fun b : ι ↦ a < b)]
      symm
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a = b
      · subst hab; simp
      · by_cases hle : a ≤ b
        · have hlt : a < b := lt_of_le_of_ne hle hab
          simp [hab, hle, hlt]
        · have hnotlt : ¬ a < b := fun h ↦ hle (le_of_lt h)
          simp [hle, hnotlt]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]; ring

end Deg3Forcing

/-! ## Low-degree Möbius expansion -/

section MobiusLowDegrees

variable {R : Type*} [CommRing R]

/-- The degree-2 Möbius generator `∑_{|S|=2} (∑_{v ∈ S} g4 v) ∏_{v ∈ S} X_v`. -/
noncomputable def M_poly : MvPolynomial (Vertex 4) R :=
  ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 2,
    C (∑ v ∈ S, g4 v) * ∏ v ∈ S, X v

/-- The degree-3 Möbius generator `∑_{|S|=3} (∑_{v ∈ S} g4 v) ∏_{v ∈ S} X_v`. -/
noncomputable def CM_poly : MvPolynomial (Vertex 4) R :=
  ∑ S ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 3,
    C (∑ v ∈ S, g4 v) * ∏ v ∈ S, X v

private theorem coeff_M_poly_sqExp {U : Finset (Vertex 4)} (hU : U.card = 2) :
    (M_poly (R := R)).coeff (sqExp U) = ∑ v ∈ U, g4 v := by
  classical
  unfold M_poly
  rw [coeff_sum]
  simp only [coeff_C_mul, ← monomial_sqExp, coeff_monomial]
  rw [Finset.sum_eq_single U]
  · simp
  · intro S _ hSU
    have hne : sqExp S ≠ sqExp U := fun h ↦ hSU (sqExp_injective h)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hU⟩) hnot

private theorem coeff_CM_poly_sqExp {U : Finset (Vertex 4)} (hU : U.card = 3) :
    (CM_poly (R := R)).coeff (sqExp U) = ∑ v ∈ U, g4 v := by
  classical
  unfold CM_poly
  rw [coeff_sum]
  simp only [coeff_C_mul, ← monomial_sqExp, coeff_monomial]
  rw [Finset.sum_eq_single U]
  · simp
  · intro S _ hSU
    have hne : sqExp S ≠ sqExp U := fun h ↦ hSU (sqExp_injective h)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hU⟩) hnot

private theorem coeff_elemSymSigned_sqExp (d : ℕ) {U : Finset (Vertex 4)} (hU : U.card = d) :
    (elemSymSigned (n := 4) (R := R) d).coeff (sqExp U) = ∏ v ∈ U, g4 v := by
  classical
  unfold elemSymSigned
  rw [coeff_sum]
  have hterm (S : Finset (Vertex 4)) :
      (∏ v ∈ S, (C (altSign R v) * X v : MvPolynomial (Vertex 4) R)).coeff (sqExp U) =
        if S = U then ∏ v ∈ S, g4 v else 0 := by
    rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, ← monomial_sqExp, coeff_monomial]
    by_cases h : S = U
    · subst h; simp [g4]
    · have hne : sqExp S ≠ sqExp U := fun heq ↦ h (sqExp_injective heq)
      simp [h, hne]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S, Finset.sum_eq_single U]
  · simp
  · intro S _ hSU; simp [hSU]
  · intro hnot
    exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hU⟩) hnot

private theorem elemSymSigned_eq_homogSqPart (d : ℕ) :
    homogSqPart d (elemSymSigned (n := 4) (R := R) d) = elemSymSigned (n := 4) (R := R) d := by
  unfold homogSqPart elemSymSigned
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  change C ((elemSymSigned (n := 4) (R := R) d).coeff (sqExp S)) * ∏ v ∈ S, X v = _
  rw [coeff_elemSymSigned_sqExp d hcard, Finset.prod_mul_distrib, map_prod]

private theorem sqExp_empty {σ : Type*} : sqExp (∅ : Finset σ) = 0 := by
  classical
  ext v; simp [sqExp_apply]

private theorem mobiusTransform_low_deg0 {P : MvPolynomial (Vertex 4) R} (t : R)
    (h0 : eval 0 P = 0) :
    eval 0 (mobiusTransform (-t) P) = 0 := by
  rw [eval_zero_eq_coeff_zero] at h0 ⊢
  rw [← sqExp_empty, coeff_mobiusTransform_sqExp]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self,
    pow_zero, mul_one, sqExp_empty, h0]

private theorem mobiusTransform_low_deg1 {P : MvPolynomial (Vertex 4) R} (t : R)
    (h0 : eval 0 P = 0) (hg : ∀ v, eval 0 (pderiv v P) = g4 v) (v : Vertex 4) :
    eval 0 (pderiv v (mobiusTransform (-t) P)) = g4 v := by
  have hc0 : P.coeff (sqExp (∅ : Finset (Vertex 4))) = 0 := by
    rw [eval_zero_eq_coeff_zero] at h0; simpa [sqExp] using h0
  have hc1 : P.coeff (sqExp ({v} : Finset (Vertex 4))) = g4 v := by
    rw [← eval_zero_pderiv_eq_coeff_single, hg v]
  rw [eval_zero_pderiv_eq_coeff_single, coeff_mobiusTransform_sqExp]
  have hpow : ({v} : Finset (Vertex 4)).powerset = {∅, {v}} := by
    ext S; simp [Finset.mem_powerset, Finset.subset_singleton_iff]
  rw [hpow, Finset.sum_pair (Finset.empty_ne_singleton v)]
  simp [hc0, hc1]

private theorem mobiusTransform_low_deg2 {P : MvPolynomial (Vertex 4) R} (t : R)
    (h0 : eval 0 P = 0) (hg : ∀ v, eval 0 (pderiv v P) = g4 v)
    (h2 : homogSqPart 2 P = C t * M_poly) :
    homogSqPart 2 (mobiusTransform (-t) P) = 0 := by
  have hc0 : P.coeff (sqExp (∅ : Finset (Vertex 4))) = 0 := by
    rw [eval_zero_eq_coeff_zero] at h0; simpa [sqExp] using h0
  have hc1 (v : Vertex 4) : P.coeff (sqExp ({v} : Finset (Vertex 4))) = g4 v := by
    rw [← eval_zero_pderiv_eq_coeff_single, hg v]
  have hc2 {S : Finset (Vertex 4)} (hS : S.card = 2) :
      P.coeff (sqExp S) = t * ∑ v ∈ S, g4 v := by
    have h := congrArg (fun Q : MvPolynomial (Vertex 4) R ↦ Q.coeff (sqExp S)) h2
    rw [coeff_homogSqPart_sqExp, ite_eq_left hS, coeff_C_mul, coeff_M_poly_sqExp hS] at h
    exact h
  unfold homogSqPart
  refine Finset.sum_eq_zero fun U hU ↦ ?_
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hU).2
  have hpow : ({a, b} : Finset (Vertex 4)).powerset = {∅, {a}, {b}, {a, b}} := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hS
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx ↦ by simpa using hS hx, fun hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
      · right; left; ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ ha⟩
        rcases Finset.mem_insert.mp (hS hx) with rfl | hxb
        · rfl
        · exact absurd (Finset.mem_singleton.mp hxb ▸ hx) hb
      · right; right; left; ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hb⟩
        rcases Finset.mem_insert.mp (hS hx) with rfl | hxb
        · exact absurd hx ha
        · exact Finset.mem_singleton.mp hxb
      · left; ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        rcases Finset.mem_insert.mp (hS hx) with rfl | hxb
        · exact ha hx
        · exact hb (Finset.mem_singleton.mp hxb ▸ hx)
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hcoeff : (mobiusTransform (-t) P).coeff (sqExp ({a, b} : Finset (Vertex 4))) = 0 := by
    rw [coeff_mobiusTransform_sqExp, hpow]
    have hcard : ({a, b} : Finset (Vertex 4)).card = 2 := Finset.card_pair hab
    have hne1 : (∅ : Finset (Vertex 4)) ∉ ({ {a}, {b}, {a, b} } : Finset (Finset (Vertex 4))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Finset.empty_ne_singleton a, Finset.empty_ne_singleton b,
        fun h ↦ (Finset.notMem_empty a) (h ▸ Finset.mem_insert_self a {b})⟩
    have hne2 : ({a} : Finset (Vertex 4)) ∉ ({ {b}, {a, b} } : Finset (Finset (Vertex 4))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ hab (Finset.singleton_injective h), fun h ↦ ?_⟩
      have := congrArg Finset.card h
      simp [hcard] at this
    have hne3 : ({b} : Finset (Vertex 4)) ≠ ({a, b} : Finset (Vertex 4)) := by
      intro h
      have := congrArg Finset.card h
      simp [hcard] at this
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
    simp only [hc0, hc1 a, hc1 b, hc2 hcard, hcard, Finset.card_empty, Finset.card_singleton,
      Finset.sum_pair hab, Nat.sub_self, pow_zero]
    ring
  rw [hcoeff, map_zero, zero_mul]

private theorem mobiusTransform_low_deg3 {P : MvPolynomial (Vertex 4) R} (t κ : R)
    (h0 : eval 0 P = 0) (hg : ∀ v, eval 0 (pderiv v P) = g4 v)
    (h2 : homogSqPart 2 P = C t * M_poly)
    (h3 : homogSqPart 3 P = C (t ^ 2) * CM_poly + C κ * elemSymSigned 3) :
    homogSqPart 3 (mobiusTransform (-t) P) = C κ * elemSymSigned 3 := by
  have hc0 : P.coeff (sqExp (∅ : Finset (Vertex 4))) = 0 := by
    rw [eval_zero_eq_coeff_zero] at h0; simpa [sqExp] using h0
  have hc1 (v : Vertex 4) : P.coeff (sqExp ({v} : Finset (Vertex 4))) = g4 v := by
    rw [← eval_zero_pderiv_eq_coeff_single, hg v]
  have hc2 {S : Finset (Vertex 4)} (hS : S.card = 2) :
      P.coeff (sqExp S) = t * ∑ v ∈ S, g4 v := by
    have h := congrArg (fun Q : MvPolynomial (Vertex 4) R ↦ Q.coeff (sqExp S)) h2
    rw [coeff_homogSqPart_sqExp, ite_eq_left hS, coeff_C_mul, coeff_M_poly_sqExp hS] at h
    exact h
  have hc3 {S : Finset (Vertex 4)} (hS : S.card = 3) :
      P.coeff (sqExp S) = t ^ 2 * (∑ v ∈ S, g4 v) + κ * ∏ v ∈ S, g4 v := by
    have h := congrArg (fun Q : MvPolynomial (Vertex 4) R ↦ Q.coeff (sqExp S)) h3
    rw [coeff_homogSqPart_sqExp, ite_eq_left hS, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_C_mul, coeff_C_mul, coeff_CM_poly_sqExp hS, coeff_elemSymSigned_sqExp 3 hS] at h
    exact h
  rw [← elemSymSigned_eq_homogSqPart 3, ← homogSqPart_C_mul]
  unfold homogSqPart
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hcardU : U.card = 3 := (Finset.mem_powersetCard.mp hU).2
  have hcoeff :
      (mobiusTransform (-t) P).coeff (sqExp U) =
        (C κ * elemSymSigned (n := 4) (R := R) 3).coeff (sqExp U) := by
    rw [coeff_C_mul, coeff_elemSymSigned_sqExp 3 hcardU, coeff_mobiusTransform_sqExp]
    have hpart : U.powerset = (Finset.range 4).biUnion (fun k ↦ U.powersetCard k) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · intro hSU
        exact ⟨S.card, by have := Finset.card_le_card hSU; omega, hSU, rfl⟩
      · rintro ⟨_, _, hSU, _⟩; exact hSU
    have hdisj : Set.PairwiseDisjoint (Finset.range 4 : Set ℕ) (fun k ↦ U.powersetCard k) := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    rw [hpart, Finset.sum_biUnion hdisj]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0_sum : ∑ S ∈ U.powersetCard 0, P.coeff (sqExp S) * (-t) ^ (U.card - S.card) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hS).2
      rw [hS0, hc0, zero_mul]
    have h1_sum : ∑ S ∈ U.powersetCard 1, P.coeff (sqExp S) * (-t) ^ (U.card - S.card) =
        (∑ v ∈ U, g4 v) * t ^ 2 := by
      rw [Finset.sum_mul]
      symm
      refine Finset.sum_bij (fun v _ ↦ ({v} : Finset (Vertex 4)))
        (fun v hv ↦ Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hv,
          Finset.card_singleton v⟩)
        (fun v₁ _ v₂ _ h ↦ Finset.singleton_injective h)
        (fun S hS ↦ ?_) (fun v _ ↦ ?_)
      · obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp hS
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hSc
        exact ⟨v, Finset.singleton_subset_iff.mp hSU, rfl⟩
      · simp only [hc1 v, hcardU, Finset.card_singleton, Nat.reduceSub]
        ring
    have h2_sum : ∑ S ∈ U.powersetCard 2, P.coeff (sqExp S) * (-t) ^ (U.card - S.card) =
        -2 * (∑ v ∈ U, g4 v) * t ^ 2 := by
      have hrew : ∑ S ∈ U.powersetCard 2, P.coeff (sqExp S) * (-t) ^ (U.card - S.card) =
          (-t ^ 2) * ∑ S ∈ U.powersetCard 2, ∑ v ∈ S, g4 v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSc : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
        rw [hc2 hSc, hcardU, hSc]
        ring
      rw [hrew]
      have hbij : ∑ S ∈ U.powersetCard 2, ∑ v ∈ S, g4 (R := R) v = 2 * ∑ v ∈ U, g4 (R := R) v := by
        have hcomp : ∑ S ∈ U.powersetCard 2, ∑ v ∈ S, g4 (R := R) v =
            ∑ w ∈ U, ∑ v ∈ U.erase w, g4 (R := R) v := by
          symm
          refine Finset.sum_bij (fun w _ ↦ U.erase w)
            (fun w hw ↦ Finset.mem_powersetCard.mpr ⟨Finset.erase_subset w U, by
              rw [Finset.card_erase_of_mem hw, hcardU]⟩)
            (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun S hS ↦ ?_) (fun _ _ ↦ rfl)
          · by_contra hne
            have hmem : w₂ ∈ U.erase w₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hw₂⟩
            rw [h] at hmem
            exact (Finset.notMem_erase w₂ U) hmem
          · obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp hS
            have hdiff : (U \ S).card = 1 := by
              rw [Finset.card_sdiff_of_subset hSU, hcardU, hSc]
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff
            have hwU : w ∈ U := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1
            refine ⟨w, hwU, ?_⟩
            ext x
            simp only [Finset.mem_erase]
            constructor
            · rintro ⟨hxw, hxU⟩
              by_contra hxS
              have hmem : x ∈ U \ S := Finset.mem_sdiff.mpr ⟨hxU, hxS⟩
              rw [hw, Finset.mem_singleton] at hmem
              exact hxw hmem
            · intro hxS
              refine ⟨?_, hSU hxS⟩
              intro hxw
              have hnotS := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2
              exact hnotS (hxw ▸ hxS)
        rw [hcomp]
        have hstep : ∑ w ∈ U, ∑ v ∈ U.erase w, g4 (R := R) v =
            ∑ w ∈ U, ((∑ v ∈ U, g4 (R := R) v) - g4 (R := R) w) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have h := Finset.add_sum_erase U (fun v ↦ g4 (R := R) v) hw
          linear_combination h
        rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, hcardU, nsmul_eq_mul]
        ring
      rw [hbij]
      ring
    have h3_sum : ∑ S ∈ U.powersetCard 3, P.coeff (sqExp S) * (-t) ^ (U.card - S.card) =
        t ^ 2 * (∑ v ∈ U, g4 v) + κ * ∏ v ∈ U, g4 v := by
      have hpow3 : U.powersetCard 3 = {U} := by
        ext S
        simp only [Finset.mem_powersetCard, Finset.mem_singleton]
        exact ⟨fun ⟨hSU, hSc⟩ ↦ Finset.eq_of_subset_of_card_le hSU (by omega),
          fun h ↦ by rw [h]; exact ⟨Finset.Subset.refl U, hcardU⟩⟩
      rw [hpow3, Finset.sum_singleton, hc3 hcardU, Nat.sub_self, pow_zero, mul_one]
    rw [h0_sum, h1_sum, h2_sum, h3_sum]
    ring
  rw [hcoeff]

/-- **Low-degree Möbius cancellation:** if `P` has `P(0) = 0`, `∇P(0) = g4`,
`homogSqPart 2 P = C t * M_poly`, and `homogSqPart 3 P = C (t ^ 2) * CM_poly + C κ * elemSymSigned 3`,
then `P' := mobiusTransform (-t) P` kills the degree-2 term and reduces the degree-3 term to
`C κ * elemSymSigned 3`. -/
theorem mobiusTransform_low_degrees {P : MvPolynomial (Vertex 4) R} (t κ : R)
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = g4 v)
    (h2 : homogSqPart 2 P = C t * M_poly)
    (h3 : homogSqPart 3 P = C (t ^ 2) * CM_poly + C κ * elemSymSigned 3) :
    let P' := mobiusTransform (-t) P
    eval 0 P' = 0 ∧
    (∀ v, eval 0 (pderiv v P') = g4 v) ∧
    homogSqPart 2 P' = 0 ∧
    homogSqPart 3 P' = C κ * elemSymSigned 3 :=
  ⟨mobiusTransform_low_deg0 t h0,
   mobiusTransform_low_deg1 t h0 hg,
   mobiusTransform_low_deg2 t h0 hg h2,
   mobiusTransform_low_deg3 t κ h0 hg h2 h3⟩

end MobiusLowDegrees

end IntegrableSystems.BHCC.AllMinusAllDeg
