module

public import IntegrableSystems.BHCC.ConjectureA.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Finite.Prod

/-!
# Forward triangular Möbius induction on equality hyperplanes

This file provides the general algebraic engine for proving nonvanishing of `upperA4` and
`solveDet4` on a single-equality hyperplane `H_{A=B} = {a | a A = a B}` of 5-cube initial data
over any infinite field `K`:

* `mobius_inj_of_solveDet4`: when `solveDet4 Q u f ≠ 0`, the solving map
  `t ↦ solve4 Q (update f u t)` is injective on the cofinite set where `slope4 Q (update f u t) ≠ 0`;
* `finite_slope4_update_eq_zero`, `finite_solveDet4_update_eq_zero`,
  `finite_eval_update_eq_zero`: cofinite nonvanishing of affine, quadratic, and general
  multivariate polynomial slices;
* `exists_on_eq_mul`, `exists_on_eq_finset`: combining finitely many individually nonvanishing
  polynomials on `{a | a A = a B}` into one simultaneous point;
* `exists_on_eq_triangular_upper4` and `exists_on_eq_three_upper`: **forward triangular Möbius
  induction** (4-step and 3-step) avoiding `{A, B}`, proving simultaneous nonvanishing of lower
  slopes, `solveDet4`, and an arbitrary nonzero polynomial test `G` on an upper face.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConjectureA

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Univariate cofinite nonvanishing lemmas -/

/-- Bilinear expansion of a multiaffine `Q` in `(top4V, u)`. -/
theorem multiAffine4_bilin {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {u : Cube.Vertex 4} (hu : u ≠ top4V) (f : Cube.Vertex 4 → K) (t z : K) :
    Q (update (update f top4V t) u z) =
      Q (update (update f top4V 0) u 0) +
        t * (Q (update (update f top4V 1) u 0) - Q (update (update f top4V 0) u 0)) +
        z * (Q (update (update f top4V 0) u 1) - Q (update (update f top4V 0) u 0)) +
        t * z * (Q (update (update f top4V 1) u 1) - Q (update (update f top4V 1) u 0) -
          Q (update (update f top4V 0) u 1) + Q (update (update f top4V 0) u 0)) := by
  have hz := hQ (update f top4V t) u z
  have ht (z' : K) := hQ (update f u z') top4V t
  simp only [update_comm hu] at hz ht
  rw [hz, ht 0, ht 1]
  ring

/-- **Injectivity of one-face Möbius solving**: if `solveDet4 Q u f ≠ 0`, then
`z ↦ solve4 Q (update f u z)` is injective on `{z | slope4 Q (update f u z) ≠ 0}`. -/
theorem mobius_inj_of_solveDet4 {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {u : Cube.Vertex 4} (hu : u ≠ top4V) {f : Cube.Vertex 4 → K}
    (hΔ : solveDet4 Q u f ≠ 0) {z₁ z₂ : K}
    (hs₁ : slope4 Q (update f u z₁) ≠ 0) (hs₂ : slope4 Q (update f u z₂) ≠ 0)
    (heq : solve4 Q (update f u z₁) = solve4 Q (update f u z₂)) : z₁ = z₂ := by
  by_contra hne
  set r := solve4 Q (update f u z₁)
  have hr₁ : Q (update (update f top4V r) u z₁) = 0 := by
    rw [← update_comm hu]
    exact (solve4_spec hQ (update f u z₁) hs₁ r).2 rfl
  have hr₂ : Q (update (update f top4V r) u z₂) = 0 := by
    rw [← update_comm hu]
    exact (solve4_spec hQ (update f u z₂) hs₂ r).2 heq
  have hlin (z : K) : Q (update (update f top4V r) u z) =
      Q (update (update f top4V r) u 0) +
        z * (Q (update (update f top4V r) u 1) - Q (update (update f top4V r) u 0)) := by
    have := hQ (update f top4V r) u z
    linear_combination this
  have hdiff : Q (update (update f top4V r) u 1) - Q (update (update f top4V r) u 0) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination (hlin z₁).symm.trans hr₁ - ((hlin z₂).symm.trans hr₂)
  have hg0 : Q (update (update f top4V r) u 0) = 0 := by
    linear_combination (hlin z₁).symm.trans hr₁ - z₁ * hdiff
  have hg1 : Q (update (update f top4V r) u 1) = 0 := by
    linear_combination hg0 + hdiff
  have h0 := multiAffine4_bilin hQ hu f r 0
  have h1 := multiAffine4_bilin hQ hu f r 1
  rw [hg0] at h0
  rw [hg1] at h1
  apply hΔ
  unfold solveDet4
  set a := Q (update (update f top4V 0) u 0)
  set b := Q (update (update f top4V 1) u 0)
  set c := Q (update (update f top4V 0) u 1)
  set d := Q (update (update f top4V 1) u 1)
  have h0' : a + r * (b - a) = 0 := by linear_combination -h0
  have h1' : c + r * (d - c) = 0 := by linear_combination -h1
  linear_combination (d - c) * h0' - (b - a) * h1'

/-- A nonzero affine function `z ↦ a + z * b` has at most one root (hence finitely many). -/
theorem finite_affine_roots {a b : K} (h : a ≠ 0 ∨ b ≠ 0) :
    {z : K | a + z * b = 0}.Finite := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := h.resolve_right (not_not.mpr rfl)
    have hempty : {z : K | a + z * 0 = 0} = ∅ := by ext z; simp [ha]
    rw [hempty]; exact Set.finite_empty
  · have hsub : {z : K | a + z * b = 0} ⊆ {-a / b} := by
      intro z hz
      simp only [Set.mem_ofPred_eq] at hz
      simp only [Set.mem_singleton_iff]
      field_simp [hb]
      linear_combination hz
    exact (Set.finite_singleton _).subset hsub

/-- When `solveDet4 Q u f ≠ 0`, `slope4 Q (update f u z) = 0` holds for at most one `z : K`. -/
theorem finite_slope4_update_eq_zero {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {u : Cube.Vertex 4} (hu : u ≠ top4V) {f : Cube.Vertex 4 → K} (hΔ : solveDet4 Q u f ≠ 0) :
    {z : K | slope4 Q (update f u z) = 0}.Finite := by
  have hlin (z : K) : slope4 Q (update f u z) =
      slope4 Q (update f u 0) + z * (slope4 Q (update f u 1) - slope4 Q (update f u 0)) := by
    unfold slope4
    rw [update_comm hu, update_comm hu, update_comm hu, update_comm hu, update_comm hu, update_comm hu]
    have h0 := multiAffine4_bilin hQ hu f 0 z
    have h1 := multiAffine4_bilin hQ hu f 1 z
    rw [h0, h1]; ring
  have hset : {z : K | slope4 Q (update f u z) = 0} =
      {z : K | slope4 Q (update f u 0) + z * (slope4 Q (update f u 1) - slope4 Q (update f u 0)) = 0} := by
    ext z; change slope4 Q (update f u z) = 0 ↔ _; rw [hlin z]; rfl
  rw [hset]
  refine finite_affine_roots ?_
  by_contra h
  push Not at h
  have hs0 : slope4 Q (update f u 0) = 0 := h.1
  have hs1 : slope4 Q (update f u 1) = 0 := by linear_combination h.2 + hs0
  apply hΔ
  unfold solveDet4
  unfold slope4 at hs0 hs1
  rw [update_comm hu, update_comm hu] at hs0 hs1
  have e0 : Q (update (update f top4V 1) u 0) = Q (update (update f top4V 0) u 0) := sub_eq_zero.mp hs0
  have e1 : Q (update (update f top4V 1) u 1) = Q (update (update f top4V 0) u 1) := sub_eq_zero.mp hs1
  rw [e0, e1]; ring

/-- For any multivariate polynomial `G`, if `MvPolynomial.eval f G ≠ 0`, then
`{t | MvPolynomial.eval (update f w t) G = 0}` is finite. -/
theorem finite_eval_update_eq_zero {σ : Type*} [DecidableEq σ] {G : MvPolynomial σ K}
    {f : σ → K} (hf : MvPolynomial.eval f G ≠ 0) (w : σ) :
    {t : K | MvPolynomial.eval (update f w t) G = 0}.Finite := by
  let p : Polynomial K := aeval (update (fun v ↦ Polynomial.C (f v)) w Polynomial.X) G
  have heval (t : K) : p.eval t = MvPolynomial.eval (update f w t) G := by
    have : (Polynomial.evalRingHom t).comp
        (aeval (update (fun v ↦ Polynomial.C (f v)) w Polynomial.X)).toRingHom =
        (MvPolynomial.eval (update f w t)) := by
      ext v
      · simp
      · by_cases hv : v = w
        · subst hv; simp
        · simp [hv]
    exact RingHom.congr_fun this G
  have hp_ne : p ≠ 0 := by
    intro h0
    apply hf
    have := heval (f w)
    rw [h0, Polynomial.eval_zero, update_eq_self] at this
    exact this.symm
  have hsub : {t : K | MvPolynomial.eval (update f w t) G = 0} ⊆ {t : K | p.IsRoot t} :=
    fun t ht ↦ by simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, heval] at ht ⊢; exact ht
  exact (Polynomial.finite_setOfPred_isRoot hp_ne).subset hsub

/-- If a polynomial `G : MvPolynomial σ K` is nonzero at `f`, then for any `w : σ` and any
injective map `φ : K → K` on a cofinite set `K \ B`, there are only finitely many `t ∉ B` with
`MvPolynomial.eval (update f w (φ t)) G = 0`. -/
theorem finite_preimage_eval_update_eq_zero {σ : Type*} [DecidableEq σ] {G : MvPolynomial σ K}
    {f : σ → K} (hf : MvPolynomial.eval f G ≠ 0) (w : σ) {B : Set K} {φ : K → K}
    (hinj : Set.InjOn φ Bᶜ) :
    {t : K | t ∉ B ∧ MvPolynomial.eval (update f w (φ t)) G = 0}.Finite := by
  have hfin : {r : K | MvPolynomial.eval (update f w r) G = 0}.Finite :=
    finite_eval_update_eq_zero hf w
  have heq : {t : K | t ∉ B ∧ MvPolynomial.eval (update f w (φ t)) G = 0} =
      Bᶜ ∩ φ ⁻¹' {r : K | MvPolynomial.eval (update f w r) G = 0} := by
    ext t; simp
  rw [heq]
  exact Set.Finite.of_finite_image (f := φ)
    (hfin.subset fun y ⟨x, ⟨_, hx⟩, hxy⟩ ↦ hxy ▸ hx) (hinj.mono Set.inter_subset_left)

/-- When `solveDet4 Q u f ≠ 0`, `solveDet4 Q u (update f w t) = 0` holds for only finitely many `t`. -/
theorem finite_solveDet4_update_eq_zero {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {u : Cube.Vertex 4} {f : Cube.Vertex 4 → K} (hΔ : solveDet4 Q u f ≠ 0) (w : Cube.Vertex 4) :
    {t : K | solveDet4 Q u (update f w t) = 0}.Finite := by
  let mv (a b : K) : MvPolynomial (Cube.Vertex 4) K :=
    homog4 Q (update (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K) top4V (C a)) u (C b)) 1
  let detMv : MvPolynomial (Cube.Vertex 4) K := mv 0 0 * mv 1 1 - mv 1 0 * mv 0 1
  have hev (g : Cube.Vertex 4 → K) : MvPolynomial.eval g detMv = solveDet4 Q u g := by
    have hmv (a b : K) : MvPolynomial.eval g (mv a b) = Q (update (update g top4V a) u b) := by
      simp only [mv, eval_homog4, Pi.one_apply, map_one]
      have h1 : (fun v ↦ MvPolynomial.eval g (update (update X top4V (C a)) u (C b) v)) =
          update (update g top4V a) u b := by
        funext v
        by_cases hvu : v = u
        · subst hvu; simp
        · by_cases hvt : v = top4V
          · subst hvt; simp [hvu]
          · simp [hvu, hvt]
      rw [h1]
      exact homog4_one hQ _
    simp only [detMv, map_sub, map_mul, hmv, solveDet4]
  have hf : MvPolynomial.eval f detMv ≠ 0 := by rw [hev]; exact hΔ
  simpa only [hev] using finite_eval_update_eq_zero hf w

/-! ## Equality hyperplane polynomial restriction -/

/-- Substitute `X B := X A` in a polynomial on `Cube.InitialVertex 4` (restriction to `H_{A=B}`). -/
noncomputable def restrictEq (A B : Cube.InitialVertex 4)
    (F : MvPolynomial (Cube.InitialVertex 4) K) : MvPolynomial (Cube.InitialVertex 4) K :=
  aeval (update (X : Cube.InitialVertex 4 → MvPolynomial (Cube.InitialVertex 4) K) B (X A)) F

theorem eval_restrictEq (A B : Cube.InitialVertex 4) (p : Cube.InitialData 4 K)
    (F : MvPolynomial (Cube.InitialVertex 4) K) :
    MvPolynomial.eval p (restrictEq A B F) = MvPolynomial.eval (update p B (p A)) F := by
  simp only [restrictEq, eval_aeval_eq]
  congr 2; funext v
  by_cases hv : v = B
  · subst hv; simp
  · simp [hv]

theorem restrictEq_ne_zero_iff [Infinite K] {A B : Cube.InitialVertex 4} (hAB : A ≠ B)
    (F : MvPolynomial (Cube.InitialVertex 4) K) :
    restrictEq A B F ≠ 0 ↔ ∃ p : Cube.InitialData 4 K, p A = p B ∧ MvPolynomial.eval p F ≠ 0 := by
  constructor
  · intro hne
    obtain ⟨p, hp⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
    rw [eval_restrictEq] at hp
    exact ⟨update p B (p A), by simp [hAB], hp⟩
  · rintro ⟨p, hpAB, hpF⟩ h0
    have := congrArg (MvPolynomial.eval p) h0
    rw [eval_restrictEq, map_zero, hpAB, update_eq_self] at this
    exact hpF this

/-- Combining two individually nonvanishing polynomials on `H_{A=B}` into one point. -/
theorem exists_on_eq_mul [Infinite K] {A B : Cube.InitialVertex 4} (hAB : A ≠ B)
    {F₁ F₂ : MvPolynomial (Cube.InitialVertex 4) K}
    (h1 : ∃ p : Cube.InitialData 4 K, p A = p B ∧ MvPolynomial.eval p F₁ ≠ 0)
    (h2 : ∃ p : Cube.InitialData 4 K, p A = p B ∧ MvPolynomial.eval p F₂ ≠ 0) :
    ∃ p : Cube.InitialData 4 K, p A = p B ∧
      MvPolynomial.eval p F₁ ≠ 0 ∧ MvPolynomial.eval p F₂ ≠ 0 := by
  have hr1 : restrictEq A B F₁ ≠ 0 := (restrictEq_ne_zero_iff hAB F₁).mpr h1
  have hr2 : restrictEq A B F₂ ≠ 0 := (restrictEq_ne_zero_iff hAB F₂).mpr h2
  have hrm : restrictEq A B (F₁ * F₂) ≠ 0 := by
    rw [restrictEq, map_mul]; exact mul_ne_zero hr1 hr2
  obtain ⟨p, hpAB, hpm⟩ := (restrictEq_ne_zero_iff hAB (F₁ * F₂)).mp hrm
  rw [map_mul] at hpm
  exact ⟨p, hpAB, left_ne_zero_of_mul hpm, right_ne_zero_of_mul hpm⟩

/-- Combining a finite indexed family of individually nonvanishing polynomials on `H_{A=B}`. -/
theorem exists_on_eq_finset [Infinite K] {A B : Cube.InitialVertex 4} (hAB : A ≠ B)
    {ι : Type*} (s : Finset ι) (F : ι → MvPolynomial (Cube.InitialVertex 4) K)
    (h : ∀ i ∈ s, ∃ p : Cube.InitialData 4 K, p A = p B ∧ MvPolynomial.eval p (F i) ≠ 0) :
    ∃ p : Cube.InitialData 4 K, p A = p B ∧ ∀ i ∈ s, MvPolynomial.eval p (F i) ≠ 0 := by
  have hprod : restrictEq A B (∏ i ∈ s, F i) ≠ 0 := by
    rw [restrictEq, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ (restrictEq_ne_zero_iff hAB (F i)).mpr (h i hi)
  obtain ⟨p, hpAB, hp⟩ := (restrictEq_ne_zero_iff hAB _).mp hprod
  rw [map_prod] at hp
  exact ⟨p, hpAB, fun i hi ↦ (Finset.prod_ne_zero_iff.mp hp) i hi⟩

/-! ## Polynomial representations of `slope4` and `solveDet4` on 4-cubes and 5-cube faces -/

/-- The 16-variable polynomial representing `slope4 Q f`. -/
noncomputable def slope4Poly (Q : (Cube.Vertex 4 → K) → K) : MvPolynomial (Cube.Vertex 4) K :=
  homog4 Q (update X top4V 1) 1 - homog4 Q (update X top4V 0) 1

theorem eval_slope4Poly {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (f : Cube.Vertex 4 → K) : MvPolynomial.eval f (slope4Poly Q) = slope4 Q f := by
  have hupd (c : K) : (fun v ↦ MvPolynomial.eval f
      (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K) top4V (C c) v)) =
      update f top4V c := by
    funext v; by_cases hv : v = top4V <;> simp [hv]
  unfold slope4Poly slope4
  rw [map_sub, eval_homog4, eval_homog4]
  simp only [Pi.one_apply, map_one]
  have h1 := hupd 1; have h0 := hupd 0
  simp only [map_one, map_zero] at h1 h0
  rw [h1, h0]
  congr 1
  · exact homog4_one hQ _
  · exact homog4_one hQ _

/-- `slope4Poly Q` is affine in every coordinate `w : Cube.Vertex 4`. -/
theorem slope4Poly_affine {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (w : Cube.Vertex 4) (g : Cube.Vertex 4 → K) (t : K) :
    MvPolynomial.eval (update g w t) (slope4Poly Q) =
      MvPolynomial.eval (update g w 0) (slope4Poly Q) +
        t * (MvPolynomial.eval (update g w 1) (slope4Poly Q) -
          MvPolynomial.eval (update g w 0) (slope4Poly Q)) := by
  rw [eval_slope4Poly hQ, eval_slope4Poly hQ, eval_slope4Poly hQ]
  by_cases hw : w = top4V
  · subst hw; simp [slope4]
  · unfold slope4
    rw [update_comm hw, update_comm hw, update_comm hw, update_comm hw,
      update_comm hw, update_comm hw, hQ (update g top4V 1) w t, hQ (update g top4V 0) w t]
    ring

/-- The 16-variable polynomial representing `solveDet4 Q u f`. -/
noncomputable def solveDet4Poly (Q : (Cube.Vertex 4 → K) → K) (u : Cube.Vertex 4) :
    MvPolynomial (Cube.Vertex 4) K :=
  let mv (a b : MvPolynomial (Cube.Vertex 4) K) :=
    homog4 Q (update (update X top4V a) u b) 1
  mv 0 0 * mv 1 1 - mv 1 0 * mv 0 1

theorem eval_solveDet4Poly {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (u : Cube.Vertex 4) (f : Cube.Vertex 4 → K) :
    MvPolynomial.eval f (solveDet4Poly Q u) = solveDet4 Q u f := by
  have hmv (a b : K) :
      MvPolynomial.eval f (homog4 Q (update (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K)
        top4V (C a)) u (C b)) 1) = Q (update (update f top4V a) u b) := by
    rw [eval_homog4]
    simp only [Pi.one_apply, map_one]
    have h1 : (fun v ↦ MvPolynomial.eval f (update (update X top4V (C a)) u (C b) v)) =
        update (update f top4V a) u b := by
      funext v
      by_cases hvu : v = u
      · subst hvu; simp
      · by_cases hvt : v = top4V
        · subst hvt; simp [hvu]
        · simp [hvu, hvt]
    rw [h1]
    exact homog4_one hQ _
  unfold solveDet4Poly solveDet4
  simp only [map_sub, map_mul]
  have h00 := hmv 0 0; have h11 := hmv 1 1; have h10 := hmv 1 0; have h01 := hmv 0 1
  simp only [map_zero, map_one] at h00 h11 h10 h01
  rw [h00, h11, h10, h01]

/-- The 26-variable polynomial representing `solveDet4 Q u (lower4 p j)`. -/
noncomputable def lowerDetPoly (Q : (Cube.Vertex 4 → K) → K) (j : Fin 5) (u : Cube.Vertex 4) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  let mv (a b : MvPolynomial (Cube.InitialVertex 4) K) :=
    homog4 Q (update (update (lowerVec4 0 j) top4V a) u b) 1
  mv 0 0 * mv 1 1 - mv 1 0 * mv 0 1

theorem eval_lowerDetPoly {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (j : Fin 5) (u : Cube.Vertex 4) (p : Cube.InitialData 4 K) :
    MvPolynomial.eval p (lowerDetPoly Q j u) = solveDet4 Q u (lower4 p j) := by
  have hmv (a b : K) :
      MvPolynomial.eval p (homog4 Q (update (update (lowerVec4 (K := K) 0 j) top4V (C a)) u (C b)) 1) =
        Q (update (update (lower4 p j) top4V a) u b) := by
    rw [eval_homog4]
    simp only [Pi.one_apply, map_one]
    have hlow := eval_lowerVec4 p (0 : MvPolynomial (Cube.InitialVertex 4) K) j
    rw [map_zero] at hlow
    have h1 : (fun v ↦ MvPolynomial.eval p (update (update (lowerVec4 0 j) top4V (C a)) u (C b) v)) =
        update (update (lower4 p j) top4V a) u b := by
      funext v
      by_cases hvu : v = u
      · subst hvu; simp
      · by_cases hvt : v = top4V
        · subst hvt; simp [hvu]
        · simp only [update_of_ne hvu, update_of_ne hvt]
          have := congrFun hlow v
          simpa [update_of_ne hvt] using this
    rw [h1]
    exact homog4_one hQ _
  unfold lowerDetPoly solveDet4
  simp only [map_sub, map_mul]
  have h00 := hmv 0 0; have h11 := hmv 1 1; have h10 := hmv 1 0; have h01 := hmv 0 1
  simp only [map_zero, map_one] at h00 h11 h10 h01
  rw [h00, h11, h10, h01]

/-! ## Forward triangular Möbius induction on `H_{A=B}` -/

/-- Helper: updating `p` at `w : Cube.InitialVertex 4` with `w.1 j = false` updates `lower4 p j`
at `Fin.removeNth j w.1`. -/
theorem lower4_update_initial (p : Cube.InitialData 4 K) (w : Cube.InitialVertex 4) (t : K)
    (j : Fin 5) (hwj : w.1 j = false) :
    lower4 (update p w t) j = update (lower4 p j) (Fin.removeNth j w.1) t := by
  funext v
  by_cases hv : v = Fin.removeNth j w.1
  · subst hv
    rw [update_self]
    have hins : (Fin.insertNth j false (Fin.removeNth j w.1) : Cube.Vertex 5) = w.1 := by
      rw [← hwj, Fin.insertNth_self_removeNth]
    simp only [lower4, ext0, hins, w.2, dite_true, update_self]
  · rw [update_of_ne hv]
    have hne : (Fin.insertNth j false v : Cube.Vertex 5) ≠ w.1 := fun h ↦
      hv (by rw [← h, Fin.removeNth_insertNth])
    simp only [lower4, ext0]
    split_ifs with h
    · exact update_of_ne (fun heq ↦ hne (congrArg Subtype.val heq)) _ _
    · rfl

/-- Helper: updating `p` at `w : Cube.InitialVertex 4` with `w.1 j = true` does NOT change `lower4 p j`. -/
theorem lower4_update_of_true (p : Cube.InitialData 4 K) (w : Cube.InitialVertex 4) (t : K)
    (j : Fin 5) (hwj : w.1 j = true) :
    lower4 (update p w t) j = lower4 p j := by
  funext v
  have hne : (Fin.insertNth j false v : Cube.Vertex 5) ≠ w.1 := fun h ↦ by
    have := congrFun h j
    simp [hwj] at this
  simp only [lower4, ext0]
  split_ifs with h
  · exact update_of_ne (fun heq ↦ hne (congrArg Subtype.val heq)) _ _
  · rfl

/-- Helper: if `w.1 j = false`, then `Fin.removeNth j w.1 ≠ top4V` (since `weight w < 4`). -/
theorem removeNth_ne_top4V (w : Cube.InitialVertex 4) (j : Fin 5) (hwj : w.1 j = false) :
    Fin.removeNth j w.1 ≠ top4V := by
  intro h
  have hins : (Fin.insertNth j false (Fin.removeNth j w.1) : Cube.Vertex 5) = w.1 := by
    rw [← hwj, Fin.insertNth_self_removeNth]
  rw [h] at hins
  have hw := w.2
  rw [← hins, weight_insertNth_false_top] at hw
  omega

/-- Injectivity of `Fin.insertNth i b` on `Cube.Vertex 4`. -/
theorem insertNth_bool_inj (i : Fin 5) (b : Bool) {v w : Cube.Vertex 4}
    (h : (Fin.insertNth i b v : Cube.Vertex 5) = Fin.insertNth i b w) : v = w := by
  have := congrArg (Fin.removeNth i) h
  simpa only [Fin.removeNth_insertNth] using this

/-- Local position of weight-4 vertex `w4(j)` in upper face `i` (`j ≠ i`). -/
def upperW4Pos (i j : Fin 5) : Cube.Vertex 4 :=
  Fin.removeNth i (Fin.insertNth (α := fun _ ↦ Bool) j false top4V)

theorem insertNth_true_upperW4Pos {i j : Fin 5} (hij : i ≠ j) :
    (Fin.insertNth i true (upperW4Pos i j) : Cube.Vertex 5) =
      Fin.insertNth (α := fun _ ↦ Bool) j false top4V := by
  have hi : (Fin.insertNth (α := fun _ ↦ Bool) j false top4V) i = true := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    simp [top4V]
  unfold upperW4Pos
  rw [← hi, Fin.insertNth_self_removeNth]

theorem upperW4Pos_ne_top4V {i j : Fin 5} (hij : i ≠ j) : upperW4Pos i j ≠ top4V := by
  intro h
  have := insertNth_true_upperW4Pos hij
  rw [h, insertNth_true_top4] at this
  have := congrFun this j
  simp [top5V] at this

theorem upperW4Pos_inj {i j₁ j₂ : Fin 5} (h1 : i ≠ j₁) (h2 : i ≠ j₂)
    (heq : upperW4Pos i j₁ = upperW4Pos i j₂) : j₁ = j₂ := by
  have := congrArg (Fin.insertNth (α := fun _ ↦ Bool) i true) heq
  rw [insertNth_true_upperW4Pos h1, insertNth_true_upperW4Pos h2] at this
  by_contra hne
  have h := congrFun this j₁
  rw [Fin.insertNth_apply_same] at h
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
  rw [← hk, Fin.insertNth_apply_succAbove] at h
  exact Bool.false_ne_true h

/-- In `upper4 Q a i`, the entry at `upperW4Pos i j` (`j ≠ i`) is `lowerVal4 Q a j`. -/
theorem upper4_apply_upperW4Pos (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K)
    {i j : Fin 5} (hij : i ≠ j) :
    upper4 Q a i (upperW4Pos i j) = lowerVal4 Q a j := by
  unfold upper4
  rw [insertNth_true_upperW4Pos hij, ext1_lowerTop]

/-- In `upper4 Q a i`, two initial-data vectors that agree on `{x_i = true}` and produce the same
4 `lowerVal4` values on faces `j ≠ i` give identical `upper4 Q · i`. -/
theorem upper4_eq_of_eq_on_true_and_lowerVal {Q : (Cube.Vertex 4 → K) → K}
    {a b : Cube.InitialData 4 K} {i : Fin 5}
    (hinit : ∀ v : Cube.InitialVertex 4, v.1 i = true → a v = b v)
    (hw4 : ∀ j : Fin 5, j ≠ i → lowerVal4 Q a j = lowerVal4 Q b j) :
    upper4 Q a i = upper4 Q b i := by
  funext v
  unfold upper4
  rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
  · simp only [ext1, h3, dite_true]
    exact hinit ⟨_, h3⟩ (Fin.insertNth_apply_same (α := fun _ ↦ Bool) i true v)
  · simp only [ext1, h4, lt_irrefl, dite_false, ↓reduceIte]
    exact hw4 _ ((missCoord_insertNth_true_ne i v).resolve_right (not_not.mpr h4))
  · simp [h5, ext1_top5]

/-- **Single forward Möbius induction step**. -/
theorem forward_mobius_step [Infinite K] {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    {p : Cube.InitialData 4 K} {j : Fin 5} {u : Cube.InitialVertex 4} (huj : u.1 j = false)
    (hΔ : solveDet4 Q (Fin.removeNth j u.1) (lower4 p j) ≠ 0)
    {G : MvPolynomial (Cube.Vertex 4) K} {g : Cube.Vertex 4 → K} {pos : Cube.Vertex 4}
    (hG : MvPolynomial.eval g G ≠ 0)
    {guards : List (MvPolynomial (Cube.InitialVertex 4) K)}
    (hguards : ∀ H ∈ guards, MvPolynomial.eval p H ≠ 0) :
    ∃ t : K,
      slope4 Q (lower4 (update p u t) j) ≠ 0 ∧
      (∀ H ∈ guards, MvPolynomial.eval (update p u t) H ≠ 0) ∧
      MvPolynomial.eval (update g pos (lowerVal4 Q (update p u t) j)) G ≠ 0 := by
  classical
  set loc := Fin.removeNth j u.1
  have hloc_ne : loc ≠ top4V := removeNth_ne_top4V u j huj
  let B₁ : Set K := {t : K | slope4 Q (update (lower4 p j) loc t) = 0}
  have hB₁ : B₁.Finite := finite_slope4_update_eq_zero hQ hloc_ne hΔ
  let B₂ : Set K := {t : K | ∃ H ∈ guards, MvPolynomial.eval (update p u t) H = 0}
  have hB₂ : B₂.Finite := by
    have : B₂ = ⋃ H ∈ guards.toFinset, {t : K | MvPolynomial.eval (update p u t) H = 0} := by
      ext t; simp [B₂]
    rw [this]
    exact guards.toFinset.finite_toSet.biUnion fun H hH ↦
      finite_eval_update_eq_zero (hguards H (List.mem_toFinset.mp hH)) u
  let φ : K → K := fun t ↦ solve4 Q (update (lower4 p j) loc t)
  have hφ_inj : Set.InjOn φ B₁ᶜ := fun t₁ ht₁ t₂ ht₂ heq ↦
    mobius_inj_of_solveDet4 hQ hloc_ne hΔ ht₁ ht₂ heq
  let B₃ : Set K := {t : K | t ∉ B₁ ∧ MvPolynomial.eval (update g pos (φ t)) G = 0}
  have hB₃ : B₃.Finite := finite_preimage_eval_update_eq_zero hG pos hφ_inj
  have hfin : (B₁ ∪ B₂ ∪ B₃).Finite := (hB₁.union hB₂).union hB₃
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, not_or] at ht
  obtain ⟨⟨ht1, ht2⟩, ht3⟩ := ht
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [lower4_update_initial p u t j huj]; exact ht1
  · intro H hH h0; exact ht2 ⟨H, hH, h0⟩
  · have hlval : lowerVal4 Q (update p u t) j = φ t := by
      rw [lowerVal4, lower4_update_initial p u t j huj]
    rw [hlval]
    intro h0
    exact ht3 ⟨ht1, h0⟩

/-- Helper: an injection `j : Fin 4 → Fin 5` avoiding `i` hits every `k ≠ i`. -/
private theorem exists_fin4_eq {i k : Fin 5} (j : Fin 4 → Fin 5)
    (hj_ne : ∀ m, j m ≠ i) (hj_inj : Function.Injective j) (hk : k ≠ i) :
    ∃ m : Fin 4, j m = k := by
  have hcard : Fintype.card {x : Fin 5 // x ≠ i} = 4 := by
    fin_cases i <;> decide
  have hsurj : Function.Surjective (fun m : Fin 4 ↦ (⟨j m, hj_ne m⟩ : {x : Fin 5 // x ≠ i})) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun m₁ m₂ h ↦ hj_inj (Subtype.ext_iff.mp h), by rw [hcard, Fintype.card_fin]⟩).2
  obtain ⟨m, hm⟩ := hsurj ⟨k, hk⟩
  exact ⟨m, Subtype.ext_iff.mp hm⟩

/-- Helper: an injection `j : Fin 3 → Fin 5` avoiding `l₁ ≠ l₂` hits every `k ∉ {l₁, l₂}`. -/
private theorem exists_fin3_eq {l₁ l₂ k : Fin 5} (hl : l₁ ≠ l₂) (j : Fin 3 → Fin 5)
    (hj_ne1 : ∀ m, j m ≠ l₁) (hj_ne2 : ∀ m, j m ≠ l₂) (hj_inj : Function.Injective j)
    (hk1 : k ≠ l₁) (hk2 : k ≠ l₂) : ∃ m : Fin 3, j m = k := by
  have hcard : Fintype.card {x : Fin 5 // x ≠ l₁ ∧ x ≠ l₂} = 3 := by
    revert hl; fin_cases l₁ <;> fin_cases l₂ <;> decide
  have hsurj : Function.Surjective
      (fun m : Fin 3 ↦ (⟨j m, ⟨hj_ne1 m, hj_ne2 m⟩⟩ : {x : Fin 5 // x ≠ l₁ ∧ x ≠ l₂})) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun m₁ m₂ h ↦ hj_inj (Subtype.ext_iff.mp h), by rw [hcard, Fintype.card_fin]⟩).2
  obtain ⟨m, hm⟩ := hsurj ⟨k, hk1, hk2⟩
  exact ⟨m, Subtype.ext_iff.mp hm⟩

/-- **4-step Forward Triangular Möbius Induction on `H_{A=B}`**:
Given `i : Fin 5`, an ordering `j : Fin 4 → Fin 5` of the 4 faces `≠ i`, and 4 vertices
`u : Fin 4 → Cube.InitialVertex 4` disjoint from `{A, B}` with `(u m).1 i = false`,
`(u m).1 (j m) = false`, and triangular (`m₁ < m₂ → (u m₂).1 (j m₁) = true`):
if on `H_{A=B}` each `lowerDetPoly Q (j m) (removeNth (j m) (u m))` is nonzero, and `G` is a
polynomial on `Cube.Vertex 4` that is nonzero at SOME `p_G` on `H_{A=B}` after replacing the 4
weight-4 slots of `upper4 Q p_G i` by arbitrary constants `r₀ : Fin 4 → K`, then THERE EXISTS
`a : Cube.InitialData 4 K` with `a A = a B` such that:
- `∀ m : Fin 4, slope4 Q (lower4 a (j m)) ≠ 0`,
- `solveDet4 Q (Fin.removeNth (j 3) (u 3).1) (lower4 a (j 3)) ≠ 0`,
- `MvPolynomial.eval (upper4 Q a i) G ≠ 0`! -/
theorem exists_on_eq_triangular_upper4 [Infinite K] {Q : (Cube.Vertex 4 → K) → K}
    (hQ : MultiAffine4 Q) {A B : Cube.InitialVertex 4} (hAB : A ≠ B)
    {i : Fin 5} (j : Fin 4 → Fin 5) (hj_ne : ∀ m, j m ≠ i) (hj_inj : Function.Injective j)
    (u : Fin 4 → Cube.InitialVertex 4)
    (huA : ∀ m, u m ≠ A) (huB : ∀ m, u m ≠ B)
    (hui : ∀ m, (u m).1 i = false)
    (huj : ∀ m, (u m).1 (j m) = false)
    (htri : ∀ m₁ m₂ : Fin 4, m₁ < m₂ → (u m₂).1 (j m₁) = true)
    (hΔ : ∀ m : Fin 4, ∃ p : Cube.InitialData 4 K, p A = p B ∧
      solveDet4 Q (Fin.removeNth (j m) (u m).1) (lower4 p (j m)) ≠ 0)
    {G : MvPolynomial (Cube.Vertex 4) K}
    (hG_init : ∃ p : Cube.InitialData 4 K, p A = p B ∧
      ∃ r : Fin 4 → K,
        MvPolynomial.eval (update (update (update (update (upper4 Q p i)
          (upperW4Pos i (j 0)) (r 0))
          (upperW4Pos i (j 1)) (r 1))
          (upperW4Pos i (j 2)) (r 2))
          (upperW4Pos i (j 3)) (r 3)) G ≠ 0) :
    ∃ a : Cube.InitialData 4 K, a A = a B ∧
      (∀ m : Fin 4, slope4 Q (lower4 a (j m)) ≠ 0) ∧
      solveDet4 Q (Fin.removeNth (j 3) (u 3).1) (lower4 a (j 3)) ≠ 0 ∧
      MvPolynomial.eval (upper4 Q a i) G ≠ 0 := by
  classical
  obtain ⟨p_G, hpGAB, r₀, hr₀⟩ := hG_init
  let pos : Fin 4 → Cube.Vertex 4 := fun m ↦ upperW4Pos i (j m)
  have hpos_inj : Function.Injective pos := fun m₁ m₂ hm ↦
    hj_inj (upperW4Pos_inj (hj_ne m₁).symm (hj_ne m₂).symm hm)
  let upVec : Cube.Vertex 4 → MvPolynomial (Cube.InitialVertex 4) K :=
    update (update (update (update
      (fun v ↦ if h : Cube.weight (Fin.insertNth i true v) < 4 then X ⟨_, h⟩ else 0)
      (pos 0) (C (r₀ 0)))
      (pos 1) (C (r₀ 1)))
      (pos 2) (C (r₀ 2)))
      (pos 3) (C (r₀ 3))
  have hupVec_eval (p : Cube.InitialData 4 K) :
      (fun v ↦ MvPolynomial.eval p (upVec v)) =
      update (update (update (update (upper4 Q p i)
        (pos 0) (r₀ 0)) (pos 1) (r₀ 1)) (pos 2) (r₀ 2)) (pos 3) (r₀ 3) := by
    funext v
    by_cases h3 : v = pos 3
    · subst h3; simp [upVec]
    · by_cases h2 : v = pos 2
      · subst h2; simp [upVec, h3]
      · by_cases h1 : v = pos 1
        · subst h1; simp [upVec, h2, h3]
        · by_cases h0 : v = pos 0
          · subst h0; simp [upVec, h1, h2, h3]
          · simp only [upVec, update_of_ne h3, update_of_ne h2, update_of_ne h1, update_of_ne h0]
            rcases weight_cases (Fin.insertNth i true v) with hw3 | hw4 | hw5
            · simp [hw3, upper4, ext1]
            · exfalso
              have hm_ne : missCoord (Fin.insertNth i true v) ≠ i :=
                (missCoord_insertNth_true_ne i v).resolve_right (not_not.mpr hw4)
              obtain ⟨m, hm⟩ := exists_fin4_eq j hj_ne hj_inj hm_ne
              have hv_pos : v = pos m := by
                have h1' : (Fin.insertNth i true v : Cube.Vertex 5) =
                    Fin.insertNth (α := fun _ ↦ Bool) (j m) false top4V := by
                  rw [hm]; exact eq_insertNth_missCoord _ hw4
                rw [← insertNth_true_upperW4Pos (hj_ne m).symm] at h1'
                exact insertNth_bool_inj i true h1'
              fin_cases m
              · exact h0 hv_pos
              · exact h1 hv_pos
              · exact h2 hv_pos
              · exact h3 hv_pos
            · simp [hw5, weight_top5, show ¬ (5 < 4) by decide, upper4, ext1_top5]
  let G_init_poly : MvPolynomial (Cube.InitialVertex 4) K := aeval upVec G
  have hG_poly_ev (p : Cube.InitialData 4 K) :
      MvPolynomial.eval p G_init_poly = MvPolynomial.eval (fun v ↦ MvPolynomial.eval p (upVec v)) G := by
    rw [eval_aeval_eq]
  have hG_poly_nz : ∃ p : Cube.InitialData 4 K, p A = p B ∧ MvPolynomial.eval p G_init_poly ≠ 0 := by
    refine ⟨p_G, hpGAB, ?_⟩
    rw [hG_poly_ev, hupVec_eval]
    exact hr₀
  let Dpoly (m : Fin 4) := lowerDetPoly Q (j m) (Fin.removeNth (j m) (u m).1)
  have hdet_poly : ∀ m ∈ (Finset.univ : Finset (Fin 4)),
      ∃ p : Cube.InitialData 4 K, p A = p B ∧ MvPolynomial.eval p (Dpoly m) ≠ 0 := fun m _ ↦ by
    obtain ⟨p, hpAB, hpΔ⟩ := hΔ m
    exact ⟨p, hpAB, by rw [eval_lowerDetPoly hQ]; exact hpΔ⟩
  obtain ⟨p_det, hp_detAB, hp_det⟩ := exists_on_eq_finset hAB Finset.univ Dpoly hdet_poly
  obtain ⟨p₀, hp₀AB, hp₀_G, hp₀_det⟩ :=
    exists_on_eq_mul hAB hG_poly_nz ⟨p_det, hp_detAB, by
      rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr hp_det⟩
  rw [map_prod] at hp₀_det
  have hD0 (m : Fin 4) : MvPolynomial.eval p₀ (Dpoly m) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hp₀_det) m (Finset.mem_univ m)
  let g₀ : Cube.Vertex 4 → K := fun v ↦ MvPolynomial.eval p₀ (upVec v)
  have hg₀ : MvPolynomial.eval g₀ G ≠ 0 := by rwa [← hG_poly_ev]
  obtain ⟨t₀, hs₀, hg₁, hG₁⟩ := forward_mobius_step hQ (huj 0) (by rw [← eval_lowerDetPoly hQ]; exact hD0 0)
    (pos := pos 0) hg₀ (guards := [Dpoly 1, Dpoly 2, Dpoly 3]) (fun H hH ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl | rfl <;> exact hD0 _)
  set p₁ := update p₀ (u 0) t₀
  set g₁ := update g₀ (pos 0) (lowerVal4 Q p₁ (j 0))
  obtain ⟨t₁, hs₁, hg₂, hG₂⟩ := forward_mobius_step hQ (huj 1)
    (by rw [← eval_lowerDetPoly hQ]; exact hg₁ (Dpoly 1) (by simp))
    (pos := pos 1) hG₁ (guards := [Dpoly 2, Dpoly 3]) (fun H hH ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl <;> exact hg₁ _ (by simp))
  set p₂ := update p₁ (u 1) t₁
  set g₂ := update g₁ (pos 1) (lowerVal4 Q p₂ (j 1))
  obtain ⟨t₂, hs₂, hg₃, hG₃⟩ := forward_mobius_step hQ (huj 2)
    (by rw [← eval_lowerDetPoly hQ]; exact hg₂ (Dpoly 2) (by simp))
    (pos := pos 2) hG₂ (guards := [Dpoly 3]) (fun H hH ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      subst hH; exact hg₂ _ (by simp))
  set p₃ := update p₂ (u 2) t₂
  set g₃ := update g₂ (pos 2) (lowerVal4 Q p₃ (j 2))
  obtain ⟨t₃, hs₃, hg₄, hG₄⟩ := forward_mobius_step hQ (huj 3)
    (by rw [← eval_lowerDetPoly hQ]; exact hg₃ (Dpoly 3) (by simp))
    (pos := pos 3) hG₃ (guards := [Dpoly 3]) (fun H hH ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      subst hH; exact hg₃ _ (by simp))
  set p₄ := update p₃ (u 3) t₃
  set g₄ := update g₃ (pos 3) (lowerVal4 Q p₄ (j 3))
  have hlow0 : lower4 p₄ (j 0) = lower4 p₁ (j 0) := by
    rw [lower4_update_of_true p₃ (u 3) t₃ (j 0) (htri 0 3 (by decide)),
      lower4_update_of_true p₂ (u 2) t₂ (j 0) (htri 0 2 (by decide)),
      lower4_update_of_true p₁ (u 1) t₁ (j 0) (htri 0 1 (by decide))]
  have hlow1 : lower4 p₄ (j 1) = lower4 p₂ (j 1) := by
    rw [lower4_update_of_true p₃ (u 3) t₃ (j 1) (htri 1 3 (by decide)),
      lower4_update_of_true p₂ (u 2) t₂ (j 1) (htri 1 2 (by decide))]
  have hlow2 : lower4 p₄ (j 2) = lower4 p₃ (j 2) := by
    rw [lower4_update_of_true p₃ (u 3) t₃ (j 2) (htri 2 3 (by decide))]
  have hp₄AB : p₄ A = p₄ B := by
    simp only [p₄, p₃, p₂, p₁, update_of_ne (huA _).symm, update_of_ne (huB _).symm, hp₀AB]
  have hup_eq : upper4 Q p₄ i = g₄ := by
    funext v
    rcases weight_cases (Fin.insertNth i true v) with hw3 | hw4 | hw5
    · have hv_ne (m : Fin 4) : v ≠ pos m := fun h ↦ by
        rw [h] at hw3
        have hw := insertNth_true_upperW4Pos (hj_ne m).symm
        rw [hw, weight_insertNth_false_top] at hw3; omega
      have hinit : p₄ ⟨_, hw3⟩ = p₀ ⟨_, hw3⟩ := by
        have hne_u (m : Fin 4) : (⟨Fin.insertNth i true v, hw3⟩ : Cube.InitialVertex 4) ≠ u m := fun h ↦ by
          have := congrFun (congrArg Subtype.val h) i
          simp [hui m] at this
        simp only [p₄, p₃, p₂, p₁, update_of_ne (hne_u _)]
      simp only [g₄, g₃, g₂, g₁, g₀, update_of_ne (hv_ne _), upVec, hw3, dite_true, eval_X,
        upper4, ext1, hinit]
    · have hm_ne : missCoord (Fin.insertNth i true v) ≠ i :=
        (missCoord_insertNth_true_ne i v).resolve_right (not_not.mpr hw4)
      obtain ⟨m, hm⟩ := exists_fin4_eq j hj_ne hj_inj hm_ne
      have hv_pos : v = pos m := by
        have h1' : (Fin.insertNth i true v : Cube.Vertex 5) =
            Fin.insertNth (α := fun _ ↦ Bool) (j m) false top4V := by
          rw [hm]; exact eq_insertNth_missCoord _ hw4
        rw [← insertNth_true_upperW4Pos (hj_ne m).symm] at h1'
        exact insertNth_bool_inj i true h1'
      rw [hv_pos, upper4_apply_upperW4Pos Q p₄ (hj_ne m).symm]
      have hm0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
      have hm1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
      have hm2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
      have hm3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
      fin_cases m <;> dsimp only <;> simp only [hm0, hm1, hm2, hm3]
      · simp only [g₄, g₃, g₂, g₁, update_of_ne (hpos_inj.ne (by decide : (0 : Fin 4) ≠ 3)),
          update_of_ne (hpos_inj.ne (by decide : (0 : Fin 4) ≠ 2)),
          update_of_ne (hpos_inj.ne (by decide : (0 : Fin 4) ≠ 1)), update_self]
        rw [lowerVal4, lowerVal4, hlow0]
      · simp only [g₄, g₃, g₂, update_of_ne (hpos_inj.ne (by decide : (1 : Fin 4) ≠ 3)),
          update_of_ne (hpos_inj.ne (by decide : (1 : Fin 4) ≠ 2)), update_self]
        rw [lowerVal4, lowerVal4, hlow1]
      · simp only [g₄, g₃, update_of_ne (hpos_inj.ne (by decide : (2 : Fin 4) ≠ 3)), update_self]
        rw [lowerVal4, lowerVal4, hlow2]
      · simp only [g₄, update_self]
    · have hv_ne (m : Fin 4) : v ≠ pos m := fun h ↦
        upperW4Pos_ne_top4V (hj_ne m).symm (h.symm.trans ((insertNth_eq_top5_iff i true v).mp hw5).2)
      simp only [g₄, g₃, g₂, g₁, g₀, update_of_ne (hv_ne _), upVec, hw5, weight_top5,
        show ¬ (5 < 4) by decide, dite_false, map_zero, upper4, ext1_top5]
  refine ⟨p₄, hp₄AB, ?_, ?_, ?_⟩
  · intro m
    have hm0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    have hm1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have hm2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have hm3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    fin_cases m <;> dsimp only <;> simp only [hm0, hm1, hm2, hm3]
    · rw [hlow0]; exact hs₀
    · rw [hlow1]; exact hs₁
    · rw [hlow2]; exact hs₂
    · exact hs₃
  · rw [← eval_lowerDetPoly hQ]; exact hg₄ (Dpoly 3) (by simp)
  · rw [hup_eq]; exact hG₄

/-- **3-step Forward Möbius Induction on `H_{A=B}`** (for `upper4 · l₁`, leaving `lower4 · l₂`
untouched while updating 3 mutually independent vertices `u 0, u 1, u 2` with `x_{l₂} = true`):
Given `G` affine in `upperW4Pos l₁ l₂`, if there exists `p_G` on `H_{A=B}` with
`slope4 Q (lower4 p_G l₂) ≠ 0` and constants `r₀ : Fin 3 → K` making `G` nonzero at `upper4 Q p_G l₁`
with its 3 non-`l₂` weight-4 slots replaced by `r₀`, AND each of the 3 faces `j m` has nonzero
`lowerDetPoly` on `H_{A=B}`, then THERE EXISTS `a` on `H_{A=B}` with `slope4 Q (lower4 a l₂) ≠ 0`,
`∀ m : Fin 3, slope4 Q (lower4 a (j m)) ≠ 0`, AND `MvPolynomial.eval (upper4 Q a l₁) G ≠ 0`! -/
theorem exists_on_eq_three_upper [Infinite K] {Q : (Cube.Vertex 4 → K) → K}
    (hQ : MultiAffine4 Q) {A B : Cube.InitialVertex 4} (hAB : A ≠ B)
    {l₁ l₂ : Fin 5} (hl : l₁ ≠ l₂)
    (j : Fin 3 → Fin 5) (hj_ne1 : ∀ m, j m ≠ l₁) (hj_ne2 : ∀ m, j m ≠ l₂)
    (hj_inj : Function.Injective j)
    (u : Fin 3 → Cube.InitialVertex 4)
    (huA : ∀ m, u m ≠ A) (huB : ∀ m, u m ≠ B)
    (hul1 : ∀ m, (u m).1 l₁ = false)
    (hul2 : ∀ m, (u m).1 l₂ = true)
    (huj : ∀ m, (u m).1 (j m) = false)
    (hindep : ∀ m₁ m₂ : Fin 3, m₁ ≠ m₂ → (u m₂).1 (j m₁) = true)
    (hΔ : ∀ m : Fin 3, ∃ p : Cube.InitialData 4 K, p A = p B ∧
      solveDet4 Q (Fin.removeNth (j m) (u m).1) (lower4 p (j m)) ≠ 0)
    {G : MvPolynomial (Cube.Vertex 4) K}
    (hG_aff : ∀ (g : Cube.Vertex 4 → K) (t : K),
      MvPolynomial.eval (update g (upperW4Pos l₁ l₂) t) G =
        MvPolynomial.eval (update g (upperW4Pos l₁ l₂) 0) G +
          t * (MvPolynomial.eval (update g (upperW4Pos l₁ l₂) 1) G -
            MvPolynomial.eval (update g (upperW4Pos l₁ l₂) 0) G))
    (hG_init : ∃ p : Cube.InitialData 4 K, p A = p B ∧
      slope4 Q (lower4 p l₂) ≠ 0 ∧
      ∃ r : Fin 3 → K,
        MvPolynomial.eval (update (update (update (upper4 Q p l₁)
          (upperW4Pos l₁ (j 0)) (r 0))
          (upperW4Pos l₁ (j 1)) (r 1))
          (upperW4Pos l₁ (j 2)) (r 2)) G ≠ 0) :
    ∃ a : Cube.InitialData 4 K, a A = a B ∧
      slope4 Q (lower4 a l₂) ≠ 0 ∧
      (∀ m : Fin 3, slope4 Q (lower4 a (j m)) ≠ 0) ∧
      MvPolynomial.eval (upper4 Q a l₁) G ≠ 0 := by
  classical
  obtain ⟨p_G, hpGAB, hpG_l2, r₀, hr₀⟩ := hG_init
  let pos : Fin 3 → Cube.Vertex 4 := fun m ↦ upperW4Pos l₁ (j m)
  let pos₂ : Cube.Vertex 4 := upperW4Pos l₁ l₂
  have hpos_inj : Function.Injective pos := fun m₁ m₂ hm ↦
    hj_inj (upperW4Pos_inj (hj_ne1 m₁).symm (hj_ne1 m₂).symm hm)
  have hpos_ne2 (m : Fin 3) : pos m ≠ pos₂ := fun h ↦
    hj_ne2 m (upperW4Pos_inj (hj_ne1 m).symm hl h)
  let upVec (c : MvPolynomial (Cube.InitialVertex 4) K) :
      Cube.Vertex 4 → MvPolynomial (Cube.InitialVertex 4) K :=
    update (update (update (update
      (fun v ↦ if h : Cube.weight (Fin.insertNth l₁ true v) < 4 then X ⟨_, h⟩ else 0)
      pos₂ c)
      (pos 0) (C (r₀ 0)))
      (pos 1) (C (r₀ 1)))
      (pos 2) (C (r₀ 2))
  have hupVec_eval (p : Cube.InitialData 4 K) (y : K) :
      (fun v ↦ MvPolynomial.eval p (upVec (C y) v)) =
      update (update (update (update (upper4 Q p l₁)
        (pos 0) (r₀ 0)) (pos 1) (r₀ 1)) (pos 2) (r₀ 2)) pos₂ y := by
    funext v
    by_cases h2 : v = pos₂
    · subst h2
      simp [upVec, (hpos_ne2 0).symm, (hpos_ne2 1).symm, (hpos_ne2 2).symm]
    · by_cases hm2 : v = pos 2
      · subst hm2; simp [upVec, h2]
      · by_cases hm1 : v = pos 1
        · subst hm1; simp [upVec, h2, hm2]
        · by_cases hm0 : v = pos 0
          · subst hm0; simp [upVec, h2, hm1, hm2]
          · simp only [upVec, update_of_ne h2, update_of_ne hm2, update_of_ne hm1, update_of_ne hm0]
            rcases weight_cases (Fin.insertNth l₁ true v) with hw3 | hw4 | hw5
            · simp [hw3, upper4, ext1]
            · exfalso
              have hm1' : missCoord (Fin.insertNth l₁ true v) ≠ l₁ :=
                (missCoord_insertNth_true_ne l₁ v).resolve_right (not_not.mpr hw4)
              by_cases hm2' : missCoord (Fin.insertNth l₁ true v) = l₂
              · apply h2
                have h1' : (Fin.insertNth l₁ true v : Cube.Vertex 5) =
                    Fin.insertNth (α := fun _ ↦ Bool) l₂ false top4V := by
                  rw [← hm2']; exact eq_insertNth_missCoord _ hw4
                rw [← insertNth_true_upperW4Pos hl] at h1'
                exact insertNth_bool_inj l₁ true h1'
              · obtain ⟨m, hm⟩ := exists_fin3_eq hl j hj_ne1 hj_ne2 hj_inj hm1' hm2'
                have hv_pos : v = pos m := by
                  have h1' : (Fin.insertNth l₁ true v : Cube.Vertex 5) =
                      Fin.insertNth (α := fun _ ↦ Bool) (j m) false top4V := by
                    rw [hm]; exact eq_insertNth_missCoord _ hw4
                  rw [← insertNth_true_upperW4Pos (hj_ne1 m).symm] at h1'
                  exact insertNth_bool_inj l₁ true h1'
                fin_cases m
                · exact hm0 hv_pos
                · exact hm1 hv_pos
                · exact hm2 hv_pos
            · simp [hw5, weight_top5, show ¬ (5 < 4) by decide, upper4, ext1_top5]
  -- Clear the denominator `lowerA4 Q l₂` using affineness of `G` in `pos₂`:
  let G_clear : MvPolynomial (Cube.InitialVertex 4) K :=
    lowerA4 Q l₂ * aeval (upVec 0) G + (-lowerB4 Q l₂) * (aeval (upVec 1) G - aeval (upVec 0) G)
  have hG_clear_eval (p : Cube.InitialData 4 K) (hsl : slope4 Q (lower4 p l₂) ≠ 0) :
      MvPolynomial.eval p G_clear =
        slope4 Q (lower4 p l₂) *
          MvPolynomial.eval (update (update (update (upper4 Q p l₁)
            (pos 0) (r₀ 0)) (pos 1) (r₀ 1)) (pos 2) (r₀ 2)) G := by
    set g := update (update (update (upper4 Q p l₁) (pos 0) (r₀ 0)) (pos 1) (r₀ 1)) (pos 2) (r₀ 2)
    have hg_pos2 : g pos₂ = lowerVal4 Q p l₂ := by
      simp only [g, update_of_ne (hpos_ne2 _).symm, pos₂, upper4_apply_upperW4Pos Q p hl]
    have hg_upd : update g pos₂ (lowerVal4 Q p l₂) = g := by
      rw [← hg_pos2, update_eq_self]
    have h0 : MvPolynomial.eval p (aeval (upVec 0) G) = MvPolynomial.eval (update g pos₂ 0) G := by
      rw [eval_aeval_eq]
      have h := hupVec_eval p 0
      simp only [map_zero] at h
      rw [h]
    have h1 : MvPolynomial.eval p (aeval (upVec 1) G) = MvPolynomial.eval (update g pos₂ 1) G := by
      rw [eval_aeval_eq]
      have h := hupVec_eval p 1
      simp only [map_one] at h
      rw [h]
    have hA : MvPolynomial.eval p (lowerA4 Q l₂) = slope4 Q (lower4 p l₂) := eval_lowerA4 hQ p l₂
    have hB : MvPolynomial.eval p (lowerB4 Q l₂) = Q (update (lower4 p l₂) top4V 0) := by
      rw [lowerB4, eval_homog4]
      simp only [Pi.one_apply, map_one]
      have hlow := eval_lowerVec4 p (0 : MvPolynomial (Cube.InitialVertex 4) K) l₂
      rw [map_zero] at hlow
      rw [hlow]
      exact homog4_one hQ _
    have hlval : lowerVal4 Q p l₂ = -Q (update (lower4 p l₂) top4V 0) / slope4 Q (lower4 p l₂) := rfl
    have haff := hG_aff g (lowerVal4 Q p l₂)
    rw [hg_upd] at haff
    simp only [G_clear, map_add, map_mul, map_sub, map_neg, h0, h1, hA, hB]
    rw [haff, hlval]
    dsimp only [pos₂]
    field_simp [hsl]
  have hG_clear_nz : ∃ p : Cube.InitialData 4 K, p A = p B ∧ MvPolynomial.eval p G_clear ≠ 0 := by
    refine ⟨p_G, hpGAB, ?_⟩
    rw [hG_clear_eval p_G hpG_l2]
    exact mul_ne_zero hpG_l2 hr₀
  have hl2_nz : ∃ p : Cube.InitialData 4 K, p A = p B ∧ MvPolynomial.eval p (lowerA4 Q l₂) ≠ 0 :=
    ⟨p_G, hpGAB, by rw [eval_lowerA4 hQ]; exact hpG_l2⟩
  let Dpoly (m : Fin 3) := lowerDetPoly Q (j m) (Fin.removeNth (j m) (u m).1)
  have hdet_poly : ∀ m ∈ (Finset.univ : Finset (Fin 3)),
      ∃ p : Cube.InitialData 4 K, p A = p B ∧ MvPolynomial.eval p (Dpoly m) ≠ 0 := fun m _ ↦ by
    obtain ⟨p, hpAB, hpΔ⟩ := hΔ m
    exact ⟨p, hpAB, by rw [eval_lowerDetPoly hQ]; exact hpΔ⟩
  obtain ⟨p_det, hp_detAB, hp_det⟩ := exists_on_eq_finset hAB Finset.univ Dpoly hdet_poly
  obtain ⟨p_a, hp_aAB, hp_aG, hp_al2⟩ := exists_on_eq_mul hAB hG_clear_nz hl2_nz
  obtain ⟨p₀, hp₀AB, hp₀_Gl2, hp₀_det⟩ :=
    exists_on_eq_mul hAB ⟨p_a, hp_aAB, by rw [map_mul]; exact mul_ne_zero hp_aG hp_al2⟩
      ⟨p_det, hp_detAB, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr hp_det⟩
  rw [map_mul] at hp₀_Gl2
  rw [map_prod] at hp₀_det
  have hp₀_l2 : slope4 Q (lower4 p₀ l₂) ≠ 0 := by
    rw [← eval_lowerA4 hQ]; exact right_ne_zero_of_mul hp₀_Gl2
  have hD0 (m : Fin 3) : MvPolynomial.eval p₀ (Dpoly m) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hp₀_det) m (Finset.mem_univ m)
  let g₀ : Cube.Vertex 4 → K :=
    update (update (update (upper4 Q p₀ l₁) (pos 0) (r₀ 0)) (pos 1) (r₀ 1)) (pos 2) (r₀ 2)
  have hg₀ : MvPolynomial.eval g₀ G ≠ 0 := by
    have hGc := left_ne_zero_of_mul hp₀_Gl2
    rw [hG_clear_eval p₀ hp₀_l2] at hGc
    exact right_ne_zero_of_mul hGc
  obtain ⟨t₀, hs₀, hg₁, hG₁⟩ := forward_mobius_step hQ (huj 0) (by rw [← eval_lowerDetPoly hQ]; exact hD0 0)
    (pos := pos 0) hg₀ (guards := [Dpoly 1, Dpoly 2]) (fun H hH ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl <;> exact hD0 _)
  set p₁ := update p₀ (u 0) t₀
  set g₁ := update g₀ (pos 0) (lowerVal4 Q p₁ (j 0))
  obtain ⟨t₁, hs₁, hg₂, hG₂⟩ := forward_mobius_step hQ (huj 1)
    (by rw [← eval_lowerDetPoly hQ]; exact hg₁ (Dpoly 1) (by simp))
    (pos := pos 1) hG₁ (guards := [Dpoly 2]) (fun H hH ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      subst hH; exact hg₁ _ (by simp))
  set p₂ := update p₁ (u 1) t₁
  set g₂ := update g₁ (pos 1) (lowerVal4 Q p₂ (j 1))
  obtain ⟨t₂, hs₂, -, hG₃⟩ := forward_mobius_step hQ (huj 2)
    (by rw [← eval_lowerDetPoly hQ]; exact hg₂ (Dpoly 2) (by simp))
    (pos := pos 2) hG₂ (guards := []) (fun H hH ↦ by simp at hH)
  set p₃ := update p₂ (u 2) t₂
  set g₃ := update g₂ (pos 2) (lowerVal4 Q p₃ (j 2))
  have hlow_l2 : lower4 p₃ l₂ = lower4 p₀ l₂ := by
    rw [lower4_update_of_true p₂ (u 2) t₂ l₂ (hul2 2),
      lower4_update_of_true p₁ (u 1) t₁ l₂ (hul2 1),
      lower4_update_of_true p₀ (u 0) t₀ l₂ (hul2 0)]
  have hlow0 : lower4 p₃ (j 0) = lower4 p₁ (j 0) := by
    rw [lower4_update_of_true p₂ (u 2) t₂ (j 0) (hindep 0 2 (by decide)),
      lower4_update_of_true p₁ (u 1) t₁ (j 0) (hindep 0 1 (by decide))]
  have hlow1 : lower4 p₃ (j 1) = lower4 p₂ (j 1) := by
    rw [lower4_update_of_true p₂ (u 2) t₂ (j 1) (hindep 1 2 (by decide))]
  have hp₃AB : p₃ A = p₃ B := by
    simp only [p₃, p₂, p₁, update_of_ne (huA _).symm, update_of_ne (huB _).symm, hp₀AB]
  have hup_eq : upper4 Q p₃ l₁ = g₃ := by
    funext v
    rcases weight_cases (Fin.insertNth l₁ true v) with hw3 | hw4 | hw5
    · have hv_ne (m : Fin 3) : v ≠ pos m := fun h ↦ by
        rw [h] at hw3
        have hw := insertNth_true_upperW4Pos (hj_ne1 m).symm
        rw [hw, weight_insertNth_false_top] at hw3; omega
      have hinit : p₃ ⟨_, hw3⟩ = p₀ ⟨_, hw3⟩ := by
        have hne_u (m : Fin 3) : (⟨Fin.insertNth l₁ true v, hw3⟩ : Cube.InitialVertex 4) ≠ u m := fun h ↦ by
          have := congrFun (congrArg Subtype.val h) l₁
          simp [hul1 m] at this
        simp only [p₃, p₂, p₁, update_of_ne (hne_u _)]
      simp only [g₃, g₂, g₁, g₀, update_of_ne (hv_ne _), upper4, ext1, hw3, dite_true, hinit]
    · have hm1' : missCoord (Fin.insertNth l₁ true v) ≠ l₁ :=
        (missCoord_insertNth_true_ne l₁ v).resolve_right (not_not.mpr hw4)
      by_cases hm2' : missCoord (Fin.insertNth l₁ true v) = l₂
      · have hv_pos2 : v = pos₂ := by
          have h1' : (Fin.insertNth l₁ true v : Cube.Vertex 5) =
              Fin.insertNth (α := fun _ ↦ Bool) l₂ false top4V := by
            rw [← hm2']; exact eq_insertNth_missCoord _ hw4
          rw [← insertNth_true_upperW4Pos hl] at h1'
          exact insertNth_bool_inj l₁ true h1'
        rw [hv_pos2]
        simp only [g₃, g₂, g₁, g₀, update_of_ne (hpos_ne2 _).symm, pos₂,
          upper4_apply_upperW4Pos Q _ hl, lowerVal4, hlow_l2]
      · obtain ⟨m, hm⟩ := exists_fin3_eq hl j hj_ne1 hj_ne2 hj_inj hm1' hm2'
        have hv_pos : v = pos m := by
          have h1' : (Fin.insertNth l₁ true v : Cube.Vertex 5) =
              Fin.insertNth (α := fun _ ↦ Bool) (j m) false top4V := by
            rw [hm]; exact eq_insertNth_missCoord _ hw4
          rw [← insertNth_true_upperW4Pos (hj_ne1 m).symm] at h1'
          exact insertNth_bool_inj l₁ true h1'
        rw [hv_pos, upper4_apply_upperW4Pos Q p₃ (hj_ne1 m).symm]
        have hm0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
        have hm1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
        have hm2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
        fin_cases m <;> dsimp only <;> simp only [hm0, hm1, hm2]
        · simp only [g₃, g₂, g₁, update_of_ne (hpos_inj.ne (by decide : (0 : Fin 3) ≠ 2)),
            update_of_ne (hpos_inj.ne (by decide : (0 : Fin 3) ≠ 1)), update_self]
          rw [lowerVal4, lowerVal4, hlow0]
        · simp only [g₃, g₂, update_of_ne (hpos_inj.ne (by decide : (1 : Fin 3) ≠ 2)), update_self]
          rw [lowerVal4, lowerVal4, hlow1]
        · simp only [g₃, update_self]
    · have hv_ne (m : Fin 3) : v ≠ pos m := fun h ↦
        upperW4Pos_ne_top4V (hj_ne1 m).symm (h.symm.trans ((insertNth_eq_top5_iff l₁ true v).mp hw5).2)
      simp only [g₃, g₂, g₁, g₀, update_of_ne (hv_ne _), upper4, hw5, ext1_top5]
  refine ⟨p₃, hp₃AB, ?_, ?_, ?_⟩
  · rw [hlow_l2]; exact hp₀_l2
  · intro m
    have hm0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have hm1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have hm2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases m <;> dsimp only <;> simp only [hm0, hm1, hm2]
    · rw [hlow0]; exact hs₀
    · rw [hlow1]; exact hs₁
    · exact hs₂
  · rw [hup_eq]; exact hG₃

end IntegrableSystems.BHCC.ConjectureA
