module

public import IntegrableSystems.BHCC.Spec
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# E1-edge: implications and a positive control

Archon-original (iter 918, Step 2 Track A; blueprint chapter `BHCC_EdgeControl`). Over every
field: E1-edge implies E3-strict (`e3Strict_of_e1Edge`), hence
`IsBHCCStrictUnrepaired Q ↔ IsBHCCUnrepaired Q` (`isBHCCStrict_iff`) and, for the repaired
specification, `IsBHCCStrictPoly P ↔ IsBHCCPoly P` (`isBHCCStrictPoly_iff`); a potential lift is
saturated (`PotentialLift.saturated`). Over an
algebraically closed field: the plane-curve escape lemmas `exists_notMem_of_curve` and
`exists_ne_of_curve` (Nullstellensatz) and the positive control `Qstar`
(`Q*(f) = ∑ f + f₀₀₀₀ f₁₁₀₀`), which is admissible (`qstarAdmissible`, any field) and satisfies
E1-edge (`e1Edge_qstar`), E3-strict (`e3Strict_qstar`) and E3-core for `qstarAdmissible`
(`e3Core_qstar`). The mixed-partial factor test `pderiv_pderiv_ne_zero_of_mul_eq` shows that the
polynomial form `qstarPoly` of `Q*` is irreducible over every field (`irreducible_qstarPoly`),
hence absolutely irreducible (`absIrreducible_qstarPoly`).

Scope: `Qstar` is an admissible E1-edge control only. It is not claimed to be consistent on the
`5`-cube and is not a BHCC candidate. Nothing in this file is a BHCC solution. `Spec` is not
modified.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial

/-! ## The pole polynomial and E1 implies E3-strict -/

section PolePoly

variable {K : Type*} [Field K]

/-- The pole polynomial `π_{γ,b} = ∏_v ((g_v)₁₀ X_v + (g_v)₁₁)` with
`g_v = (component γ (vertexParity b v))⁻¹`; its nonvanishing is local pole-freeness. -/
noncomputable def polePoly (γ : MobPair K) (b : Bool) : MvPolynomial (Vertex 4) K :=
  ∏ v, (C ((component γ (vertexParity b v))⁻¹ 1 0) * X v +
    C ((component γ (vertexParity b v))⁻¹ 1 1))

/-- The pole polynomial is nonzero at `f` iff `f` is locally pole-free for `(γ, b)`. -/
theorem eval_polePoly_ne_zero_iff (γ : MobPair K) (b : Bool) (f : Vertex 4 → K) :
    eval f (polePoly γ b) ≠ 0 ↔ LocalPoleFree γ b f := by
  simp [polePoly, Finset.prod_ne_zero_iff, LocalPoleFree, NonPole]

/-- Reindexing a sum over `Vertex 4` by the `i`-edges: every vertex is an end of exactly one
`i`-edge. -/
theorem sum_vertex_insertNth {M : Type*} [AddCommMonoid M] (i : Fin 4) (F : Vertex 4 → M) :
    ∑ v, F v = ∑ w : Vertex 3, (F (Fin.insertNth i false w) + F (Fin.insertNth i true w)) := by
  rw [← (Fin.insertNthEquiv (fun _ : Fin 4 ↦ Bool) i).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm, ← Finset.sum_add_distrib]
  rfl

/-- A linear presentation on a set `U_h` generic in the solution locus gives, along every
direction `i`, a potential lift with `φ_w(x, y) = ℓ_{ι⁰w} x + ℓ_{ι¹w} y` (denominator `1`),
`R(y) ↔ c₀ + ∑ y = 0` and domain polynomial `h · π_{γ,b}`. -/
theorem potentialLift_of_linearOn {Q : (Vertex 4 → K) → K} {γ : MobPair K} {b : Bool} {c₀ : K}
    {ℓ : Vertex 4 → K} {h : MvPolynomial (Vertex 4) K}
    (hgen : GenericIn {f | eval f h ≠ 0} (SolLocus Q γ b))
    (hlin : LinearOn Q γ b c₀ ℓ {f | eval f h ≠ 0}) (i : Fin 4) :
    PotentialLift Q i γ b
      (fun w ↦ ⟨C (ℓ (Fin.insertNth i false w)) * X 0 + C (ℓ (Fin.insertNth i true w)) * X 1, 1⟩)
      (fun y ↦ c₀ + ∑ w, y w = 0) (h * polePoly γ b) := by
  have hZ : ∀ f ∈ SolLocus Q γ b, eval f (polePoly γ b) ≠ 0 :=
    fun f hf ↦ (eval_polePoly_ne_zero_iff γ b f).mpr hf.1
  refine ⟨⟨?_, fun g hg ↦ ?_⟩, fun f hf ↦ ?_⟩
  · obtain ⟨f, hfZ, hfU⟩ := hgen.nonempty
    exact ⟨f, hfZ, show eval f (h * polePoly γ b) ≠ 0 by
      rw [eval_mul]; exact mul_ne_zero hfU (hZ f hfZ)⟩
  · obtain ⟨f, ⟨hfZ, hfU⟩, hgf⟩ := hgen.2 g hg
    exact ⟨f, ⟨hfZ, show eval f (h * polePoly γ b) ≠ 0 by
      rw [eval_mul]; exact mul_ne_zero hfU (hZ f hfZ)⟩, hgf⟩
  · have hf' : eval f h * eval f (polePoly γ b) ≠ 0 := by rwa [← eval_mul]
    have hpf := (eval_polePoly_ne_zero_iff γ b f).mp (right_ne_zero_of_mul hf')
    refine ⟨hpf, fun w ↦ by simp [RatFun2.Defined], ?_⟩
    rw [hlin.2.2 f (left_ne_zero_of_mul hf') hpf, sum_vertex_insertNth i]
    simp [RatFun2.eval]

/-- E1-edge implies E3-strict, over every field. -/
theorem e3Strict_of_e1Edge {Q : (Vertex 4 → K) → K} (hE : E1Edge Q) : E3Strict Q :=
  fun γ b _ _ _ hgen hlin ↦ hE 0 γ b _ _ _ (potentialLift_of_linearOn hgen hlin 0)

/-- With the amended definitions, the E3-strict flag is automatic for the unrepaired regression
predicates: `IsBHCCStrictUnrepaired Q ↔ IsBHCCUnrepaired Q`. -/
theorem isBHCCStrict_iff {Q : (Vertex 4 → K) → K} :
    IsBHCCStrictUnrepaired Q ↔ IsBHCCUnrepaired Q :=
  ⟨And.left, fun hQ ↦ ⟨hQ, let ⟨_, _, he, _⟩ := hQ; e3Strict_of_e1Edge he⟩⟩

/-- The E3-strict flag is automatic for the repaired specification (owner §3b):
`IsBHCCStrictPoly P ↔ IsBHCCPoly P`, over every field. -/
theorem isBHCCStrictPoly_iff {P : MvPolynomial (Vertex 4) K} :
    IsBHCCStrictPoly P ↔ IsBHCCPoly P :=
  ⟨And.left, fun hP ↦ ⟨hP, e3Strict_of_e1Edge hP.e1Edge⟩⟩

/-- Saturation: two points of the lift domain with the same eight edge potentials are both in
the solution locus or both outside it. -/
theorem PotentialLift.saturated {Q : (Vertex 4 → K) → K} {i : Fin 4} {γ : MobPair K} {b : Bool}
    {φ : Vertex 3 → RatFun2 K} {R : (Vertex 3 → K) → Prop} {h : MvPolynomial (Vertex 4) K}
    (hL : PotentialLift Q i γ b φ R h) {f f' : Vertex 4 → K} (hf : eval f h ≠ 0)
    (hf' : eval f' h ≠ 0)
    (hΦ : ∀ w, (φ w).eval (f (Fin.insertNth i false w)) (f (Fin.insertNth i true w)) =
      (φ w).eval (f' (Fin.insertNth i false w)) (f' (Fin.insertNth i true w))) :
    f ∈ SolLocus Q γ b ↔ f' ∈ SolLocus Q γ b := by
  obtain ⟨hp, -, he⟩ := hL.2 f hf
  obtain ⟨hp', -, he'⟩ := hL.2 f' hf'
  change LocalPoleFree γ b f ∧ _ ↔ LocalPoleFree γ b f' ∧ _
  rw [he, he', funext hΦ]
  exact and_congr_left' (iff_of_true hp hp')

end PolePoly

/-! ## Project-local Mathlib supplement — escape along a plane curve -/

section PlaneCurve

variable {K : Type*} [Field K]

/-- A divisor of a nonzero polynomial of degree `0` in `X_n` has degree `0` in `X_n`
(project-local: `degreeOf` monotonicity under divisibility over a domain). -/
private theorem degreeOf_eq_zero_of_dvd {σ : Type*} {n : σ} {F L : MvPolynomial σ K}
    (hFL : F ∣ L) (hL : L ≠ 0) (hdeg : L.degreeOf n = 0) : F.degreeOf n = 0 := by
  obtain ⟨c, rfl⟩ := hFL
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hL) (right_ne_zero_of_mul hL)] at hdeg
  omega

/-- `X_k - x` has degree `0` in every other variable. -/
private theorem degreeOf_X_sub_C {σ : Type*} [DecidableEq σ] {j k : σ} (hjk : j ≠ k) (x : K) :
    (X k - C x : MvPolynomial σ K).degreeOf j = 0 := by
  refine Nat.le_zero.mp ((degreeOf_sub_le j _ _).trans ?_)
  simp [degreeOf_X, degreeOf_C, hjk]

/-- `X_k - x` is a nonzero polynomial. -/
private theorem X_sub_C_ne_zero' {σ : Type*} [DecidableEq σ] (k : σ) (x : K) :
    (X k - C x : MvPolynomial σ K) ≠ 0 := by
  intro h
  have := congrArg (eval (Function.update (fun _ ↦ x) k (x + 1))) h
  simp at this

/-- Escape along a plane curve avoiding a finite set: over an algebraically closed field, if
`P(p₀) = 0` and `G(p₀) ≠ 0` then for every finite set `S` some `p ∉ S` has `P(p) = 0` and
`G(p) ≠ 0` (Nullstellensatz for the prime ideal of an irreducible factor of `P` through `p₀`;
project-local). -/
theorem exists_notMem_of_curve [IsAlgClosed K] {P G : MvPolynomial (Fin 2) K} {p₀ : Fin 2 → K}
    (S : Finset (Fin 2 → K)) (hP : eval p₀ P = 0) (hG : eval p₀ G ≠ 0) :
    ∃ p ∉ S, eval p P = 0 ∧ eval p G ≠ 0 := by
  classical
  wlog hP0 : P ≠ 0 generalizing P
  · push Not at hP0
    obtain ⟨p, hpS, -, hpG⟩ := this (P := X 0 - C (p₀ 0)) (by simp) (X_sub_C_ne_zero' _ _)
    exact ⟨p, hpS, by simp [hP0], hpG⟩
  obtain ⟨F, hFmem, hF0⟩ : ∃ F ∈ UniqueFactorizationMonoid.factors P, eval p₀ F = 0 := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP0
    have h := congrArg (eval p₀) hu
    rw [map_mul, hP] at h
    have h' := (mul_eq_zero.mp h).resolve_right (u.isUnit.map (eval p₀)).ne_zero
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h'
    exact h'
  have hFprime : Prime F := UniqueFactorizationMonoid.prime_of_factor F hFmem
  have hFP : F ∣ P := UniqueFactorizationMonoid.dvd_of_mem_factors hFmem
  have hFG : ¬ F ∣ G := fun ⟨c, hc⟩ ↦ hG (by rw [hc, map_mul, hF0, zero_mul])
  have hL : ∀ s : Fin 2 → K, ∃ j, ¬ F ∣ X j - C (s j) := by
    intro s
    by_contra hFL
    push Not at hFL
    have hdeg0 : F.degreeOf 0 = 0 :=
      degreeOf_eq_zero_of_dvd (hFL 1) (X_sub_C_ne_zero' _ _) (degreeOf_X_sub_C (by decide) _)
    have hdeg1 : F.degreeOf 1 = 0 :=
      degreeOf_eq_zero_of_dvd (hFL 0) (X_sub_C_ne_zero' _ _) (degreeOf_X_sub_C (by decide) _)
    have hvars : F.vars = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi ↦ ?_
      rw [mem_vars_iff_degreeOf_ne_zero] at hi
      fin_cases i
      · exact hi hdeg0
      · exact hi hdeg1
    rw [vars_eq_empty_iff_eq_C] at hvars
    rw [hvars, eval_C] at hF0
    exact hFprime.ne_zero (by rw [hvars, hF0, C_0])
  choose js hjs using hL
  have hj : ¬ F ∣ G * ∏ s ∈ S, (X (js s) - C (s (js s))) := by
    intro hd
    rcases hFprime.dvd_or_dvd hd with h1 | h1
    · exact hFG h1
    · obtain ⟨s, -, hs⟩ := (hFprime.dvd_finsetProd_iff _).mp h1
      exact hjs s hs
  have hspan : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hFprime.ne_zero).mpr hFprime
  have hV := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) (Ideal.span {F})
  have hnot : G * ∏ s ∈ S, (X (js s) - C (s (js s))) ∉
      vanishingIdeal K (zeroLocus K (Ideal.span {F})) := by
    rw [hV, Ideal.mem_span_singleton]
    exact hj
  rw [mem_vanishingIdeal_iff] at hnot
  push Not at hnot
  obtain ⟨p, hpZ, hp⟩ := hnot
  rw [mem_zeroLocus_iff] at hpZ
  have hFp := hpZ F (Ideal.mem_span_singleton_self F)
  rw [aeval_eq_eval] at hFp hp
  refine ⟨p, fun hpS ↦ hp ?_, ?_, ?_⟩
  · rw [map_mul, map_prod, Finset.prod_eq_zero hpS (by simp), mul_zero]
  · obtain ⟨c, hc⟩ := hFP
    rw [hc, map_mul, hFp, zero_mul]
  · intro h
    exact hp (by rw [map_mul, h, zero_mul])

/-- Escape along a plane curve: over an algebraically closed field, if `P(p₀) = 0` and
`G(p₀) ≠ 0` then some `p ≠ p₀` has `P(p) = 0` and `G(p) ≠ 0` (project-local). -/
theorem exists_ne_of_curve [IsAlgClosed K] {P G : MvPolynomial (Fin 2) K} {p₀ : Fin 2 → K}
    (hP : eval p₀ P = 0) (hG : eval p₀ G ≠ 0) :
    ∃ p, p ≠ p₀ ∧ eval p P = 0 ∧ eval p G ≠ 0 := by
  obtain ⟨p, hpS, hpP, hpG⟩ := exists_notMem_of_curve {p₀} hP hG
  exact ⟨p, by simpa using hpS, hpP, hpG⟩

end PlaneCurve

/-! ## The positive control `Q*` -/

section Qstar

variable {K : Type*} [Field K]

/-- The vertex `a₀ = 0000` of `Q*` (all false). -/
def qa : Vertex 4 := fun _ ↦ false

/-- The vertex `b₀ = 1100` of `Q*` (true exactly at coordinates `0` and `1`). -/
def qb : Vertex 4 := fun k ↦ decide (k.val < 2)

/-- The positive E1-edge control `Q*(f) = ∑_v f_v + f_{a₀} f_{b₀}`. It is admissible
(`qstarAdmissible`) and satisfies E1-edge over algebraically closed fields (`e1Edge_qstar`); it
is not claimed to be consistent on the `5`-cube and is not a BHCC candidate. -/
def Qstar (f : Vertex 4 → K) : K := ∑ v, f v + f qa * f qb

/-- The vertex `c₀ = 1111`. -/
private def qc : Vertex 4 := fun _ ↦ true

/-- The upper end `ι_i¹ 0` of the `i`-edge at `0 ∈ Vertex 3`. -/
private def qe (i : Fin 4) : Vertex 4 := Fin.insertNth i true (fun _ ↦ false : Vertex 3)

private theorem qa_ne_qb : qa ≠ qb := by decide
private theorem qa_ne_qc : qa ≠ qc := by decide
private theorem qb_ne_qc : qb ≠ qc := by decide
private theorem qe_ne_qa (i : Fin 4) : qe i ≠ qa := by fin_cases i <;> decide
private theorem qe_ne_qb (i : Fin 4) : qe i ≠ qb := by fin_cases i <;> decide
private theorem insertNth_false_zero (i : Fin 4) :
    Fin.insertNth i false (fun _ ↦ false : Vertex 3) = qa := by
  fin_cases i <;> decide

private theorem sum_update (F : Vertex 4 → K) (w : Vertex 4) (z : K) :
    ∑ v, Function.update F w z v = ∑ v, F v + (z - F w) := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ F (Finset.mem_univ w)]
  ring

/-- `Q*` after changing the value at one of `a₀, b₀` (with `o` the other) and at a third
vertex `v₂`. -/
private theorem qstar_update₂ (F : Vertex 4 → K) {v₁ o v₂ : Vertex 4}
    (hv : (v₁ = qa ∧ o = qb) ∨ (v₁ = qb ∧ o = qa)) (h2a : v₂ ≠ qa) (h2b : v₂ ≠ qb) (x y : K) :
    Qstar (Function.update (Function.update F v₁ x) v₂ y) =
      Qstar F + (1 + F o) * (x - F v₁) + (y - F v₂) := by
  unfold Qstar
  rw [sum_update, sum_update]
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [Function.update_of_ne h2a, Function.update_of_ne h2a.symm,
      Function.update_of_ne h2b.symm, Function.update_of_ne qa_ne_qb.symm]
    ring
  · simp [Function.update_of_ne h2b, Function.update_of_ne h2a.symm,
      Function.update_of_ne h2b.symm, Function.update_of_ne qa_ne_qb]
    ring

/-- The admissibility witnesses of `Q*`: the coefficient of `X_v`. -/
noncomputable def _p_BHCC_EdgeControl_qWitness (v : Vertex 4) : MvPolynomial (Vertex 4) K :=
  if v = qa then 1 + X qb else if v = qb then 1 + X qa else 1

private theorem qstar_update_eq (f : Vertex 4 → K) (v : Vertex 4) (y : K) :
    Qstar (Function.update f v y) =
      Qstar (Function.update f v 0) + eval f (_p_BHCC_EdgeControl_qWitness v) * y := by
  unfold Qstar _p_BHCC_EdgeControl_qWitness
  rw [sum_update, sum_update]
  by_cases ha : v = qa
  · subst ha
    simp [Function.update_of_ne qa_ne_qb.symm]
    ring
  by_cases hb : v = qb
  · subst hb
    simp [Function.update_of_ne qa_ne_qb, ha]
    ring
  · simp [Function.update_of_ne (Ne.symm ha), Function.update_of_ne (Ne.symm hb), ha, hb]
    ring

/-- `Q*` is admissible over every field, with witnesses `1 + X_{b₀}` at `a₀`, `1 + X_{a₀}` at
`b₀` and `1` elsewhere. -/
noncomputable def qstarAdmissible : AdmissibleData (Qstar (K := K)) where
  witness := _p_BHCC_EdgeControl_qWitness
  solvable v := by
    refine ⟨fun f y ↦ ?_, ⟨0, ?_⟩, fun f hf ↦ ?_⟩
    · unfold _p_BHCC_EdgeControl_qWitness
      split_ifs with h1 h2
      · subst h1
        simp [Function.update_of_ne qa_ne_qb.symm]
      · subst h2
        simp [Function.update_of_ne qa_ne_qb]
      · simp
    · unfold _p_BHCC_EdgeControl_qWitness
      split_ifs <;> simp
    · refine ⟨-(Qstar (Function.update f v 0)) / eval f (_p_BHCC_EdgeControl_qWitness v), ?_, fun y hy ↦ ?_⟩
      · show Qstar _ = 0
        rw [qstar_update_eq]
        field_simp
        ring
      · change Qstar _ = 0 at hy
        rw [qstar_update_eq] at hy
        field_simp
        linear_combination hy

private theorem qe_ne_qc (i : Fin 4) : qe i ≠ qc := by fin_cases i <;> decide

/-- The inverse Möbius map `g_v⁻¹` at vertex `v` (pull-back map of `SolLocus`). -/
private abbrev gi (γ : MobPair K) (b : Bool) (v : Vertex 4) : GL (Fin 2) K :=
  (component γ (vertexParity b v))⁻¹

private theorem pull_update (γ : MobPair K) (b : Bool) (f : Vertex 4 → K) (v : Vertex 4)
    (x : K) :
    pull γ b (Function.update f v x) = Function.update (pull γ b f) v (mob (gi γ b v) x) := by
  funext w
  by_cases hw : w = v
  · subst hw
    simp [pull]
  · simp [pull, hw]

/-- Substitute `X 0`, `X 1` at `v₁`, `v₂` and the values of `f` elsewhere. -/
private noncomputable def restrict2 (f : Vertex 4 → K) (v₁ v₂ : Vertex 4)
    (p : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 2) K :=
  aeval (fun v ↦ if v = v₂ then X 1 else if v = v₁ then X 0 else C (f v)) p

private theorem eval_restrict2 (f : Vertex 4 → K) {v₁ v₂ : Vertex 4} (h12 : v₁ ≠ v₂)
    (p : MvPolynomial (Vertex 4) K) (q : Fin 2 → K) :
    eval q (restrict2 f v₁ v₂ p) =
      eval (Function.update (Function.update f v₁ (q 0)) v₂ (q 1)) p := by
  unfold restrict2
  rw [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
  refine congrArg (fun x ↦ eval x p) (funext fun v ↦ ?_)
  by_cases h2 : v = v₂
  · subst h2
    simp
  by_cases h1 : v = v₁
  · subst h1
    simp [h2]
  · simp [h1, h2]

omit [Field K] in
private theorem fin2_eta (q : Fin 2 → K) : ![q 0, q 1] = q := by
  funext k
  fin_cases k <;> rfl

/-- The denominator `A₁₀ X_j + A₁₁` of a Möbius map. -/
private noncomputable def denPoly (A : GL (Fin 2) K) (j : Fin 2) : MvPolynomial (Fin 2) K :=
  C (A 1 0) * X j + C (A 1 1)

private theorem eval_denPoly_ne_zero_iff (A : GL (Fin 2) K) (j : Fin 2) (q : Fin 2 → K) :
    eval q (denPoly A j) ≠ 0 ↔ NonPole A (q j) := by
  simp [denPoly, NonPole]

/-- The relation `α μ_A(x) + μ_B(y) = β` with denominators cleared. -/
private theorem exists_curvePoly (A B : GL (Fin 2) K) (α β : K) :
    ∃ M : MvPolynomial (Fin 2) K, ∀ q : Fin 2 → K, NonPole A (q 0) → NonPole B (q 1) →
      (eval q M = 0 ↔ α * mob A (q 0) + mob B (q 1) = β) := by
  refine ⟨C α * (C (A 0 0) * X 0 + C (A 0 1)) * denPoly B 1 +
    (C (B 0 0) * X 1 + C (B 0 1)) * denPoly A 0 - C β * denPoly A 0 * denPoly B 1,
    fun q hA hB ↦ ?_⟩
  have hA' : A 1 0 * q 0 + A 1 1 ≠ 0 := hA
  have hB' : B 1 0 * q 1 + B 1 1 ≠ 0 := hB
  have key : eval q (C α * (C (A 0 0) * X 0 + C (A 0 1)) * denPoly B 1 +
      (C (B 0 0) * X 1 + C (B 0 1)) * denPoly A 0 - C β * denPoly A 0 * denPoly B 1) =
      (A 1 0 * q 0 + A 1 1) * (B 1 0 * q 1 + B 1 1) *
        (α * mob A (q 0) + mob B (q 1) - β) := by
    have e1 : (A 1 0 * q 0 + A 1 1) * mob A (q 0) = A 0 0 * q 0 + A 0 1 := by
      unfold mob
      field_simp
    have e2 : (B 1 0 * q 1 + B 1 1) * mob B (q 1) = B 0 0 * q 1 + B 0 1 := by
      unfold mob
      field_simp
    simp only [denPoly, map_add, map_sub, map_mul, eval_C, eval_X]
    linear_combination (-(α * (B 1 0 * q 1 + B 1 1))) * e1 + (-(A 1 0 * q 0 + A 1 1)) * e2
  rw [key, mul_eq_zero, or_iff_right (mul_ne_zero hA' hB'), sub_eq_zero]

/-- E1-edge for `Q*` over an algebraically closed field (any characteristic). `Q*` is a positive
E1-edge control only: it is not claimed to be consistent and is not a BHCC candidate. -/
theorem e1Edge_qstar [IsAlgClosed K] : E1Edge (Qstar (K := K)) := by
  intro i γ b φ R h hL
  have hinj : ∀ v x y, NonPole (gi γ b v) x → NonPole (gi γ b v) y →
      mob (gi γ b v) x = mob (gi γ b v) y → x = y := by
    intro v x y hx hy hxy
    have := congrArg (mob (component γ (vertexParity b v))) hxy
    rwa [mob_mob_inv hx, mob_mob_inv hy] at this
  -- Step 1: a base point.
  obtain ⟨f₁, hf₁Z, hf₁h⟩ := hL.1.nonempty
  have hf₁h : eval f₁ h ≠ 0 := hf₁h
  have hf₁p : ∀ v, NonPole (gi γ b v) (f₁ v) := hf₁Z.1
  have hu0 : Qstar (pull γ b f₁) = 0 := hf₁Z.2
  -- Step 2: a second solution with the same values at `a₀, e_i` and a different `t`.
  obtain ⟨M, hM⟩ := exists_curvePoly (gi γ b qb) (gi γ b qc) (1 + pull γ b f₁ qa)
    ((1 + pull γ b f₁ qa) * pull γ b f₁ qb + pull γ b f₁ qc)
  have hp₁M : eval ![f₁ qb, f₁ qc] M = 0 :=
    (hM _ (hf₁p qb) (hf₁p qc)).mpr (by simp [pull])
  have hp₁G : eval ![f₁ qb, f₁ qc]
      (denPoly (gi γ b qb) 0 * denPoly (gi γ b qc) 1 * restrict2 f₁ qb qc h) ≠ 0 := by
    rw [map_mul, map_mul, eval_restrict2 _ qb_ne_qc]
    refine mul_ne_zero (mul_ne_zero ((eval_denPoly_ne_zero_iff _ _ _).mpr (hf₁p qb))
      ((eval_denPoly_ne_zero_iff _ _ _).mpr (hf₁p qc))) ?_
    simpa using hf₁h
  obtain ⟨q, hqne, hqM, hqG⟩ := exists_ne_of_curve hp₁M hp₁G
  rw [map_mul, map_mul, eval_restrict2 _ qb_ne_qc] at hqG
  have hq0 : NonPole (gi γ b qb) (q 0) :=
    (eval_denPoly_ne_zero_iff _ _ _).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hqG))
  have hq1 : NonPole (gi γ b qc) (q 1) :=
    (eval_denPoly_ne_zero_iff _ _ _).mp (right_ne_zero_of_mul (left_ne_zero_of_mul hqG))
  have hf₂h := right_ne_zero_of_mul hqG
  have hrel := (hM q hq0 hq1).mp hqM
  have hf₂Z : Function.update (Function.update f₁ qb (q 0)) qc (q 1) ∈ SolLocus Qstar γ b := by
    refine ⟨fun v ↦ ?_, ?_⟩
    · by_cases hvc : v = qc
      · subst hvc
        simpa using hq1
      by_cases hvb : v = qb
      · subst hvb
        simpa [qb_ne_qc] using hq0
      · simpa [hvc, hvb] using hf₁p v
    · show Qstar (pull γ b _) = 0
      rw [pull_update, pull_update, qstar_update₂ _ (Or.inr ⟨rfl, rfl⟩) qa_ne_qc.symm
        qb_ne_qc.symm, hu0]
      linear_combination hrel
  have ht : mob (gi γ b qb) (q 0) ≠ pull γ b f₁ qb := by
    intro heq
    have h1 : mob (gi γ b qc) (q 1) = pull γ b f₁ qc := by
      rw [heq] at hrel
      linear_combination hrel
    apply hqne
    have e0 := hinj qb _ _ hq0 (hf₁p qb) heq
    have e1 := hinj qc _ _ hq1 (hf₁p qc) h1
    funext k
    fin_cases k <;> simp [e0, e1]
  have hf₂a : Function.update (Function.update f₁ qb (q 0)) qc (q 1) qa = f₁ qa := by
    simp [qa_ne_qc, qa_ne_qb]
  have hf₂e : Function.update (Function.update f₁ qb (q 0)) qc (q 1) (qe i) = f₁ (qe i) := by
    simp [qe_ne_qb i, qe_ne_qc i]
  have hf₂b : pull γ b (Function.update (Function.update f₁ qb (q 0)) qc (q 1)) qb =
      mob (gi γ b qb) (q 0) := by
    simp [pull, qb_ne_qc]
  generalize Function.update (Function.update f₁ qb (q 0)) qc (q 1) = f₂
    at hf₂Z hf₂h hf₂a hf₂e hf₂b
  -- Step 3: move along a level curve of the potential of the edge `{a₀, e_i}`.
  obtain ⟨w0, hw0⟩ : ∃ w0 : Vertex 3, w0 = fun _ ↦ false := ⟨_, rfl⟩
  have hw0a : Fin.insertNth i false w0 = qa := hw0 ▸ insertNth_false_zero i
  have hw0e : Fin.insertNth i true w0 = qe i := hw0 ▸ rfl
  have hedge : ∀ w ε, w ≠ w0 → Fin.insertNth i ε w ≠ qa ∧ Fin.insertNth i ε w ≠ qe i := by
    intro w ε hw
    constructor
    · intro h'
      apply hw
      simpa using congrArg (Fin.removeNth i) (h'.trans hw0a.symm)
    · intro h'
      apply hw
      simpa using congrArg (Fin.removeNth i) (h'.trans hw0e.symm)
  have hD₀ : eval ![f₁ qa, f₁ (qe i)] (φ w0).den ≠ 0 := by
    have := (hL.2 f₁ hf₁h).2.1 w0
    rwa [hw0a, hw0e] at this
  have hP₀ : eval ![f₁ qa, f₁ (qe i)] ((φ w0).num * C (eval ![f₁ qa, f₁ (qe i)] (φ w0).den) -
      C (eval ![f₁ qa, f₁ (qe i)] (φ w0).num) * (φ w0).den) = 0 := by
    simp only [map_sub, map_mul, eval_C]
    ring
  have hG₀ : eval ![f₁ qa, f₁ (qe i)] ((φ w0).den * restrict2 f₁ qa (qe i) h *
      restrict2 f₂ qa (qe i) h) ≠ 0 := by
    rw [map_mul, map_mul, eval_restrict2 _ (qe_ne_qa i).symm,
      eval_restrict2 _ (qe_ne_qa i).symm]
    have e1 : eval (Function.update (Function.update f₁ qa (f₁ qa)) (qe i) (f₁ (qe i))) h =
        eval f₁ h := by simp
    have e2 : eval (Function.update (Function.update f₂ qa (f₁ qa)) (qe i) (f₁ (qe i))) h =
        eval f₂ h := by
      rw [← hf₂a, ← hf₂e]
      simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e1, e2]
    exact mul_ne_zero (mul_ne_zero hD₀ hf₁h) hf₂h
  obtain ⟨p', hp'ne, hp'P, hp'G⟩ := exists_ne_of_curve hP₀ hG₀
  rw [map_mul, map_mul, eval_restrict2 _ (qe_ne_qa i).symm,
    eval_restrict2 _ (qe_ne_qa i).symm] at hp'G
  have hden' := left_ne_zero_of_mul (left_ne_zero_of_mul hp'G)
  have hH₁ := right_ne_zero_of_mul (left_ne_zero_of_mul hp'G)
  have hH₂ := right_ne_zero_of_mul hp'G
  have hφ : (φ w0).eval (p' 0) (p' 1) = (φ w0).eval (f₁ qa) (f₁ (qe i)) := by
    unfold RatFun2.eval
    rw [fin2_eta p', div_eq_div_iff hden' hD₀]
    simp only [map_sub, map_mul, eval_C] at hp'P
    linear_combination hp'P
  -- Step 4: the two moved points give two different linear relations through `p₀`.
  have claim : ∀ f, f ∈ SolLocus Qstar γ b → eval f h ≠ 0 → f qa = f₁ qa →
      f (qe i) = f₁ (qe i) →
      eval (Function.update (Function.update f qa (p' 0)) (qe i) (p' 1)) h ≠ 0 →
      (1 + pull γ b f qb) * (mob (gi γ b qa) (p' 0) - pull γ b f₁ qa) +
          (mob (gi γ b (qe i)) (p' 1) - pull γ b f₁ (qe i)) = 0 ∧
        NonPole (gi γ b qa) (p' 0) ∧ NonPole (gi γ b (qe i)) (p' 1) := by
    intro f hfZ hfh hfa hfe hf'h
    have hΦ : ∀ w,
        (φ w).eval (Function.update (Function.update f qa (p' 0)) (qe i) (p' 1)
            (Fin.insertNth i false w))
          (Function.update (Function.update f qa (p' 0)) (qe i) (p' 1)
            (Fin.insertNth i true w)) =
        (φ w).eval (f (Fin.insertNth i false w)) (f (Fin.insertNth i true w)) := by
      intro w
      by_cases hw : w = w0
      · subst hw
        rw [hw0a, hw0e, hfa, hfe]
        simpa [(qe_ne_qa i).symm] using hφ
      · obtain ⟨h1, h2⟩ := hedge w false hw
        obtain ⟨h3, h4⟩ := hedge w true hw
        simp [h1, h2, h3, h4]
    have hZ' := (hL.saturated hf'h hfh hΦ).mpr hfZ
    have hf0 : Qstar (pull γ b f) = 0 := hfZ.2
    have hpa : pull γ b f qa = pull γ b f₁ qa := by
      simp only [pull, hfa]
    have hpe : pull γ b f (qe i) = pull γ b f₁ (qe i) := by
      simp only [pull, hfe]
    refine ⟨?_, ?_, ?_⟩
    · have hq : Qstar (pull γ b _) = 0 := hZ'.2
      rw [pull_update, pull_update, qstar_update₂ _ (Or.inl ⟨rfl, rfl⟩) (qe_ne_qa i)
        (qe_ne_qb i), hf0, hpa, hpe] at hq
      linear_combination hq
    · simpa [(qe_ne_qa i).symm] using hZ'.1 qa
    · simpa using hZ'.1 (qe i)
  obtain ⟨r₁, hX, hY⟩ := claim f₁ hf₁Z hf₁h rfl rfl hH₁
  obtain ⟨r₂, -, -⟩ := claim f₂ hf₂Z hf₂h hf₂a hf₂e hH₂
  rw [hf₂b] at r₂
  have hX' : mob (gi γ b qa) (p' 0) = pull γ b f₁ qa := by
    have hm : (pull γ b f₁ qb - mob (gi γ b qb) (q 0)) *
        (mob (gi γ b qa) (p' 0) - pull γ b f₁ qa) = 0 := by
      linear_combination r₁ - r₂
    rcases mul_eq_zero.mp hm with hm | hm
    · exact absurd (sub_eq_zero.mp hm).symm ht
    · exact sub_eq_zero.mp hm
  have hY' : mob (gi γ b (qe i)) (p' 1) = pull γ b f₁ (qe i) := by
    rw [hX'] at r₁
    linear_combination r₁
  apply hp'ne
  have e0 := hinj qa _ _ hX (hf₁p qa) hX'
  have e1 := hinj (qe i) _ _ hY (hf₁p (qe i)) hY'
  funext k
  fin_cases k <;> simp [e0, e1]

/-! ### E3-strict and E3-core for `Q*` -/

/-- E3-strict for `Q*` over an algebraically closed field (from `e1Edge_qstar`). -/
theorem e3Strict_qstar [IsAlgClosed K] : E3Strict (Qstar (K := K)) :=
  e3Strict_of_e1Edge e1Edge_qstar

/-- The numerator `(A₀₀ + A₁₀) X_v + (A₀₁ + A₁₁)` of `1 + μ_A(X_v)`. -/
private noncomputable def onePlusNum (A : GL (Fin 2) K) (v : Vertex 4) :
    MvPolynomial (Vertex 4) K :=
  C (A 0 0 + A 1 0) * X v + C (A 0 1 + A 1 1)

private theorem eval_onePlusNum_ne_zero_iff {A : GL (Fin 2) K} {v : Vertex 4}
    {f : Vertex 4 → K} (hf : NonPole A (f v)) :
    eval f (onePlusNum A v) ≠ 0 ↔ 1 + mob A (f v) ≠ 0 := by
  have hf' : A 1 0 * f v + A 1 1 ≠ 0 := hf
  have e : (A 1 0 * f v + A 1 1) * mob A (f v) = A 0 0 * f v + A 0 1 := by
    unfold mob
    field_simp
  have key : eval f (onePlusNum A v) = (A 1 0 * f v + A 1 1) * (1 + mob A (f v)) := by
    simp only [onePlusNum, map_add, map_mul, eval_C, eval_X]
    linear_combination (-1 : K) * e
  rw [key]
  exact ⟨fun h ↦ right_ne_zero_of_mul h, fun h ↦ mul_ne_zero hf' h⟩

/-- The domain polynomial `π_{γ,b} W'_{a₀} W'_{b₀}` of the transported admissible domain. -/
private noncomputable def qDom (γ : MobPair K) (b : Bool) : MvPolynomial (Vertex 4) K :=
  polePoly γ b * onePlusNum (gi γ b qb) qb * onePlusNum (gi γ b qa) qa

private theorem eval_qDom_ne_zero_iff (γ : MobPair K) (b : Bool) (f : Vertex 4 → K) :
    eval f (qDom γ b) ≠ 0 ↔
      LocalPoleFree γ b f ∧ 1 + pull γ b f qb ≠ 0 ∧ 1 + pull γ b f qa ≠ 0 := by
  rw [qDom, map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff, eval_polePoly_ne_zero_iff]
  constructor
  · rintro ⟨⟨hp, h1⟩, h2⟩
    exact ⟨hp, (eval_onePlusNum_ne_zero_iff (hp qb)).mp h1,
      (eval_onePlusNum_ne_zero_iff (hp qa)).mp h2⟩
  · rintro ⟨hp, h1, h2⟩
    exact ⟨⟨hp, (eval_onePlusNum_ne_zero_iff (hp qb)).mpr h1⟩,
      (eval_onePlusNum_ne_zero_iff (hp qa)).mpr h2⟩

private theorem qDom_subset (γ : MobPair K) (b : Bool) :
    {f | eval f (qDom γ b) ≠ 0} ⊆ TransDomain qstarAdmissible γ b := by
  intro f hf
  obtain ⟨hp, h1, h2⟩ := (eval_qDom_ne_zero_iff γ b f).mp hf
  refine ⟨hp, fun v ↦ ?_⟩
  show eval (pull γ b f) (_p_BHCC_EdgeControl_qWitness v) ≠ 0
  unfold _p_BHCC_EdgeControl_qWitness
  split_ifs <;> simp [h1, h2]

/-- One stage of the genericity argument: move a point of `Z` with `g ≠ 0` along the slice
`(v₁, c₀)` to a point of `Z` with `g ≠ 0`, the same value at `o`, and `1 + μ_{v₁} ≠ 0`. -/
private theorem qstar_stage [IsAlgClosed K] (γ : MobPair K) (b : Bool) {v₁ o : Vertex 4}
    (hv : (v₁ = qa ∧ o = qb) ∨ (v₁ = qb ∧ o = qa)) (g : MvPolynomial (Vertex 4) K)
    {f : Vertex 4 → K} (hfZ : f ∈ SolLocus Qstar γ b) (hfg : eval f g ≠ 0) :
    ∃ f' ∈ SolLocus Qstar γ b, eval f' g ≠ 0 ∧ f' o = f o ∧ 1 + pull γ b f' v₁ ≠ 0 := by
  have h1c : v₁ ≠ qc := by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hoc : o ≠ qc := by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h1o : v₁ ≠ o := by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hfp : ∀ v, NonPole (gi γ b v) (f v) := hfZ.1
  have hf0 : Qstar (pull γ b f) = 0 := hfZ.2
  obtain ⟨M, hM⟩ := exists_curvePoly (gi γ b v₁) (gi γ b qc) (1 + pull γ b f o)
    ((1 + pull γ b f o) * pull γ b f v₁ + pull γ b f qc)
  have hp₁M : eval ![f v₁, f qc] M = 0 :=
    (hM _ (hfp v₁) (hfp qc)).mpr (by simp [pull])
  have hp₁G : eval ![f v₁, f qc]
      (denPoly (gi γ b v₁) 0 * denPoly (gi γ b qc) 1 * restrict2 f v₁ qc g) ≠ 0 := by
    rw [map_mul, map_mul, eval_restrict2 _ h1c]
    refine mul_ne_zero (mul_ne_zero ((eval_denPoly_ne_zero_iff _ _ _).mpr (hfp v₁))
      ((eval_denPoly_ne_zero_iff _ _ _).mpr (hfp qc))) ?_
    simpa using hfg
  obtain ⟨q, hqS, hqM, hqG⟩ := exists_notMem_of_curve
    {![mob (gi γ b v₁)⁻¹ (-1), mob (gi γ b qc)⁻¹
      ((1 + pull γ b f o) * pull γ b f v₁ + pull γ b f qc + (1 + pull γ b f o))]} hp₁M hp₁G
  rw [map_mul, map_mul, eval_restrict2 _ h1c] at hqG
  have hq0 : NonPole (gi γ b v₁) (q 0) :=
    (eval_denPoly_ne_zero_iff _ _ _).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hqG))
  have hq1 : NonPole (gi γ b qc) (q 1) :=
    (eval_denPoly_ne_zero_iff _ _ _).mp (right_ne_zero_of_mul (left_ne_zero_of_mul hqG))
  have hrel := (hM q hq0 hq1).mp hqM
  refine ⟨Function.update (Function.update f v₁ (q 0)) qc (q 1), ⟨fun v ↦ ?_, ?_⟩,
    right_ne_zero_of_mul hqG, ?_, ?_⟩
  · by_cases hvc : v = qc
    · subst hvc
      simpa using hq1
    by_cases hv1 : v = v₁
    · subst hv1
      simpa [h1c] using hq0
    · simpa [hvc, hv1] using hfp v
  · show Qstar (pull γ b _) = 0
    rw [pull_update, pull_update, qstar_update₂ _ hv qa_ne_qc.symm qb_ne_qc.symm, hf0]
    linear_combination hrel
  · simp [Function.update_of_ne hoc, Function.update_of_ne h1o.symm]
  · intro hzero
    have hpull : pull γ b (Function.update (Function.update f v₁ (q 0)) qc (q 1)) v₁ =
        mob (gi γ b v₁) (q 0) := by
      simp [pull, h1c]
    rw [hpull] at hzero
    have hm : mob (gi γ b v₁) (q 0) = -1 := by linear_combination hzero
    have hm1 : mob (gi γ b qc) (q 1) =
        (1 + pull γ b f o) * pull γ b f v₁ + pull γ b f qc + (1 + pull γ b f o) := by
      rw [hm] at hrel
      linear_combination hrel
    apply hqS
    rw [Finset.mem_singleton]
    have e0 : q 0 = mob (gi γ b v₁)⁻¹ (-1) := by rw [← hm, mob_inv_mob hq0]
    have e1 : q 1 = mob (gi γ b qc)⁻¹
        ((1 + pull γ b f o) * pull γ b f v₁ + pull γ b f qc + (1 + pull γ b f o)) := by
      rw [← hm1, mob_inv_mob hq1]
    funext k
    fin_cases k
    · exact e0
    · exact e1

private theorem nonPole_of_ne' {g : GL (Fin 2) K} {x : K} (hx : x ≠ -(g 1 1) / g 1 0) :
    NonPole g x := by
  intro h
  by_cases hc : g 1 0 = 0
  · have hdet := g.det_ne_zero
    rw [Matrix.det_fin_two] at hdet
    rw [hc, zero_mul, zero_add] at h
    apply hdet
    rw [hc, h]
    ring
  · apply hx
    field_simp
    linear_combination h

/-- Over an infinite field, the solution locus of `Q*` meets the domain `qDom γ b`. -/
private theorem qstar_exists_point [Infinite K] (γ : MobPair K) (b : Bool) :
    ∃ f ∈ SolLocus Qstar γ b, eval f (qDom γ b) ≠ 0 := by
  classical
  set B : Finset K := insert (-1) (Finset.univ.image fun v : Vertex 4 ↦
    -((component γ (vertexParity b v)) 1 1) / (component γ (vertexParity b v)) 1 0) with hB
  have hnp : ∀ v t, t ∉ B → NonPole (component γ (vertexParity b v)) t := by
    intro v t ht
    refine nonPole_of_ne' fun h ↦ ht ?_
    rw [hB, Finset.mem_insert, Finset.mem_image]
    exact Or.inr ⟨v, Finset.mem_univ v, h.symm⟩
  obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset B
  have hr1 : 1 + r ≠ 0 := by
    intro h
    apply hr
    rw [hB, Finset.mem_insert]
    exact Or.inl (by linear_combination h)
  set κ := Qstar (fun _ : Vertex 4 ↦ r) with hκ
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    (B ∪ B.image fun t ↦ r + (r - κ - t) / (1 + r))
  rw [Finset.mem_union, not_or] at hs
  set T := r - κ - (1 + r) * (s - r) with hT
  have hTB : T ∉ B := by
    intro hTm
    apply hs.2
    rw [Finset.mem_image]
    refine ⟨T, hTm, ?_⟩
    rw [hT]
    field_simp
    ring
  set u : Vertex 4 → K := Function.update (Function.update (fun _ ↦ r) qa s) qc T with hu
  have huB : ∀ v, u v ∉ B := by
    intro v
    by_cases hvc : v = qc
    · subst hvc
      simpa [hu] using hTB
    by_cases hva : v = qa
    · subst hva
      simpa [hu, qa_ne_qc] using hs.1
    · simpa [hu, hvc, hva] using hr
  have hu0 : Qstar u = 0 := by
    rw [hu, qstar_update₂ _ (Or.inl ⟨rfl, rfl⟩) qa_ne_qc.symm qb_ne_qc.symm, ← hκ, hT]
    ring
  have hpull : pull γ b (fun v ↦ mob (component γ (vertexParity b v)) (u v)) = u :=
    funext fun v ↦ mob_inv_mob (hnp v _ (huB v))
  refine ⟨fun v ↦ mob (component γ (vertexParity b v)) (u v),
    ⟨fun v ↦ nonPole_inv_mob (hnp v _ (huB v)), ?_⟩, ?_⟩
  · show Qstar (pull γ b _) = 0
    rw [hpull]
    exact hu0
  · rw [eval_qDom_ne_zero_iff, hpull]
    refine ⟨fun v ↦ nonPole_inv_mob (hnp v _ (huB v)), ?_, ?_⟩
    · simpa [hu, qb_ne_qc.symm, qa_ne_qb.symm, Function.update_of_ne qb_ne_qc,
        Function.update_of_ne qa_ne_qb.symm] using hr1
    · have hs1 : s ≠ -1 := fun h ↦ hs.1 (by rw [hB, h]; exact Finset.mem_insert_self _ _)
      simp only [hu, Function.update_of_ne qa_ne_qc, Function.update_self]
      intro h
      exact hs1 (by linear_combination h)

private theorem qstar_genericIn [IsAlgClosed K] (γ : MobPair K) (b : Bool) :
    GenericIn {f | eval f (qDom γ b) ≠ 0} (SolLocus Qstar γ b) := by
  refine ⟨?_, fun g ⟨f, hfZ, hfg⟩ ↦ ?_⟩
  · obtain ⟨f, hfZ, hf⟩ := qstar_exists_point γ b
    exact ⟨f, hfZ, hf⟩
  · obtain ⟨f', hf'Z, hf'g, -, hf'a⟩ := qstar_stage γ b (Or.inl ⟨rfl, rfl⟩) g hfZ hfg
    obtain ⟨f'', hf''Z, hf''g, hf''a, hf''b⟩ := qstar_stage γ b (Or.inr ⟨rfl, rfl⟩) g hf'Z hf'g
    have hpa : pull γ b f'' qa = pull γ b f' qa := by
      simp only [pull, hf''a]
    refine ⟨f'', ⟨hf''Z, (eval_qDom_ne_zero_iff γ b f'').mpr ⟨hf''Z.1, hf''b, ?_⟩⟩, hf''g⟩
    rw [hpa]
    exact hf'a

/-- E3-core for `Q*` and its admissible data `qstarAdmissible`, over an algebraically closed
field (via `e3Core_of_e3Strict` with the domain polynomial `π_{γ,b} W'_{a₀} W'_{b₀}`). `Q*` is not
claimed to satisfy `Consistent5`. -/
theorem e3Core_qstar [IsAlgClosed K] : E3Core (Qstar (K := K)) qstarAdmissible :=
  e3Core_of_e3Strict e3Strict_qstar _ fun γ b ↦
    ⟨qDom γ b, qDom_subset γ b, qstar_genericIn γ b⟩

end Qstar

/-! ## Project-local Mathlib supplement — mixed partials across a factorization -/

section CrossPartial

variable {K : Type*} [Field K]

/-- A variable of `p` along which `p` has degree at most `1` has a nonzero partial derivative
(any characteristic). -/
private theorem pderiv_ne_zero_of_mem_vars {σ : Type*} {p : MvPolynomial σ K} {v : σ}
    (hv : v ∈ p.vars) (hd : p.degreeOf v ≤ 1) : pderiv v p ≠ 0 := by
  classical
  obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
  have h1 : m v ≤ 1 := (monomial_le_degreeOf v hm).trans hd
  have hmv' : m v = 1 := by
    rw [Finsupp.mem_support_iff] at hmv
    omega
  have hle : Finsupp.single v 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    omega
  intro h0
  have h := congrArg (fun q : MvPolynomial σ K ↦ q.coeff (m - Finsupp.single v 1)) h0
  simp only [coeff_pderiv, tsub_add_cancel_of_le hle] at h
  rw [show (0 : MvPolynomial σ K).coeff (m - Finsupp.single v 1) = 0 from rfl] at h
  have hz : (m - Finsupp.single v 1 : σ →₀ ℕ) v = 0 := by simp [hmv']
  rw [hz, Nat.cast_zero, zero_add, mul_one] at h
  exact (mem_support_iff.mp hm) h

/-- A second partial derivative along a variable not occurring in `p` vanishes. -/
private theorem pderiv_pderiv_eq_zero_of_notMem_vars {σ : Type*} {p : MvPolynomial σ K}
    {v : σ} (w : σ) (hv : v ∉ p.vars) : pderiv v (pderiv w p) = 0 := by
  classical
  ext m
  rw [coeff_pderiv, coeff_pderiv, show (0 : MvPolynomial σ K).coeff m = 0 from rfl]
  have hc : p.coeff (m + Finsupp.single v 1 + Finsupp.single w 1) = 0 := by
    by_contra hc
    apply hv
    rw [mem_vars_iff_mem_support]
    refine ⟨_, mem_support_iff.mpr hc, ?_⟩
    rw [Finsupp.mem_support_iff]
    simp
  rw [hc, zero_mul, zero_mul]

/-- Mixed partials across a factorization of a multiaffine polynomial: if `f = g h` with
`deg_{X_i} f ≤ 1` for every `i`, `v ∈ vars g` and `w ∈ vars h`, then `v ≠ w` and
`∂_v ∂_w f ≠ 0` (project-local finite irreducibility test, owner §3b). -/
theorem pderiv_pderiv_ne_zero_of_mul_eq {σ : Type*} {f g h : MvPolynomial σ K}
    (hfgh : f = g * h) (hma : ∀ i, f.degreeOf i ≤ 1) {v w : σ} (hv : v ∈ g.vars)
    (hw : w ∈ h.vars) : v ≠ w ∧ pderiv v (pderiv w f) ≠ 0 := by
  classical
  have hdisj := disjoint_vars_of_mul_eq hfgh hma
  have hvh : v ∉ h.vars := Finset.disjoint_left.mp hdisj hv
  have hwg : w ∉ g.vars := Finset.disjoint_right.mp hdisj hw
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hv
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp at hw
  have hdeg : ∀ i, g.degreeOf i ≤ 1 ∧ h.degreeOf i ≤ 1 := by
    intro i
    have := hma i
    rw [hfgh, degreeOf_mul_eq hg0 hh0] at this
    omega
  refine ⟨fun hvw ↦ hvh (hvw ▸ hw), ?_⟩
  have e : pderiv v (pderiv w f) = pderiv v g * pderiv w h := by
    rw [hfgh, pderiv_mul, pderiv_eq_zero_of_notMem_vars hwg, zero_mul, zero_add, pderiv_mul,
      pderiv_pderiv_eq_zero_of_notMem_vars w hvh, mul_zero, add_zero]
  rw [e]
  exact mul_ne_zero (pderiv_ne_zero_of_mem_vars hv (hdeg v).1)
    (pderiv_ne_zero_of_mem_vars hw (hdeg w).2)

end CrossPartial

/-! ## Absolute irreducibility of `Q*` -/

section QstarIrred

variable {K : Type*} [Field K]

/-- The polynomial form `∑_v X_v + X_{a₀} X_{b₀}` of the E1-edge control `Q*` (owner §3b: the
specification is stated on polynomials). `Q*` is not claimed consistent; not a BHCC candidate. -/
noncomputable def qstarPoly : MvPolynomial (Vertex 4) K := ∑ v, X v + X qa * X qb

/-- The polynomial `qstarPoly` evaluates to `Q*`. -/
theorem polyFn_qstarPoly : polyFn (qstarPoly (K := K)) = Qstar := by
  funext f
  simp [polyFn, qstarPoly, Qstar]

private theorem degreeOf_qstarPoly_le (i : Vertex 4) : (qstarPoly (K := K)).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun v _ ↦ ?_)
    rw [degreeOf_X]
    split_ifs <;> omega
  · refine (degreeOf_mul_le i _ _).trans ?_
    rw [degreeOf_X, degreeOf_X]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) qa_ne_qb
    all_goals omega

private theorem pderiv_qc_qstarPoly : pderiv qc (qstarPoly (K := K)) = 1 := by
  classical
  simp [qstarPoly, Pi.single_apply, qa_ne_qc.symm, qb_ne_qc.symm]

private theorem pderiv_qc_pderiv_qstarPoly (w : Vertex 4) :
    pderiv qc (pderiv w (qstarPoly (K := K))) = 0 := by
  classical
  simp only [qstarPoly, map_add, map_sum, pderiv_mul, pderiv_X]
  by_cases ha : w = qa <;> by_cases hb : w = qb <;>
    simp [Pi.single_apply, apply_ite (pderiv qc), ha, hb, qa_ne_qc.symm, qb_ne_qc.symm]

/-- A nonzero non-unit polynomial over a field has a variable. -/
private theorem vars_nonempty_of_not_isUnit {σ : Type*} {p : MvPolynomial σ K} (hp : p ≠ 0)
    (hu : ¬ IsUnit p) : p.vars.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hv
  rw [vars_eq_empty_iff_eq_C] at hv
  apply hu
  rw [hv]
  refine (isUnit_iff_ne_zero.mpr fun h0 ↦ hp ?_).map C
  rw [hv, h0, C_0]

private theorem qc_mem_vars_qstarPoly : qc ∈ (qstarPoly (K := K)).vars := by
  by_contra hn
  have := pderiv_eq_zero_of_notMem_vars hn
  rw [pderiv_qc_qstarPoly] at this
  exact one_ne_zero this

/-- `qstarPoly` is irreducible over every field (mixed-partial factor test with the third
vertex `c₀ = 1111`). `Q*` is not claimed consistent; not a BHCC candidate. -/
theorem irreducible_qstarPoly : Irreducible (qstarPoly (K := K)) := by
  classical
  have hne : qstarPoly (K := K) ≠ 0 := fun h0 ↦ by
    have := qc_mem_vars_qstarPoly (K := K)
    rw [h0, vars_0] at this
    simp at this
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have := congrArg (pderiv qc) hr
    rw [pderiv_qc_qstarPoly, pderiv_C] at this
    exact one_ne_zero this
  · by_contra hcon
    rw [not_or] at hcon
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact hne (by rw [hgh, zero_mul])
    have hh0 : h ≠ 0 := by
      rintro rfl
      exact hne (by rw [hgh, mul_zero])
    obtain ⟨v, hv⟩ := vars_nonempty_of_not_isUnit hg0 hcon.1
    obtain ⟨w, hw⟩ := vars_nonempty_of_not_isUnit hh0 hcon.2
    have hqc := qc_mem_vars_qstarPoly (K := K)
    rw [hgh] at hqc
    rcases Finset.mem_union.mp (vars_mul g h hqc) with hc | hc
    · exact (pderiv_pderiv_ne_zero_of_mul_eq hgh degreeOf_qstarPoly_le hc hw).2
        (pderiv_qc_pderiv_qstarPoly w)
    · have := (pderiv_pderiv_ne_zero_of_mul_eq hgh degreeOf_qstarPoly_le hv hc).2
      rw [pderiv_qc_qstarPoly, pderiv_one] at this
      exact this rfl

/-- `qstarPoly` is absolutely irreducible over every field (owner §3b admissibility clause), since
its image over `AlgebraicClosure K` is `qstarPoly` there. `Q*` is an E1 control only: it is not
claimed to satisfy `Consistent5` and is not a BHCC candidate. -/
theorem absIrreducible_qstarPoly : AbsIrreducible (qstarPoly (K := K)) := by
  unfold AbsIrreducible
  have e : MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (qstarPoly (K := K)) =
      qstarPoly := by
    simp [qstarPoly]
  rw [e]
  exact irreducible_qstarPoly

end QstarIrred

end IntegrableSystems.BHCC
