module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcBridge
public import IntegrableSystems.BHCC.GlobalO1Branch2.FacetExcludeAllDeg
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDead
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIa

/-!
# World II Subcase S2 (`G ≡ 0`, `Q ∈ J_c`) with `topB(Q) = 0`: Part 1 (Lemma 0, Theorems 1–2, Lemma 3.0)

Pure-kernel formalization of Parts 0–2 and Lemma 3.0 of `docs/conjectures/o1-s2-jc-topb0-proof.md`
(accepted in `20261202-O1-s2-jc-topb0-r3`) over **every infinite field `K` of arbitrary
characteristic**:

- **Section 0 (Shared Utilities, `TopB0Hyp`, Bridges, Reversal, Lemma 0):**
  - `wLowCollapse`, `wLowNonTop`, `revNonTop`, `TopB0Hyp` (using gauge-invariant `A(W_low) ≠ 0`,
    NOT `allDegAlpha ≠ 0`!), `topB0Hyp_of_s2GZeroNorm`, `topB0Hyp_revDirPoly`.
  - Elementary UFD / infinite-field sweep tools: `exists_irred_factor_rename_eq_zero`,
    `dvd_of_irred_degreeOf_eq_one_of_eval_zero_outside`, `polyInVar`,
    `exists_slice_guard_ne_zero`, `const_ratio_or_eval_zero_of_rat_sweep`,
    `mobius_sweep_one_var`, `mobius_two_points`, `peel_mobius_slot`.
  - **Lemma 0:** coprimality of `topASub Q`, `topBSub Q`, nonvanishing of `topBSub Q` and all
    Wronskians `wronskianSub Q v`.
- **Section 1 (Theorem 1):** `wronskianSub_y0_s1Collapse4_eq_zero`: `W_{y₀}|_{S₁^{(0)}} = 0`.
- **Section 2 (Theorem 2):** `exists_topBSub_y0_y3_factor`: `B|_{S₁^{(0)}} = B|_{S₁^{(3)}} = 0`,
  `topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat` with `Bhat ≠ 0`, `w3Sub 0, w3Sub 3 ∉ Bhat.vars`,
  and `evalZeroVar (w3Sub 0) (topASub Q) ≠ 0`, `evalZeroVar (w3Sub 3) (topASub Q) ≠ 0`.
- **Section 3 (Lemma 3.0):** `sub_dvd_of_wLow_eq_zero_unique_pair` (unique same-weight pair
  `W_low`-vanishing divisibility; feeds Theorem 3 in `World2S2JcTopB0Part1b.lean`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
open IntegrableSystems.BHCC.GlobalO1LevelInf

noncomputable section

section TopB0Part1

variable {K : Type*} [Field K]

/-! ## Section 0. Shared Utilities, `TopB0Hyp`, Bridges, Reversal, and Lemma 0 -/

/-- Weight map `NonTop4 → Fin 4` defining the layered diagonal `W_low`. -/
def wLowCollapse (v : NonTop4) : Fin 4 :=
  ⟨Cube.weight v.1, (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) v⟩

/-- Evaluation profile on `NonTop4` corresponding to `W_low(x₀, x₁, x₂, x₃)`. -/
def wLowNonTop (x₀ x₁ x₂ x₃ : K) (v : NonTop4) : K :=
  ![x₀, x₁, x₂, x₃] (wLowCollapse v)

theorem eval_rename_wLowCollapse (F : MvPolynomial NonTop4 K) (x₀ x₁ x₂ x₃ : K) :
    eval ![x₀, x₁, x₂, x₃] (rename wLowCollapse F) = eval (wLowNonTop x₀ x₁ x₂ x₃) F := by
  rw [eval_rename]; rfl

theorem wLowCollapse_comp_s1Collapse4 : ∀ v : NonTop4,
    wLowCollapse (s1Collapse4 v) = wLowCollapse v := by
  decide

theorem wLowCollapse_comp_s1c3 : ∀ v : NonTop4,
    wLowCollapse (s1c3 v) = wLowCollapse v := by
  decide

/-- Reversal involution on `NonTop4`. -/
def revNonTop (v : NonTop4) : NonTop4 :=
  ⟨revVertex v.1, (show ∀ u : NonTop4, revVertex u.1 ≠ top4V by decide) v⟩

theorem revNonTop_involutive : Function.Involutive revNonTop := by
  intro v; apply Subtype.ext; exact revVertex_involutive v.1

theorem revNonTop_injective : Function.Injective revNonTop :=
  revNonTop_involutive.injective

theorem wLowCollapse_revNonTop : ∀ v : NonTop4, wLowCollapse (revNonTop v) = wLowCollapse v := by
  decide

theorem revNonTop_w3Sub_0 : revNonTop (w3Sub 0) = w3Sub 3 := by decide
theorem revNonTop_w3Sub_1 : revNonTop (w3Sub 1) = w3Sub 2 := by decide
theorem revNonTop_w3Sub_2 : revNonTop (w3Sub 2) = w3Sub 1 := by decide
theorem revNonTop_w3Sub_3 : revNonTop (w3Sub 3) = w3Sub 0 := by decide

/-- Bijection swapping the two representative choices between `s1c3` and `revNonTop ∘ s1Collapse4 ∘ revNonTop`. -/
def s1c3Swap (u : NonTop4) : NonTop4 :=
  if u = w1Sub 0 then w1Sub 2
  else if u = w1Sub 2 then w1Sub 0
  else if u = w2Sub 0 1 (by decide) then w2Sub 1 2 (by decide)
  else if u = w2Sub 1 2 (by decide) then w2Sub 0 1 (by decide)
  else u

theorem s1c3Swap_injective : Function.Injective s1c3Swap := by decide

theorem s1Collapse4_revNonTop : ∀ v : NonTop4,
    s1Collapse4 (revNonTop v) = revNonTop (s1c3Swap (s1c3 v)) := by
  decide

/-- Collapse of `NonTop4` onto `topProfile` (identifying all weight-1 and all weight-2 vertices). -/
def topProfCollapse (u : NonTop4) : NonTop4 :=
  if Cube.weight u.1 = 1 then w1Sub 0
  else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide)
  else u

theorem wLowCollapse_topProfCollapse : ∀ u : NonTop4,
    wLowCollapse (topProfCollapse u) = wLowCollapse u := by
  decide

theorem topProfCollapse_s1Collapse4 : ∀ u : NonTop4,
    topProfCollapse (s1Collapse4 u) = topProfCollapse u := by
  decide

private def invTopProf (u : NonTop4) : NonTop4 :=
  if u = w1Sub 0 then w1Sub 1
  else if u = w2Sub 0 1 (by decide) then w2Sub 1 2 (by decide)
  else u

private theorem invTopProf_topProf_s1 : ∀ x : NonTop4,
    s1Collapse4 x ≠ w1Sub 0 → s1Collapse4 x ≠ w2Sub 0 1 (by decide) →
    s1Collapse4 x ≠ w2Sub 0 2 (by decide) → s1Collapse4 x ≠ w2Sub 0 3 (by decide) →
    invTopProf (topProfCollapse (s1Collapse4 x)) = s1Collapse4 x := by
  decide

private theorem s1_topProf_inj : ∀ x y : NonTop4,
    s1Collapse4 x ≠ w1Sub 0 → s1Collapse4 x ≠ w2Sub 0 1 (by decide) →
    s1Collapse4 x ≠ w2Sub 0 2 (by decide) → s1Collapse4 x ≠ w2Sub 0 3 (by decide) →
    s1Collapse4 y ≠ w1Sub 0 → s1Collapse4 y ≠ w2Sub 0 1 (by decide) →
    s1Collapse4 y ≠ w2Sub 0 2 (by decide) → s1Collapse4 y ≠ w2Sub 0 3 (by decide) →
    topProfCollapse (s1Collapse4 x) = topProfCollapse (s1Collapse4 y) →
    s1Collapse4 x = s1Collapse4 y := fun x y hx0 hx01 hx02 hx03 hy0 hy01 hy02 hy03 heq ↦ by
  rw [← invTopProf_topProf_s1 x hx0 hx01 hx02 hx03, ← invTopProf_topProf_s1 y hy0 hy01 hy02 hy03, heq]

/-- Weight-`≤ 2` upper-face vertex embedding `NonTop4 → InitialVertex 4` (injective on weight `≤ 2`). -/
def upperInitMap (r : Fin 5) (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then ⟨Fin.insertNth r true u.1, hw⟩
  else ⟨fun _ ↦ false, by decide⟩

theorem upperInitMap_weight_lt4 : ∀ (r : Fin 5) (u : NonTop4),
    Cube.weight u.1 ≤ 2 → Cube.weight (Fin.insertNth r true u.1) < 4 := by
  decide

theorem upperInitMap_inj_on_le2 : ∀ (r : Fin 5) (u v : NonTop4),
    Cube.weight u.1 ≤ 2 → Cube.weight v.1 ≤ 2 →
    upperInitMap r u = upperInitMap r v → u = v := fun r u v hu hv heq ↦ by
  unfold upperInitMap at heq
  rw [dite_eq_left (upperInitMap_weight_lt4 r u hu),
    dite_eq_left (upperInitMap_weight_lt4 r v hv)] at heq
  have hval := congrArg Subtype.val heq
  apply Subtype.ext; funext i
  simpa using congrFun hval (r.succAbove i)

/-- Evaluation of `rename (upperInitMap r) F` agrees with `eval (upperProf Q a r) F`
whenever `F` only depends on weight-`≤ 2` vertices. -/
theorem eval_rename_upperInitMap (Q : MvPolynomial (Vertex 4) K) (a : InitialData 4 K)
    (r : Fin 5) {F : MvPolynomial NonTop4 K}
    (hF : ∀ u ∈ F.vars, Cube.weight u.1 ≤ 2) :
    eval a (rename (upperInitMap r) F) = eval (upperProf Q a r) F := by
  rw [eval_rename]
  refine eval_congr_vars fun u hu ↦ ?_
  have hw := upperInitMap_weight_lt4 r u (hF u hu)
  dsimp only [Function.comp_apply, upperInitMap]
  rw [dif_pos hw, upperProf_of_lt Q a r u hw]

/-- For an injective map `f`, `(rename f F).vars = F.vars.image f`. -/
theorem vars_rename_of_injective' {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} (hf : Injective f) (F : MvPolynomial σ K) :
    (rename f F).vars = F.vars.image f := by
  ext w
  constructor
  · exact fun hw ↦ vars_rename f F hw
  · intro hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_rename_of_injective hf]
    exact mem_vars_iff_degreeOf_ne_zero.mp hu

/-- `rename (upperInitMap r)` preserves irreducibility for polynomials supported on weight `≤ 2`. -/
theorem irreducible_rename_upperInitMap {r : Fin 5} {P : MvPolynomial NonTop4 K}
    (hP : Irreducible P) (hwt : ∀ u ∈ P.vars, Cube.weight u.1 ≤ 2) :
    Irreducible (rename (upperInitMap r) P) := by
  let V2 := {u : NonTop4 // Cube.weight u.1 ≤ 2}
  have hinj_sub : Injective (Subtype.val : V2 → NonTop4) := Subtype.val_injective
  have hinj_up : Injective (fun u : V2 ↦ upperInitMap r u.1) := fun u v heq ↦
    Subtype.ext (upperInitMap_inj_on_le2 r u.1 v.1 u.2 v.2 heq)
  obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) hinj_sub (p := P)
    (fun u hu ↦ ⟨⟨u, hwt u hu⟩, rfl⟩)
  have hP'_irr : Irreducible P' := by
    refine ⟨fun hu ↦ hP.not_isUnit (by rw [← hP']; exact hu.map _), fun a b hab ↦ ?_⟩
    have hmul : P = rename Subtype.val a * rename Subtype.val b := by
      rw [← hP', hab, map_mul]
    rcases hP.isUnit_or_isUnit hmul with ha | hb
    · left
      obtain ⟨c, hc⟩ := exists_C_of_vars_empty (show a.vars = ∅ from by
        have hC := eq_C_of_isUnit ha
        ext u; simp only [Finset.notMem_empty, iff_false]
        intro hu
        have hmem : u.1 ∈ (rename Subtype.val a).vars := by
          rw [vars_rename_of_injective' hinj_sub]; exact Finset.mem_image_of_mem _ hu
        rw [hC, vars_C] at hmem; exact Finset.notMem_empty _ hmem)
      rw [hc] at ha ⊢
      have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at ha
      exact isUnit_iff_exists_inv.mpr ⟨C c⁻¹, by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
    · right
      obtain ⟨c, hc⟩ := exists_C_of_vars_empty (show b.vars = ∅ from by
        have hC := eq_C_of_isUnit hb
        ext u; simp only [Finset.notMem_empty, iff_false]
        intro hu
        have hmem : u.1 ∈ (rename Subtype.val b).vars := by
          rw [vars_rename_of_injective' hinj_sub]; exact Finset.mem_image_of_mem _ hu
        rw [hC, vars_C] at hmem; exact Finset.notMem_empty _ hmem)
      rw [hc] at hb ⊢
      have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hb
      exact isUnit_iff_exists_inv.mpr ⟨C c⁻¹, by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
  rw [← hP', rename_rename]
  exact irreducible_rename_of_injective hinj_up hP'_irr

/-- `rename (upperInitMap r) P` has degree equal to `P.degreeOf u` at `upperInitMap r u` for `u ∈ P.vars`. -/
theorem degreeOf_rename_upperInitMap {r : Fin 5} {P : MvPolynomial NonTop4 K}
    (hwt : ∀ u ∈ P.vars, Cube.weight u.1 ≤ 2) {u : NonTop4} (hu : u ∈ P.vars) :
    (rename (upperInitMap r) P).degreeOf (upperInitMap r u) = P.degreeOf u := by
  let V2 := {v : NonTop4 // Cube.weight v.1 ≤ 2}
  have hinj_sub : Injective (Subtype.val : V2 → NonTop4) := Subtype.val_injective
  have hinj_up : Injective (upperInitMap r ∘ (Subtype.val : V2 → NonTop4)) := fun v₁ v₂ heq ↦
    Subtype.ext (upperInitMap_inj_on_le2 r v₁.1 v₂.1 v₁.2 v₂.2 heq)
  obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) hinj_sub (p := P)
    (fun v hv ↦ ⟨⟨v, hwt v hv⟩, rfl⟩)
  rw [← hP', rename_rename]
  have h1 := degreeOf_rename_of_injective hinj_up (p := P') (⟨u, hwt u hu⟩ : V2)
  have h2 := degreeOf_rename_of_injective hinj_sub (p := P') (⟨u, hwt u hu⟩ : V2)
  exact h1.trans h2.symm

/-- `vars` of `rename f F` are contained in `F.vars.image f`, with equality when `f` is injective on `F.vars`. -/
theorem vars_rename_eq_image_of_injOn {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} {F : MvPolynomial σ K}
    (hinj : ∀ u ∈ F.vars, ∀ v ∈ F.vars, f u = f v → u = v) :
    (rename f F).vars = F.vars.image f := by
  classical
  let S := {u : σ // u ∈ F.vars}
  have hsub : Injective (Subtype.val : S → σ) := Subtype.val_injective
  have hfS : Injective (f ∘ (Subtype.val : S → σ)) := fun u v h ↦ Subtype.ext (hinj u.1 u.2 v.1 v.2 h)
  obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) hsub (p := F)
    (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
  rw [← hF', rename_rename, vars_rename_of_injective' hfS, vars_rename_of_injective' hsub,
    Finset.image_image]

/-- If `F ≠ 0` and `rename f F = 0`, then `F` has an irreducible factor `P` with `rename f P = 0`. -/
theorem exists_irred_factor_rename_eq_zero {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {F : MvPolynomial σ K} (hF : F ≠ 0) (f : σ → τ) (h0 : rename f F = 0) :
    ∃ P : MvPolynomial σ K, Irreducible P ∧ P ∣ F ∧ rename f P = 0 := by
  classical
  obtain ⟨s, hs_prime, hs_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  obtain ⟨u, hu⟩ := hs_ass
  have hu_ne : rename f (u : MvPolynomial σ K) ≠ 0 := by
    have hC := eq_C_of_isUnit u.isUnit
    have hcoeff : (u : MvPolynomial σ K).coeff 0 ≠ 0 := fun hc ↦ u.ne_zero (by rw [hC, hc, map_zero])
    rw [hC, rename_C]; exact C_ne_zero.mpr hcoeff
  have hprod0 : rename f s.prod = 0 := by
    have h1 := congrArg (rename f) hu
    rw [map_mul, h0] at h1
    exact (mul_eq_zero.mp h1).resolve_right hu_ne
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
  obtain ⟨P, hP_mem, hP_zero⟩ := Multiset.mem_map.mp hprod0
  exact ⟨P, (hs_prime P hP_mem).irreducible,
    by rw [← hu]; exact dvd_mul_of_dvd_left (Multiset.dvd_prod hP_mem) _, hP_zero⟩

/-- Elementary prime divisibility on a Zariski-open subset of a multiaffine irreducible hypersurface. -/
theorem dvd_of_irred_degreeOf_eq_one_of_eval_zero_outside [Infinite K]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {q G F : MvPolynomial σ K} {w₀ : σ}
    (hq_irr : Irreducible q) (hq_deg : q.degreeOf w₀ = 1) (hqG : ¬ q ∣ G)
    (hvan : ∀ a : σ → K, eval a q = 0 → eval a G ≠ 0 → eval a F = 0) :
    q ∣ F := by
  have hdvd : q ∣ G * F := dvd_of_irred_degreeOf_eq_one_of_eval_zero hq_irr hq_deg fun a ha ↦ by
    rw [map_mul]
    by_cases hGa : eval a G = 0
    · rw [hGa, zero_mul]
    · rw [hvan a ha hGa, mul_zero]
  exact ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr).dvd_or_dvd hdvd).resolve_left hqG

/-- Univariate slice of `F : MvPolynomial σ K` in variable `v` at point `a`. -/
def polyInVar {σ : Type*} [DecidableEq σ] (v : σ) (a : σ → K) (F : MvPolynomial σ K) :
    Polynomial K :=
  aeval (Function.update (fun u ↦ Polynomial.C (a u)) v Polynomial.X) F

theorem eval_polyInVar {σ : Type*} [DecidableEq σ] (v : σ) (a : σ → K) (F : MvPolynomial σ K)
    (t : K) :
    (polyInVar v a F).eval t = eval (Function.update a v t) F := by
  unfold polyInVar
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p u ih =>
    simp only [map_mul, Polynomial.eval_mul, aeval_X, eval_X, ih]
    by_cases huv : u = v
    · subst huv; simp
    · simp [Function.update_of_ne huv]

/-- If `F ≠ 0`, there is a nonzero guard `G` with `G.vars ⊆ F.vars`, `v ∉ G.vars`, and
`eval a G ≠ 0 → polyInVar v a F ≠ 0`. -/
theorem exists_slice_guard_ne_zero {σ : Type*} [DecidableEq σ] (v : σ)
    {F : MvPolynomial σ K} (hF : F ≠ 0) :
    ∃ G : MvPolynomial σ K, G ≠ 0 ∧ v ∉ G.vars ∧ G.vars ⊆ F.vars ∧
      ∀ a : σ → K, eval a G ≠ 0 → polyInVar v a F ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hF
  let k : ℕ := m v
  let G : MvPolynomial σ K :=
    ∑ d ∈ F.support.filter (fun d ↦ d v = k), monomial (d - Finsupp.single v k) (F.coeff d)
  have hG_ne : G ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (m - Finsupp.single v k)) h0
    rw [MvPolynomial.coeff_zero, coeff_sum] at hc
    rw [Finset.sum_eq_single m] at hc
    · rw [coeff_monomial, if_pos rfl] at hc
      exact mem_support_iff.mp hm hc
    · intro d hd hdm
      rw [coeff_monomial, if_neg]
      intro heq
      apply hdm
      ext u
      have hu := congrArg (fun f : σ →₀ ℕ ↦ f u) heq
      simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hu
      by_cases huv : v = u
      · subst huv; exact (Finset.mem_filter.mp hd).2
      · simp [huv] at hu; exact hu
    · intro hm'; exact absurd (Finset.mem_filter.mpr ⟨hm, (rfl : m v = k)⟩) hm'
  have hGv : v ∉ G.vars := by
    intro hv
    obtain ⟨d, hd, hdv⟩ := (mem_vars_iff_mem_support v).mp hv
    have hc : G.coeff d ≠ 0 := mem_support_iff.mp hd
    rw [coeff_sum] at hc
    obtain ⟨e, he, hce⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [coeff_monomial] at hce
    split_ifs at hce with hed
    · have hdv0 : d v = 0 := by
        rw [← hed]; simp [(Finset.mem_filter.mp he).2]
      exact Finsupp.mem_support_iff.mp hdv hdv0
    · exact absurd rfl hce
  have hGsub : G.vars ⊆ F.vars := by
    intro u hu
    obtain ⟨d, hd, hdu⟩ := (mem_vars_iff_mem_support u).mp hu
    have hc : G.coeff d ≠ 0 := mem_support_iff.mp hd
    rw [coeff_sum] at hc
    obtain ⟨e, he, hce⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [coeff_monomial] at hce
    split_ifs at hce with hed
    · have heu : e u ≠ 0 := by
        intro h0
        apply Finsupp.mem_support_iff.mp hdu
        rw [← hed, Finsupp.tsub_apply, h0, Nat.zero_sub]
      exact (mem_vars_iff_mem_support u).mpr ⟨e, (Finset.mem_filter.mp he).1, Finsupp.mem_support_iff.mpr heu⟩
    · exact absurd rfl hce
  have hcoeff (a : σ → K) : (polyInVar v a F).coeff k = eval a G := by
    unfold polyInVar G
    conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff]
    rw [map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not F.support (fun d ↦ d v = k)]
    have hmon (d : σ →₀ ℕ) :
        aeval (Function.update (fun u ↦ Polynomial.C (a u)) v Polynomial.X)
          (monomial d (F.coeff d)) =
        Polynomial.C (F.coeff d * (d - Finsupp.single v (d v)).prod (fun u e ↦ a u ^ e)) *
          Polynomial.X ^ d v := by
      rw [monomial_eq, map_mul, aeval_C, Polynomial.algebraMap_eq, Finsupp.prod, map_prod]
      have hprod : ∏ u ∈ d.support,
          (Function.update (fun u ↦ Polynomial.C (a u)) v Polynomial.X u) ^ d u =
          Polynomial.C ((d - Finsupp.single v (d v)).prod (fun u e ↦ a u ^ e)) *
            Polynomial.X ^ d v := by
        rw [Finsupp.prod, map_prod]
        have hsupp : (d - Finsupp.single v (d v)).support = d.support.erase v := by
          ext u; simp only [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.tsub_apply,
            Finsupp.single_apply]
          by_cases huv : u = v
          · subst huv; simp
          · simp [huv, Ne.symm huv]
        rw [hsupp]
        by_cases hvm : v ∈ d.support
        · rw [← Finset.mul_prod_erase d.support _ hvm, mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun u hu ↦ ?_
            have huv : u ≠ v := (Finset.mem_erase.mp hu).1
            rw [Function.update_of_ne huv, ← map_pow]
            congr 1; simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm huv]
          · simp
        · have hdv0 : d v = 0 := Finsupp.notMem_support_iff.mp hvm
          rw [hdv0, pow_zero, mul_one, Finset.erase_eq_of_notMem hvm]
          refine Finset.prod_congr rfl fun u hu ↦ ?_
          have huv : u ≠ v := fun h ↦ hvm (h ▸ hu)
          rw [Function.update_of_ne huv, ← map_pow]
          congr 1; simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm huv]
      have hmap : ∀ u ∈ d.support,
          aeval (Function.update (fun u ↦ Polynomial.C (a u)) v Polynomial.X)
            ((X u : MvPolynomial σ K) ^ d u) =
          (Function.update (fun u ↦ Polynomial.C (a u)) v Polynomial.X u) ^ d u := fun u _ ↦ by
        rw [map_pow, aeval_X]
      rw [Finset.prod_congr rfl hmap, hprod, ← mul_assoc, ← map_mul]
    have hrest : ∑ d ∈ F.support.filter (fun d ↦ ¬ d v = k),
        (aeval (Function.update (fun u ↦ Polynomial.C (a u)) v Polynomial.X)
          (monomial d (F.coeff d))).coeff k = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        rw [hmon d, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          if_neg (Ne.symm (Finset.mem_filter.mp hd).2), mul_zero]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdk : d v = k := (Finset.mem_filter.mp hd).2
    rw [hmon d, hdk, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one,
      eval_monomial]
  exact ⟨G, hG_ne, hGv, hGsub, fun a ha h0 ↦ ha (by rw [← hcoeff a, h0, Polynomial.coeff_zero])⟩

/-- **Arbitrary-Degree Rational Sweep Lemma:** if `p(num(t) / den(t)) = 0` for all `t` outside
the roots of `den * q` (`den ≠ 0`, `q ≠ 0`), then either `p = 0` or `num = C r * den`. -/
theorem const_ratio_or_eval_zero_of_rat_sweep [Infinite K]
    (p num den q : Polynomial K) (hden : den ≠ 0) (hq : q ≠ 0)
    (hvan : ∀ t : K, den.eval t ≠ 0 → q.eval t ≠ 0 → p.eval (num.eval t / den.eval t) = 0) :
    p = 0 ∨ ∃ r : K, num = Polynomial.C r * den := by
  classical
  by_cases hp : p = 0
  · exact Or.inl hp
  · right
    let S : Finset K := p.roots.toFinset
    have hprod : ∏ r ∈ S, (num - Polynomial.C r * den) = 0 := by
      refine poly_eq_zero_of_eval_zero_outside _ (den * q) (mul_ne_zero hden hq) fun t ht ↦ ?_
      rw [Polynomial.eval_mul] at ht
      have hdt : den.eval t ≠ 0 := left_ne_zero_of_mul ht
      have hqt : q.eval t ≠ 0 := right_ne_zero_of_mul ht
      have hroot : num.eval t / den.eval t ∈ S :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hvan t hdt hqt))
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero hroot ?_
      simp [div_mul_cancel₀ _ hdt]
    obtain ⟨r, _, hr⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact ⟨r, sub_eq_zero.mp hr⟩

/-- **One-Variable Möbius Sweep Lemma:** if `c₁ * d₀ - c₀ * d₁ ≠ 0` and
`eval (update g u ((c₀ + c₁ * t)/(d₀ + d₁ * t))) P = 0` outside the roots of `den * q`,
then `eval (update g u z) P = 0` for EVERY `z : K`. -/
theorem mobius_sweep_one_var [Infinite K] {σ : Type*} [DecidableEq σ]
    (g : σ → K) (u : σ) (P : MvPolynomial σ K)
    (c₀ c₁ d₀ d₁ : K) (hdet : c₁ * d₀ - c₀ * d₁ ≠ 0)
    (q : Polynomial K) (hq : q ≠ 0)
    (hvan : ∀ t : K, d₀ + d₁ * t ≠ 0 → q.eval t ≠ 0 →
      eval (Function.update g u ((c₀ + c₁ * t) / (d₀ + d₁ * t))) P = 0) :
    ∀ z : K, eval (Function.update g u z) P = 0 := by
  let num : Polynomial K := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X
  let den : Polynomial K := Polynomial.C d₀ + Polynomial.C d₁ * Polynomial.X
  have hden : den ≠ 0 := fun h0 ↦ hdet (by
    have h00 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
    have h01 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
    simp [den] at h00 h01
    rw [h00, h01]; ring)
  rcases const_ratio_or_eval_zero_of_rat_sweep (polyInVar u g P) num den q hden hq (fun t hdt hqt ↦ by
    rw [eval_polyInVar]
    have hnt : num.eval t = c₀ + c₁ * t := by simp [num]
    have hdt' : den.eval t = d₀ + d₁ * t := by simp [den]
    rw [hdt'] at hdt; rw [hnt, hdt']
    exact hvan t hdt hqt) with hp0 | ⟨r, hr⟩
  · intro z; rw [← eval_polyInVar, hp0, Polynomial.eval_zero]
  · exfalso; apply hdet
    have h0 := congrArg (fun f : Polynomial K ↦ f.coeff 0) hr
    have h1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) hr
    simp [num, den] at h0 h1
    rw [h0, h1]; ring

/-- Two distinct outputs of a non-constant Möbius map avoiding a nonzero polynomial `q`. -/
theorem mobius_two_points [Infinite K] (c₀ c₁ d₀ d₁ : K) (hdet : c₁ * d₀ - c₀ * d₁ ≠ 0)
    (q : Polynomial K) (hq : q ≠ 0) :
    ∃ t₁ t₂ : K,
      d₀ + d₁ * t₁ ≠ 0 ∧ q.eval t₁ ≠ 0 ∧
      d₀ + d₁ * t₂ ≠ 0 ∧ q.eval t₂ ≠ 0 ∧
      (c₀ + c₁ * t₁) / (d₀ + d₁ * t₁) ≠ (c₀ + c₁ * t₂) / (d₀ + d₁ * t₂) := by
  classical
  let den : Polynomial K := Polynomial.C d₀ + Polynomial.C d₁ * Polynomial.X
  have hden : den ≠ 0 := fun h0 ↦ hdet (by
    have h00 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
    have h01 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
    simp [den] at h00 h01
    rw [h00, h01]; ring)
  let bad : Finset K := den.roots.toFinset ∪ q.roots.toFinset
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset bad
  obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ bad)
  have hne : t₂ ≠ t₁ := fun h ↦ ht₂ (Finset.mem_insert.mpr (Or.inl h))
  have ht₁_den : d₀ + d₁ * t₁ ≠ 0 := fun h0 ↦ ht₁ (Finset.mem_union_left _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hden).mpr (by simpa [den] using h0))))
  have ht₁_q : q.eval t₁ ≠ 0 := fun h0 ↦ ht₁ (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0)))
  have ht₂_not : t₂ ∉ bad := fun h ↦ ht₂ (Finset.mem_insert_of_mem h)
  have ht₂_den : d₀ + d₁ * t₂ ≠ 0 := fun h0 ↦ ht₂_not (Finset.mem_union_left _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hden).mpr (by simpa [den] using h0))))
  have ht₂_q : q.eval t₂ ≠ 0 := fun h0 ↦ ht₂_not (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0)))
  refine ⟨t₁, t₂, ht₁_den, ht₁_q, ht₂_den, ht₂_q, fun heq ↦ ?_⟩
  have hcross : (c₀ + c₁ * t₁) * (d₀ + d₁ * t₂) = (c₀ + c₁ * t₂) * (d₀ + d₁ * t₁) :=
    (div_eq_div_iff ht₁_den ht₂_den).mp heq
  have hfac : (c₁ * d₀ - c₀ * d₁) * (t₁ - t₂) = 0 := by linear_combination hcross
  exact hne.symm (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdet))

/-- Relating `eval g (topASub Q)` to `eval (extTop4 g 0) (pderiv top4V Q)`. -/
theorem eval_topASub_eq_eval_pderiv (Q : MvPolynomial (Vertex 4) K) (g : NonTop4 → K) :
    eval g (topASub Q) = eval (extTop4 g 0) (pderiv top4V Q) :=
  eval_restrictNonTop (pderiv top4V Q) g

/-- Relating `eval g (topBSub Q)` to `eval (extTop4 g 0) (killVarBT top4V Q)`. -/
theorem eval_topBSub_eq_eval_killVarBT (Q : MvPolynomial (Vertex 4) K) (g : NonTop4 → K) :
    eval g (topBSub Q) = eval (extTop4 g 0) (killVarBT top4V Q) := by
  rw [topBSub, eval_restrictNonTop]
  unfold killVarBT
  rw [eval_eval₂]
  have hid : (MvPolynomial.eval (extTop4 g 0)).comp C = RingHom.id K := by ext c; simp
  change eval (extTop4 g 0) Q = eval₂ ((MvPolynomial.eval (extTop4 g 0)).comp C) _ Q
  rw [hid]
  change eval (extTop4 g 0) Q = eval _ Q
  refine congrArg (fun f ↦ eval f Q) (funext fun v ↦ ?_)
  by_cases hv : v = top4V
  · subst hv; simp [extTop4]
  · simp [hv, extTop4]

/-- `topASub (revDirPoly Q) = rename revNonTop (topASub Q)`. -/
theorem topASub_revDirPoly' [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    topASub (revDirPoly Q) = rename revNonTop (topASub Q) := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
  rw [map_sub, eval_rename, eval_topASub_eq_eval_pderiv, eval_topASub_eq_eval_pderiv]
  have hQMA := isMultiAffine_revDirPoly hMA
  have h1 := eval_update_linear (hQMA top4V) (extTop4 g 0) 1
  have h0 := eval_update_linear (hQMA top4V) (extTop4 g 0) 0
  have h1' := eval_update_linear (hMA top4V) (extTop4 (g ∘ revNonTop) 0) 1
  have h0' := eval_update_linear (hMA top4V) (extTop4 (g ∘ revNonTop) 0) 0
  have hrev (t : K) : eval (update (extTop4 g 0) top4V t) (revDirPoly Q) =
      eval (update (extTop4 (g ∘ revNonTop) 0) top4V t) Q := by
    rw [eval_revDirPoly]; refine congrArg (fun f ↦ eval f Q) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; have hr : revVertex top4V = top4V := by decide
      simp [hr]
    · have hr : revVertex v ≠ top4V := (show ∀ u : NonTop4, revVertex u.1 ≠ top4V by decide) ⟨v, hv⟩
      simp [hv, hr, extTop4, revNonTop]
  have htop : eval (extTop4 g 0) (pderiv top4V (revDirPoly Q)) =
      eval (extTop4 (g ∘ revNonTop) 0) (pderiv top4V Q) := by
    linear_combination (hrev 1 - h1 + h1') - (hrev 0 - h0 + h0')
  rw [htop, sub_self]

/-- `topBSub (revDirPoly Q) = rename revNonTop (topBSub Q)`. -/
theorem topBSub_revDirPoly' [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    topBSub (revDirPoly Q) = rename revNonTop (topBSub Q) := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
  rw [map_sub, eval_rename, topBSub, topBSub, eval_restrictNonTop, eval_restrictNonTop,
    eval_revDirPoly]
  have harg : (fun v : Vertex 4 ↦ extTop4 g 0 (revVertex v)) = extTop4 (g ∘ revNonTop) 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; have hr : revVertex top4V = top4V := by decide
      simp [hr, extTop4]
    · have hr : revVertex v ≠ top4V := (show ∀ u : NonTop4, revVertex u.1 ≠ top4V by decide) ⟨v, hv⟩
      simp [hv, hr, extTop4, revNonTop]
  rw [harg, sub_self]

/-- `pderiv v (rename e F) = rename e (pderiv (e⁻¹ v) F)` for an involution `e`. -/
theorem pderiv_rename_involution {σ : Type*} [DecidableEq σ] {e : σ → σ}
    (he : Function.Involutive e) (v : σ) (F : MvPolynomial σ K) :
    pderiv v (rename e F) = rename e (pderiv (e v) F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, ih, smul_eq_mul]
    by_cases huv : u = e v
    · subst huv; rw [he v, pderiv_X_self, pderiv_X_self]; simp [he v]
    · have hne : e u ≠ v := fun h ↦ huv (by rw [← he u, h])
      rw [pderiv_X_of_ne hne.symm, pderiv_X_of_ne (Ne.symm huv)]; simp

/-- **Core Hypothesis Bundle for `topB = 0` (arbitrary characteristic `[Infinite K]`):**
uses the gauge-invariant condition `rename wLowCollapse (topASub Q) ≠ 0` (NOT `allDegAlpha Q ≠ 0`!),
`y₀`-Wronskian vanishing on `S₁^{(0)}` for both `Q` and `revDirPoly Q` (Theorem 1), and `topB = 0`. -/
structure TopB0Hyp (Q : MvPolynomial (Vertex 4) K) : Prop where
  cand : AllDegCandidate Q
  wLowA_ne : rename wLowCollapse (topASub Q) ≠ 0
  s1_wy0_zero : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0
  s1_wy3_zero : rename s1Collapse4 (wronskianSub (revDirPoly Q) (w3Sub 0)) = 0
  topB_zero : ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
    eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0

theorem TopB0Hyp.wLowB_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : TopB0Hyp Q) :
    rename wLowCollapse (topBSub Q) = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 4) K)) one_ne_zero fun x _ ↦ ?_
  have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  rw [hx, eval_rename_wLowCollapse, eval_topBSub_eq_eval_killVarBT]
  have hprof : extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0 =
      topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
    funext v; unfold extTop4 wLowNonTop wLowCollapse topProfile
    fin_cases v <;> rfl
  rw [hprof]
  exact h.topB_zero (x 0) (x 1) (x 2) (fun _ ↦ x 3)

theorem TopB0Hyp.s1A_ne {Q : MvPolynomial (Vertex 4) K} (h : TopB0Hyp Q) :
    rename s1Collapse4 (topASub Q) ≠ 0 := fun h0 ↦ h.wLowA_ne <| by
  have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
    funext fun v ↦ (wLowCollapse_comp_s1Collapse4 v).symm
  rw [hc, ← rename_rename, h0, map_zero]

theorem TopB0Hyp.topProfB_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : TopB0Hyp Q) :
    rename topProfCollapse (topBSub Q) = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
  rw [eval_rename, eval_topBSub_eq_eval_killVarBT]
  have hprof : extTop4 (g ∘ topProfCollapse) 0 =
      topProfile (g bSub) (g (w1Sub 0)) (g (w2Sub 0 1 (by decide)))
        ![g (w3Sub 0), g (w3Sub 1), g (w3Sub 2), g (w3Sub 3)] 0 := by
    funext v; unfold extTop4 topProfCollapse topProfile
    by_cases hv : v = top4V
    · subst hv; simp [show Cube.weight top4V = 4 by decide]
    · simp only [dite_eq_right hv, Function.comp_apply]
      have hcases : ∀ u : NonTop4,
          (if Cube.weight u.1 = 1 then w1Sub 0 else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide) else u) =
          (if Cube.weight u.1 = 0 then bSub else if Cube.weight u.1 = 1 then w1Sub 0
           else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide)
           else ![w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3] (GlobalO1LevelIdeal.lagW3Idx u.1)) := by decide
      have hu := hcases ⟨v, hv⟩
      dsimp only at hu; rw [hu]
      have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
      by_cases h0 : Cube.weight v = 0
      · simp [h0]
      · by_cases h1 : Cube.weight v = 1
        · simp [h1]
        · by_cases h2 : Cube.weight v = 2
          · simp [h2]
          · have h3 : Cube.weight v = 3 := by omega
            simp only [h3, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
            generalize GlobalO1LevelIdeal.lagW3Idx v = idx; fin_cases idx <;> rfl
  rw [hprof]
  exact h.topB_zero _ _ _ _

/-- Internal `W_low` first-order vanishing bundle used ONLY to establish Theorem 1
(`wronskianSub_y0_s1Collapse4_eq_zero`) for `S2GZeroNorm Q`. -/
structure TopB0WLowHyp (Q : MvPolynomial (Vertex 4) K) : Prop where
  cand : AllDegCandidate Q
  wLowA_ne : rename wLowCollapse (topASub Q) ≠ 0
  wLowB_pderiv : ∀ v : NonTop4, Cube.weight v.1 = 2 → rename wLowCollapse (pderiv v (topBSub Q)) = 0
  topB_zero : ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
    eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0

private theorem TopB0WLowHyp.wLowB_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : TopB0WLowHyp Q) :
    rename wLowCollapse (topBSub Q) = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 4) K)) one_ne_zero fun x _ ↦ ?_
  have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  rw [hx, eval_rename_wLowCollapse, eval_topBSub_eq_eval_killVarBT]
  have hprof : extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0 =
      topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
    funext v; unfold extTop4 wLowNonTop wLowCollapse topProfile
    fin_cases v <;> rfl
  rw [hprof]
  exact h.topB_zero (x 0) (x 1) (x 2) (fun _ ↦ x 3)

private theorem TopB0WLowHyp.s1A_ne {Q : MvPolynomial (Vertex 4) K} (h : TopB0WLowHyp Q) :
    rename s1Collapse4 (topASub Q) ≠ 0 := fun h0 ↦ h.wLowA_ne <| by
  have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
    funext fun v ↦ (wLowCollapse_comp_s1Collapse4 v).symm
  rw [hc, ← rename_rename, h0, map_zero]

private theorem TopB0WLowHyp.topProfB_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : TopB0WLowHyp Q) :
    rename topProfCollapse (topBSub Q) = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
  rw [eval_rename, eval_topBSub_eq_eval_killVarBT]
  have hprof : extTop4 (g ∘ topProfCollapse) 0 =
      topProfile (g bSub) (g (w1Sub 0)) (g (w2Sub 0 1 (by decide)))
        ![g (w3Sub 0), g (w3Sub 1), g (w3Sub 2), g (w3Sub 3)] 0 := by
    funext v; unfold extTop4 topProfCollapse topProfile
    by_cases hv : v = top4V
    · subst hv; simp [show Cube.weight top4V = 4 by decide]
    · simp only [dite_eq_right hv, Function.comp_apply]
      have hcases : ∀ u : NonTop4,
          (if Cube.weight u.1 = 1 then w1Sub 0 else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide) else u) =
          (if Cube.weight u.1 = 0 then bSub else if Cube.weight u.1 = 1 then w1Sub 0
           else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide)
           else ![w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3] (GlobalO1LevelIdeal.lagW3Idx u.1)) := by decide
      have hu := hcases ⟨v, hv⟩
      dsimp only at hu; rw [hu]
      have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
      by_cases h0 : Cube.weight v = 0
      · simp [h0]
      · by_cases h1 : Cube.weight v = 1
        · simp [h1]
        · by_cases h2 : Cube.weight v = 2
          · simp [h2]
          · have h3 : Cube.weight v = 3 := by omega
            simp only [h3, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
            generalize GlobalO1LevelIdeal.lagW3Idx v = idx; fin_cases idx <;> rfl
  rw [hprof]
  exact h.topB_zero _ _ _ _

/-- Internal bridge from `S2GZeroNorm Q` + `topB = 0` to `TopB0WLowHyp Q`. -/
theorem topB0WLowHyp_of_s2GZeroNorm23 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm23 Q)
    (htopB0 : ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0) :
    TopB0WLowHyp Q where
  cand := hN.cand
  wLowA_ne := by
    intro h0
    apply hN.alpha_ne
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun m _ ↦ ?_
    rw [eval_allDegAlpha]
    have hdiff (a : K) :
        eval ![a, m 0, m 1, m 2, 1] (layerPoly Q) - eval ![a, m 0, m 1, m 2, 0] (layerPoly Q) =
          eval (wLowNonTop a (m 0) (m 1) (m 2)) (topASub Q) := by
      rw [eval_topASub_eq_eval_pderiv]
      have h1 := eval_update_linear (hN.cand.multiAffine top4V) (extTop4 (wLowNonTop a (m 0) (m 1) (m 2)) 0) 1
      have h0' := eval_update_linear (hN.cand.multiAffine top4V) (extTop4 (wLowNonTop a (m 0) (m 1) (m 2)) 0) 0
      have hl (t : K) : eval ![a, m 0, m 1, m 2, t] (layerPoly Q) =
          eval (update (extTop4 (wLowNonTop a (m 0) (m 1) (m 2)) 0) top4V t) Q := by
        rw [eval_layerPoly]; refine congrArg (fun f ↦ eval f Q) (funext fun v ↦ ?_)
        by_cases hv : v = top4V
        · subst hv
          have hw4 : weightFin5 top4V = 4 := by decide
          simp [hw4]
        · rw [update_of_ne hv]
          simp only [extTop4, dite_eq_right hv, wLowNonTop, wLowCollapse]
          have hw : ∀ u : NonTop4, (weightFin5 u.1).val = Cube.weight u.1 := by decide
          have hwu := hw ⟨v, hv⟩
          have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
          generalize hwf : weightFin5 v = k at hwu ⊢
          fin_cases k
          · have h0' : Cube.weight v = 0 := hwu.symm; simp [h0']
          · have h1' : Cube.weight v = 1 := hwu.symm; simp [h1']
          · have h2' : Cube.weight v = 2 := hwu.symm; simp [h2']
          · have h3' : Cube.weight v = 3 := hwu.symm; simp [h3']
          · have h4' : Cube.weight v = 4 := hwu.symm; omega
      rw [hl 1, hl 0]
      linear_combination h1 - h0'
    have hv1 := congrArg (MvPolynomial.eval ![1, m 0, m 1, m 2]) h0
    have hv0 := congrArg (MvPolynomial.eval ![0, m 0, m 1, m 2]) h0
    rw [eval_rename_wLowCollapse, map_zero] at hv1 hv0
    linear_combination hdiff 1 - hdiff 0 + hv1 - hv0
  wLowB_pderiv := fun v hv ↦ by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Fin 4) K)) one_ne_zero fun x _ ↦ ?_
    have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    rw [hx, eval_rename_wLowCollapse]
    let base : Vertex 4 → K := topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0
    have hev0 : eval base (pderiv v.1 (killVarBT top4V Q)) = 0 :=
      hN.B_vanish_Wlow23.2 (x 0) (x 1) (x 2) (x 3) v.1 (Or.inl hv)
    have hlinB := eval_update_linear (degreeOf_topBSub_le_one hN.cand.multiAffine v)
      (wLowNonTop (x 0) (x 1) (x 2) (x 3))
    have hlinK := eval_update_linear
      ((degreeOf_killVarBT_le top4V v.1 Q).trans (hN.cand.multiAffine v.1)) base
    have heq (t : K) : eval (update (wLowNonTop (x 0) (x 1) (x 2) (x 3)) v t) (topBSub Q) =
        eval (update base v.1 t) (killVarBT top4V Q) := by
      rw [eval_topBSub_eq_eval_killVarBT]; refine congrArg (fun f ↦ eval f (killVarBT top4V Q)) (funext fun u ↦ ?_)
      by_cases huv : u = v.1
      · subst huv; simp [extTop4, v.2]
      · by_cases hut : u = top4V
        · subst hut; simp [extTop4, base, topProfile, huv, show Cube.weight top4V = 4 by decide]
        · have hne : (⟨u, hut⟩ : NonTop4) ≠ v := fun h ↦ huv (congrArg Subtype.val h)
          simp only [extTop4, dite_eq_right hut, update_of_ne hne, update_of_ne huv]
          change wLowNonTop (x 0) (x 1) (x 2) (x 3) ⟨u, hut⟩ = base u
          have hlt : Cube.weight u < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) ⟨u, hut⟩
          rcases (by omega : Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨ Cube.weight u = 3) with
            hw | hw | hw | hw <;> simp [wLowNonTop, wLowCollapse, base, topProfile, hw]
    linear_combination hev0 + (hlinK 1 - hlinK 0) - (hlinB 1 - hlinB 0) + (heq 1 - heq 0)
  topB_zero := htopB0

/-- Reversal symmetry preserves `TopB0WLowHyp Q`. -/
theorem topB0WLowHyp_revDirPoly [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : TopB0WLowHyp Q) :
    TopB0WLowHyp (revDirPoly Q) where
  cand := allDegCandidate_revDirPoly h.cand
  wLowA_ne := by
    rw [topASub_revDirPoly' h.cand.multiAffine, rename_rename]
    have hc : wLowCollapse ∘ revNonTop = wLowCollapse := funext wLowCollapse_revNonTop
    rw [hc]; exact h.wLowA_ne
  wLowB_pderiv := fun v hv ↦ by
    rw [topBSub_revDirPoly' Q, pderiv_rename_involution revNonTop_involutive, rename_rename]
    have hc : wLowCollapse ∘ revNonTop = wLowCollapse := funext wLowCollapse_revNonTop
    rw [hc]
    exact h.wLowB_pderiv (revNonTop v)
      (by rw [(show ∀ u : NonTop4, Cube.weight (revNonTop u).1 = Cube.weight u.1
        by decide) v]; exact hv)
  topB_zero := fun x₀ x₁ x₂ y ↦ by
    have hprof : topProfile x₀ x₁ x₂ y 0 =
        extTop4 (fun v : NonTop4 ↦ topProfile x₀ x₁ x₂ y 0 v.1) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [extTop4, topProfile, show Cube.weight top4V = 4 by decide]
      · simp [extTop4, hv]
    rw [hprof, ← eval_topBSub_eq_eval_killVarBT, topBSub_revDirPoly' Q, eval_rename,
      eval_topBSub_eq_eval_killVarBT]
    have harg : extTop4 ((fun v : NonTop4 ↦ topProfile x₀ x₁ x₂ y 0 v.1) ∘ revNonTop) 0 =
        topProfile x₀ x₁ x₂ ![y 3, y 2, y 1, y 0] 0 := by
      funext v; unfold extTop4 revNonTop topProfile
      fin_cases v <;> rfl
    rw [harg]; exact h.topB_zero x₀ x₁ x₂ ![y 3, y 2, y 1, y 0]

/-- Reversal symmetry preserves `TopB0Hyp Q`. -/
theorem topB0Hyp_revDirPoly [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : TopB0Hyp Q) :
    TopB0Hyp (revDirPoly Q) where
  cand := allDegCandidate_revDirPoly h.cand
  wLowA_ne := by
    rw [topASub_revDirPoly' h.cand.multiAffine, rename_rename]
    have hc : wLowCollapse ∘ revNonTop = wLowCollapse := funext wLowCollapse_revNonTop
    rw [hc]; exact h.wLowA_ne
  s1_wy0_zero := h.s1_wy3_zero
  s1_wy3_zero := by rw [revDirPoly_involutive]; exact h.s1_wy0_zero
  topB_zero := fun x₀ x₁ x₂ y ↦ by
    have hprof : topProfile x₀ x₁ x₂ y 0 =
        extTop4 (fun v : NonTop4 ↦ topProfile x₀ x₁ x₂ y 0 v.1) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [extTop4, topProfile, show Cube.weight top4V = 4 by decide]
      · simp [extTop4, hv]
    rw [hprof, ← eval_topBSub_eq_eval_killVarBT, topBSub_revDirPoly' Q, eval_rename,
      eval_topBSub_eq_eval_killVarBT]
    have harg : extTop4 ((fun v : NonTop4 ↦ topProfile x₀ x₁ x₂ y 0 v.1) ∘ revNonTop) 0 =
        topProfile x₀ x₁ x₂ ![y 3, y 2, y 1, y 0] 0 := by
      funext v; unfold extTop4 revNonTop topProfile
      fin_cases v <;> rfl
    rw [harg]; exact h.topB_zero x₀ x₁ x₂ ![y 3, y 2, y 1, y 0]

/-! ### Lemma 0 (Coprimality & No Dead Variable) -/

theorem coprime_topABSub_of_topB0 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : TopB0Hyp Q) :
    topASub Q ≠ 0 ∧ topBSub Q ≠ 0 ∧
      ∀ q : MvPolynomial NonTop4 K, q ∣ topASub Q → q ∣ topBSub Q → IsUnit q :=
  coprime_topABSub h.cand.irreducible h.cand.fullSupport h.cand.multiAffine

theorem wronskianSub_ne_zero_of_topB0 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : TopB0Hyp Q)
    (v : NonTop4) : wronskianSub Q v ≠ 0 :=
  wronskianSub_ne_zero h.cand.irreducible h.cand.fullSupport h.cand.multiAffine v

/-! ## Section 1. Theorem 1 (`W_{y₀}|_{S₁^{(0)}} = 0`) -/

/-- The 18-parameter `bL0` collapse on `InitialVertex 4`: collapses weight-1 and weight-2
vertices on `L₀` (`w 0 = false`) while keeping all 11 vertices of `U₀` (`w 0 = true`) and
all four weight-3 vertices `a₀₁, a₀₂, a₀₃, a₀₄` free. -/
def bL0Collapse (w : InitialVertex 4) : InitialVertex 4 :=
  if w.1 0 = false ∧ Cube.weight w.1 = 1 then w1Init 1
  else if w.1 0 = false ∧ Cube.weight w.1 = 2 then w2Init 1 2 (by decide)
  else w

private theorem bL0_lower0_eq : ∀ u : NonTop4,
    bL0Collapse (lowerInitSub 0 u) = lowerInitSub 0 (topProfCollapse u) := by decide

private theorem bL0_lower_succ_fac : ∀ k : Fin 5, k ≠ 0 → ∀ u : NonTop4,
    bL0Collapse (lowerInitSub k u) =
      collEmb bL0Collapse s1Collapse4 k (s1Collapse4 u) := by decide

private theorem collEmb_bL0_injective : ∀ k : Fin 5, k ≠ 0 →
    Injective (collEmb bL0Collapse s1Collapse4 k) := by decide

private theorem bL0_upper0_fixed : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth 0 true u.1) < 4) →
    bL0Collapse ⟨Fin.insertNth 0 true u.1, hw⟩ = ⟨Fin.insertNth 0 true u.1, hw⟩ := by decide

private theorem bL0_edgeY5_0_fixed : ∀ k : Fin 5, (hk : k ≠ 0) →
    bL0Collapse (edgeY5 0 k hk.symm) = edgeY5 0 k hk.symm := by decide

private theorem bL0_edgeY5_0_not_in_other : ∀ k m : Fin 5, (hk : k ≠ 0) →
    m ≠ 0 → m ≠ k → ∀ u : NonTop4, bL0Collapse (lowerInitSub m u) ≠ edgeY5 0 k hk.symm := by decide

private theorem bL0_edgeY5_0_not_in_up : ∀ k r : Fin 5, (hk : k ≠ 0) →
    (r = 0 ∨ r = k) → ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) →
    bL0Collapse ⟨Fin.insertNth r true u.1, hw⟩ ≠ edgeY5 0 k hk.symm := by decide

private theorem bL0_lower0_A_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : TopB0WLowHyp Q) :
    rename bL0Collapse (lowerA4 (polyFn Q) 0) ≠ 0 := by
  rw [rename_lowerA4_eq h.cand.multiAffine]
  refine lower_rename_ne_zero_of_fac bL0_lower0_eq (lowerInitSub_injective 0) ?_
  intro h0; apply h.wLowA_ne
  have hc : wLowCollapse = wLowCollapse ∘ topProfCollapse :=
    funext fun u ↦ (wLowCollapse_topProfCollapse u).symm
  rw [hc, ← rename_rename, h0, map_zero]

private theorem bL0_lower0_B_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : TopB0WLowHyp Q) :
    rename bL0Collapse (lowerB4 (polyFn Q) 0) = 0 := by
  rw [lowerB4_eq_rename_topBSub h.cand.multiAffine, rename_rename]
  exact eval_rename_eq_zero_of_fac bL0_lower0_eq h.topProfB_zero

/-- Updating a coordinate `e` that is fixed by `φ` and lies in `φ ∘ lowerInitSub k` ONLY at `s`
(with `s` uncollapsed under `c` and `φ ∘ lowerInitSub k = ι ∘ c` injective on `c`'s image)
changes `lowerZ Q id (a ∘ φ) k` by a Möbius transformation with determinant `W_s(L_k')`. -/
theorem lowerZ_update_mobius [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {φ : InitialVertex 4 → InitialVertex 4} {k : Fin 5}
    {e : InitialVertex 4} {s : NonTop4}
    (huniq : ∀ u : NonTop4, φ (lowerInitSub k u) = e ↔ u = s)
    (a : InitialData 4 K) (t : K) :
    let g : NonTop4 → K := a ∘ φ ∘ lowerInitSub k
    eval (update a e t ∘ φ ∘ lowerInitSub k) (topASub Q) =
      eval g (evalZeroVar s (topASub Q)) + t * eval g (pderiv s (topASub Q)) ∧
    eval (update a e t ∘ φ ∘ lowerInitSub k) (topBSub Q) =
      eval g (evalZeroVar s (topBSub Q)) + t * eval g (pderiv s (topBSub Q)) := by
  have hcomp : update a e t ∘ φ ∘ lowerInitSub k = update (a ∘ φ ∘ lowerInitSub k) s t := by
    funext u; dsimp only [Function.comp_apply]
    by_cases hus : u = s
    · subst hus; rw [(huniq u).mpr rfl, update_self, update_self]
    · have hne : φ (lowerInitSub k u) ≠ e := fun he ↦ hus ((huniq u).mp he)
      rw [update_of_ne hne, update_of_ne hus]; rfl
  rw [hcomp]
  exact ⟨eval_update_linear (degreeOf_topASub_le_one hMA s) _ t,
    eval_update_linear (degreeOf_topBSub_le_one hMA s) _ t⟩

/-- Determinant of the Möbius map from `lowerZ_update_mobius` equals `eval g (wronskianSub Q s)`. -/
theorem mobius_det_eq_wronskianSub [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (s : NonTop4) (g : NonTop4 → K) :
    (-eval g (pderiv s (topBSub Q))) * eval g (evalZeroVar s (topASub Q)) -
      (-eval g (evalZeroVar s (topBSub Q))) * eval g (pderiv s (topASub Q)) =
      eval g (wronskianSub Q s) := by
  have hA := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA s)
  have hB := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA s)
  have hW : wronskianSub Q s =
      pderiv s (topASub Q) * evalZeroVar s (topBSub Q) -
        evalZeroVar s (topASub Q) * pderiv s (topBSub Q) := by
    rw [wronskianSub]
    have h1 : pderiv s (topASub Q) * topBSub Q - topASub Q * pderiv s (topBSub Q) =
        pderiv s (topASub Q) * (X s * pderiv s (topBSub Q) + evalZeroVar s (topBSub Q)) -
          (X s * pderiv s (topASub Q) + evalZeroVar s (topASub Q)) * pderiv s (topBSub Q) := by
      rw [← hA, ← hB]
    rw [h1]; ring
  rw [hW, map_sub, map_mul, map_mul]; ring

/-- **General 1-slot Möbius Peeling Lemma:**
If `eval (Phi p a) Target = 0` whenever `eval a G ≠ 0` (`G ≠ 0`), and varying `a e` leaves
`Phi p a` unchanged except in slot `u_slot` where it puts `lowerZ Q id (update a e t ∘ φ) k`,
with `e` appearing uniquely at slot `s` of `φ ∘ lowerInitSub k` where `W_s(L_k') ≠ 0`, then
there is a nonzero guard `G'` such that `eval a G' ≠ 0 → ∀ p z, eval (update (Phi p a) u_slot z) Target = 0`. -/
theorem peel_mobius_slot [Infinite K] {α : Type*} {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {φ : InitialVertex 4 → InitialVertex 4} {k : Fin 5}
    {e : InitialVertex 4} {s u_slot : NonTop4}
    (huniq : ∀ u : NonTop4, φ (lowerInitSub k u) = e ↔ u = s)
    (hWk : rename (φ ∘ lowerInitSub k) (wronskianSub Q s) ≠ 0)
    {G : MvPolynomial (InitialVertex 4) K} (hG : G ≠ 0)
    {Target : MvPolynomial NonTop4 K}
    (Phi : α → InitialData 4 K → NonTop4 → K)
    (hPhi : ∀ (p : α) (a : InitialData 4 K) (t : K),
      eval (update a e t ∘ φ ∘ lowerInitSub k) (topASub Q) ≠ 0 →
      Phi p (update a e t) = update (Phi p a) u_slot (lowerZ Q id (update a e t ∘ φ) k))
    (hvan : ∀ a : InitialData 4 K, eval a G ≠ 0 → ∀ p : α, eval (Phi p a) Target = 0) :
    ∃ G' : MvPolynomial (InitialVertex 4) K, G' ≠ 0 ∧
      ∀ a : InitialData 4 K, eval a G' ≠ 0 → ∀ (p : α) (z : K),
        eval (update (Phi p a) u_slot z) Target = 0 := by
  obtain ⟨G₁, hG₁_ne, _, _, hG₁_slice⟩ := exists_slice_guard_ne_zero e hG
  let Wk := rename (φ ∘ lowerInitSub k) (wronskianSub Q s)
  refine ⟨G₁ * Wk, mul_ne_zero hG₁_ne hWk, fun a ha p ↦ ?_⟩
  rw [map_mul] at ha
  have hq_ne : polyInVar e a G ≠ 0 := hG₁_slice a (left_ne_zero_of_mul ha)
  have hWa : eval (a ∘ φ ∘ lowerInitSub k) (wronskianSub Q s) ≠ 0 := by
    have := right_ne_zero_of_mul ha; rwa [eval_rename] at this
  let g := a ∘ φ ∘ lowerInitSub k
  have hdet : (-eval g (pderiv s (topBSub Q))) * eval g (evalZeroVar s (topASub Q)) -
      (-eval g (evalZeroVar s (topBSub Q))) * eval g (pderiv s (topASub Q)) ≠ 0 := by
    rw [mobius_det_eq_wronskianSub hMA]; exact hWa
  refine mobius_sweep_one_var (Phi p a) u_slot Target
    (-eval g (evalZeroVar s (topBSub Q))) (-eval g (pderiv s (topBSub Q)))
    (eval g (evalZeroVar s (topASub Q))) (eval g (pderiv s (topASub Q)))
    hdet (polyInVar e a G) hq_ne fun t hdt hqt ↦ ?_
  have hGt : eval (update a e t) G ≠ 0 := by rwa [eval_polyInVar] at hqt
  obtain ⟨hmA, hmB⟩ := lowerZ_update_mobius hMA huniq a t
  have hAt : eval (update a e t ∘ φ ∘ lowerInitSub k) (topASub Q) ≠ 0 := by
    rw [hmA]; simpa [g, mul_comm] using hdt
  have hz : lowerZ Q id (update a e t ∘ φ) k =
      (-eval g (evalZeroVar s (topBSub Q)) + (-eval g (pderiv s (topBSub Q))) * t) /
        (eval g (evalZeroVar s (topASub Q)) + eval g (pderiv s (topASub Q)) * t) := by
    rw [lowerZ_id_eq hMA]
    change -eval (update a e t ∘ φ ∘ lowerInitSub k) (topBSub Q) /
      eval (update a e t ∘ φ ∘ lowerInitSub k) (topASub Q) = _
    dsimp only [g]; rw [hmA, hmB]; ring_nf
  rw [← hz, ← hPhi p a t hAt]
  exact hvan (update a e t) hGt p

/-- Helper: updating all 4 weight-3 slots of `g : NonTop4 → K` to `z 0, z 1, z 2, z 3`. -/
def updW3 (g : NonTop4 → K) (z : Fin 4 → K) (u : NonTop4) : K :=
  if u = w3Sub 0 then z 0
  else if u = w3Sub 1 then z 1
  else if u = w3Sub 2 then z 2
  else if u = w3Sub 3 then z 3
  else g u

theorem updW3_eq_updates (g : NonTop4 → K) (z : Fin 4 → K) :
    updW3 g z =
      update (update (update (update g (w3Sub 3) (z 3)) (w3Sub 2) (z 2)) (w3Sub 1) (z 1)) (w3Sub 0) (z 0) := by
  funext u
  have hne : ∀ i j : Fin 4, i ≠ j → w3Sub i ≠ w3Sub j := by decide
  by_cases h0 : u = w3Sub 0
  · subst h0; simp [updW3]
  · by_cases h1 : u = w3Sub 1
    · subst h1; simp [updW3, hne 1 0 (by decide)]
    · by_cases h2 : u = w3Sub 2
      · subst h2; simp [updW3, hne 2 0 (by decide), hne 2 1 (by decide)]
      · by_cases h3 : u = w3Sub 3
        · subst h3; simp [updW3, hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)]
        · simp [updW3, h0, h1, h2, h3]

theorem updW3_of_le2 (g : NonTop4 → K) (z : Fin 4 → K) (u : NonTop4)
    (hw : Cube.weight u.1 ≤ 2) : updW3 g z u = g u := by
  have hne : ∀ q : Fin 4, u ≠ w3Sub q := fun q hu ↦ by
    subst hu
    have h3 : ∀ q' : Fin 4, Cube.weight (w3Sub q').1 = 3 := by decide
    have := h3 q; omega
  simp [updW3, hne 0, hne 1, hne 2, hne 3]

set_option maxHeartbeats 800000 in
/-- Step 1.1: If `W_{y₀}|_{S₁^{(0)}} ≠ 0`, then on `bL0Collapse` both `A(U_k')` and `B(U_k')`
vanish identically for every `k ∈ {1, 2, 3, 4}`. -/
private theorem step11_bL0_clearedUpper_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0WLowHyp Q) (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    (k : Fin 5) (hk : k ≠ 0) :
    rename bL0Collapse (clearedUpperEval Q k (topASub Q)) = 0 ∧
      rename bL0Collapse (clearedUpperEval Q k (topBSub Q)) = 0 := by
  have hMA := h.cand.multiAffine
  have hA_ne (m : Fin 5) : rename bL0Collapse (lowerA4 (polyFn Q) m) ≠ 0 := by
    by_cases hm : m = 0
    · subst hm; exact bL0_lower0_A_ne_zero h
    · rw [rename_lowerA4_eq hMA]
      exact lower_rename_ne_zero_of_fac (bL0_lower_succ_fac m hm) (collEmb_bL0_injective m hm) h.s1A_ne
  have hW_ne (m : Fin 5) (hm : m ≠ 0) :
      rename (bL0Collapse ∘ lowerInitSub m) (wronskianSub Q (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac (bL0_lower_succ_fac m hm) (collEmb_bL0_injective m hm) hWy0
  have hB0 : rename bL0Collapse (lowerB4 (polyFn Q) 0) = 0 := bL0_lower0_B_eq_zero h
  have huniq_bL0 : ∀ (m : Fin 5) (hm : m ≠ 0) (u : NonTop4),
      bL0Collapse (lowerInitSub m u) = edgeY5 0 m hm.symm ↔ u = w3Sub 0 := by decide
  have hkill (R : MvPolynomial NonTop4 K) (hR_deg : ∀ u, R.degreeOf u ≤ 1)
      (hR_eq : R = topASub Q ∨ R = topBSub Q) :
      rename bL0Collapse (clearedUpperEval Q k R) = 0 := by
    by_contra hR_ne
    let H : MvPolynomial (InitialVertex 4) K :=
      rename bL0Collapse (clearedUpperEval Q k R) *
        (∏ m : Fin 5, rename bL0Collapse (lowerA4 (polyFn Q) m)) *
        (∏ m ∈ Finset.univ.erase 0, rename (bL0Collapse ∘ lowerInitSub m) (wronskianSub Q (w3Sub 0)))
    have hH_ne : H ≠ 0 :=
      mul_ne_zero (mul_ne_zero hR_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m))
        (Finset.prod_ne_zero_iff.mpr fun m hm ↦ hW_ne m (Finset.mem_erase.mp hm).1)
    have hWup0 : ∀ a : InitialData 4 K, eval a H ≠ 0 →
        eval (upperProf Q (a ∘ bL0Collapse) 0) (wronskianSub Q (upSlot 0 k)) = 0 := by
      intro a ha
      dsimp only [H] at ha
      rw [map_mul, map_mul, map_prod, map_prod] at ha
      have haR : eval a (rename bL0Collapse (clearedUpperEval Q k R)) ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul ha)
      have haA : ∀ m : Fin 5, eval (a ∘ bL0Collapse) (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦ by
        have h1 := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul ha))) m
          (Finset.mem_univ m)
        rwa [eval_rename] at h1
      have haW : ∀ m : Fin 5, m ≠ 0 →
          eval (a ∘ bL0Collapse ∘ lowerInitSub m) (wronskianSub Q (w3Sub 0)) ≠ 0 := fun m hm ↦ by
        have h1 := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m
          (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
        rwa [eval_rename] at h1
      have hRUk_ne : eval (upperProf Q (a ∘ bL0Collapse) k) R ≠ 0 := by
        rw [eval_rename, eval_clearedUpperEval k hR_deg (a ∘ bL0Collapse) (fun m _ ↦ haA m)] at haR
        exact right_ne_zero_of_mul haR
      let e := edgeY5 0 k hk.symm
      let g := a ∘ bL0Collapse ∘ lowerInitSub k
      have hdet : (-eval g (pderiv (w3Sub 0) (topBSub Q))) * eval g (evalZeroVar (w3Sub 0) (topASub Q)) -
          (-eval g (evalZeroVar (w3Sub 0) (topBSub Q))) * eval g (pderiv (w3Sub 0) (topASub Q)) ≠ 0 := by
        rw [mobius_det_eq_wronskianSub hMA]; exact haW k hk
      let q0 : Polynomial K := polyInVar e a (rename bL0Collapse (lowerA4 (polyFn Q) 0))
      have hq0_ne : q0 ≠ 0 := fun h0 ↦ haA 0 (by
        have he := congrArg (fun p : Polynomial K ↦ p.eval (a e)) h0
        rw [Polynomial.eval_zero, eval_polyInVar, update_eq_self, eval_rename] at he
        exact he)
      obtain ⟨t₁, t₂, hd1, hq1, hd2, hq2, hzne⟩ := mobius_two_points
        (-eval g (evalZeroVar (w3Sub 0) (topBSub Q))) (-eval g (pderiv (w3Sub 0) (topBSub Q)))
        (eval g (evalZeroVar (w3Sub 0) (topASub Q))) (eval g (pderiv (w3Sub 0) (topASub Q)))
        hdet q0 hq0_ne
      have hprof_t (t : K) (hdt : eval g (evalZeroVar (w3Sub 0) (topASub Q)) +
            t * eval g (pderiv (w3Sub 0) (topASub Q)) ≠ 0)
          (hqt : q0.eval t ≠ 0) :
          (∀ m : Fin 5, eval (update a e t ∘ bL0Collapse) (lowerA4 (polyFn Q) m) ≠ 0) ∧
          upperProf Q (update a e t ∘ bL0Collapse) k = upperProf Q (a ∘ bL0Collapse) k ∧
          upperProf Q (update a e t ∘ bL0Collapse) 0 =
            update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k)
              ((-eval g (evalZeroVar (w3Sub 0) (topBSub Q)) +
                (-eval g (pderiv (w3Sub 0) (topBSub Q))) * t) /
                (eval g (evalZeroVar (w3Sub 0) (topASub Q)) +
                  eval g (pderiv (w3Sub 0) (topASub Q)) * t)) := by
        have hLm_eq (m : Fin 5) (hm0 : m ≠ 0) (hmk : m ≠ k) :
            update a e t ∘ bL0Collapse ∘ lowerInitSub m = a ∘ bL0Collapse ∘ lowerInitSub m := by
          funext u; dsimp only [Function.comp_apply]
          exact update_of_ne (bL0_edgeY5_0_not_in_other k m hk hm0 hmk u) t a
        have hA_t : ∀ m : Fin 5, eval (update a e t ∘ bL0Collapse) (lowerA4 (polyFn Q) m) ≠ 0 := by
          intro m
          by_cases hm0 : m = 0
          · subst hm0; rw [← eval_rename]; simpa [q0, eval_polyInVar] using hqt
          · by_cases hmk : m = k
            · rw [hmk, lowerA4_eq_rename_topASub hMA, eval_rename]
              have hmob := (lowerZ_update_mobius hMA (huniq_bL0 k hk) a t).1
              change eval (update a e t ∘ bL0Collapse ∘ lowerInitSub k) (topASub Q) ≠ 0
              rw [hmob]; exact hdt
            · rw [lowerA4_eq_rename_topASub hMA, eval_rename]
              change eval (update a e t ∘ bL0Collapse ∘ lowerInitSub m) (topASub Q) ≠ 0
              rw [hLm_eq m hm0 hmk]
              have := haA m; rwa [lowerA4_eq_rename_topASub hMA, eval_rename] at this
        have hz0_t : lowerZ Q id (update a e t ∘ bL0Collapse) 0 = 0 := by
          unfold lowerZ; simp only [Function.comp_id]
          have h0 := congrArg (MvPolynomial.eval (update a e t)) hB0
          rw [map_zero, eval_rename] at h0; rw [h0, neg_zero, zero_div]
        have hz0_a : lowerZ Q id (a ∘ bL0Collapse) 0 = 0 := by
          unfold lowerZ; simp only [Function.comp_id]
          have h0 := congrArg (MvPolynomial.eval a) hB0
          rw [map_zero, eval_rename] at h0; rw [h0, neg_zero, zero_div]
        have hzm_t (m : Fin 5) (hm0 : m ≠ 0) (hmk : m ≠ k) :
            lowerZ Q id (update a e t ∘ bL0Collapse) m = lowerZ Q id (a ∘ bL0Collapse) m := by
          rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA]
          change -eval (update a e t ∘ bL0Collapse ∘ lowerInitSub m) (topBSub Q) /
            eval (update a e t ∘ bL0Collapse ∘ lowerInitSub m) (topASub Q) = _
          rw [hLm_eq m hm0 hmk]; rfl
        have hzk_t : lowerZ Q id (update a e t ∘ bL0Collapse) k =
            (-eval g (evalZeroVar (w3Sub 0) (topBSub Q)) +
              (-eval g (pderiv (w3Sub 0) (topBSub Q))) * t) /
              (eval g (evalZeroVar (w3Sub 0) (topASub Q)) +
                eval g (pderiv (w3Sub 0) (topASub Q)) * t) := by
          rw [lowerZ_id_eq hMA]
          obtain ⟨hmA, hmB⟩ := lowerZ_update_mobius hMA (huniq_bL0 k hk) a t
          change -eval (update a e t ∘ bL0Collapse ∘ lowerInitSub k) (topBSub Q) /
            eval (update a e t ∘ bL0Collapse ∘ lowerInitSub k) (topASub Q) = _
          dsimp only [g]; rw [hmA, hmB]; ring_nf
        refine ⟨hA_t, ?_, ?_⟩
        · funext u
          by_cases hw : Cube.weight (Fin.insertNth k true u.1) < 4
          · rw [upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
            exact update_of_ne (bL0_edgeY5_0_not_in_up k k hk (Or.inr rfl) u hw) t a
          · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt k u hw
            rw [heq, upperProf_upSlot _ _ hne, upperProf_upSlot _ _ hne]
            by_cases hm0 : missCoord (Fin.insertNth k true u.1) = 0
            · rw [hm0, hz0_t, hz0_a]
            · exact hzm_t _ hm0 hne
        · funext u
          by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
          · have hne : u ≠ upSlot 0 k := fun hu ↦ not_lt_upSlot hk (hu ▸ hw)
            rw [upperProf_of_lt _ _ _ _ hw, update_of_ne hne, upperProf_of_lt _ _ _ _ hw]
            exact update_of_ne (bL0_edgeY5_0_not_in_up k 0 hk (Or.inl rfl) u hw) t a
          · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt 0 u hw
            rw [heq, upperProf_upSlot _ _ hne]
            by_cases hmk : missCoord (Fin.insertNth 0 true u.1) = k
            · rw [hmk, update_self, hzk_t]
            · have hune : upSlot 0 (missCoord (Fin.insertNth 0 true u.1)) ≠ upSlot 0 k :=
                fun hu ↦ hmk (upSlot_injective 0 hne hk hu)
              rw [update_of_ne hune, upperProf_upSlot _ _ hne, hzm_t _ hne hmk]
      obtain ⟨hA1, hUk1, hU01⟩ := hprof_t t₁ (by simpa [mul_comm] using hd1) hq1
      obtain ⟨hA2, hUk2, hU02⟩ := hprof_t t₂ (by simpa [mul_comm] using hd2) hq2
      have hc1 := cross_upperProf h.cand (update a e t₁ ∘ bL0Collapse) 0 k hA1
      have hc2 := cross_upperProf h.cand (update a e t₂ ∘ bL0Collapse) 0 k hA2
      rw [hUk1, hU01] at hc1; rw [hUk2, hU02] at hc2
      let z₁ : K := (-eval g (evalZeroVar (w3Sub 0) (topBSub Q)) + -eval g (pderiv (w3Sub 0) (topBSub Q)) * t₁) /
          (eval g (evalZeroVar (w3Sub 0) (topASub Q)) + eval g (pderiv (w3Sub 0) (topASub Q)) * t₁)
      let z₂ : K := (-eval g (evalZeroVar (w3Sub 0) (topBSub Q)) + -eval g (pderiv (w3Sub 0) (topBSub Q)) * t₂) /
          (eval g (evalZeroVar (w3Sub 0) (topASub Q)) + eval g (pderiv (w3Sub 0) (topASub Q)) * t₂)
      have hcross_AB :
          eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topASub Q) *
          eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topBSub Q) =
          eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topASub Q) *
          eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topBSub Q) := by
        rcases hR_eq with rfl | rfl
        · have hfac : eval (upperProf Q (a ∘ bL0Collapse) k) (topASub Q) *
              (eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topASub Q) *
                eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topBSub Q) -
              eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topASub Q) *
                eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topBSub Q)) = 0 := by
            linear_combination
              eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topASub Q) * hc2 -
              eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topASub Q) * hc1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hRUk_ne)
        · have hfac : eval (upperProf Q (a ∘ bL0Collapse) k) (topBSub Q) *
              (eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topASub Q) *
                eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topBSub Q) -
              eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topASub Q) *
                eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topBSub Q)) = 0 := by
            linear_combination
              eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₁) (topBSub Q) * hc2 -
              eval (update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 k) z₂) (topBSub Q) * hc1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hRUk_ne)
      exact eval_pairWronskian_eq_zero_of_two_points
        (degreeOf_topASub_le_one hMA (upSlot 0 k)) (degreeOf_topBSub_le_one hMA (upSlot 0 k))
        (upperProf Q (a ∘ bL0Collapse) 0) hzne hcross_AB
    -- Helper: updating `a` at `edgeY5 0 m` updates `upperProf Q (a ∘ bL0Collapse) 0` ONLY at `upSlot 0 m`.
    have hU0_upd (m : Fin 5) (hm : m ≠ 0) (a : InitialData 4 K) (t : K) :
        upperProf Q (update a (edgeY5 0 m hm.symm) t ∘ bL0Collapse) 0 =
          update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 m)
            (lowerZ Q id (update a (edgeY5 0 m hm.symm) t ∘ bL0Collapse) m) := by
      funext u
      by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
      · have hne : u ≠ upSlot 0 m := fun hu ↦ not_lt_upSlot hm (hu ▸ hw)
        rw [upperProf_of_lt _ _ _ _ hw, update_of_ne hne, upperProf_of_lt _ _ _ _ hw]
        exact update_of_ne (bL0_edgeY5_0_not_in_up m 0 hm (Or.inl rfl) u hw) t a
      · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt 0 u hw
        rw [heq, upperProf_upSlot _ _ hne]
        by_cases hjm : missCoord (Fin.insertNth 0 true u.1) = m
        · rw [hjm, update_self]
        · have hune : upSlot 0 (missCoord (Fin.insertNth 0 true u.1)) ≠ upSlot 0 m :=
            fun hu ↦ hjm (upSlot_injective 0 hne hm hu)
          rw [update_of_ne hune, upperProf_upSlot _ _ hne, lowerZ_id_eq hMA, lowerZ_id_eq hMA]
          have hL : update a (edgeY5 0 m hm.symm) t ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1)) =
              a ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1)) := by
            funext v; dsimp only [Function.comp_apply]
            exact update_of_ne (bL0_edgeY5_0_not_in_other m _ hm hne hjm v) t a
          change -eval (update a (edgeY5 0 m hm.symm) t ∘ bL0Collapse ∘ lowerInitSub _) (topBSub Q) /
            eval (update a (edgeY5 0 m hm.symm) t ∘ bL0Collapse ∘ lowerInitSub _) (topASub Q) = _
          rw [hL]; rfl
    -- Peel `m = 4, 3, 2, 1` in order!
    have h4 : ∃ G₁ : MvPolynomial (InitialVertex 4) K, G₁ ≠ 0 ∧
        ∀ a : InitialData 4 K, eval a G₁ ≠ 0 → ∀ z₃ : K,
          eval (update (upperProf Q (a ∘ bL0Collapse) 0) (w3Sub 3) z₃) (wronskianSub Q (upSlot 0 k)) = 0 := by
      have hslot : upSlot 0 4 = w3Sub 3 := by decide
      obtain ⟨G₁, hG₁, hv1⟩ := peel_mobius_slot (α := Unit) (u_slot := w3Sub 3) hMA (huniq_bL0 4 (by decide))
        (hW_ne 4 (by decide)) hH_ne (fun _ a ↦ upperProf Q (a ∘ bL0Collapse) 0)
        (fun _ a t _ ↦ by rw [← hslot]; exact hU0_upd 4 (by decide) a t)
        (fun a ha _ ↦ hWup0 a ha)
      exact ⟨G₁, hG₁, fun a ha z₃ ↦ by simpa [hslot] using hv1 a ha () z₃⟩
    obtain ⟨G₁, hG₁, hv1⟩ := h4
    have h3 : ∃ G₂ : MvPolynomial (InitialVertex 4) K, G₂ ≠ 0 ∧
        ∀ a : InitialData 4 K, eval a G₂ ≠ 0 → ∀ z₃ z₂ : K,
          eval (update (update (upperProf Q (a ∘ bL0Collapse) 0) (w3Sub 3) z₃) (w3Sub 2) z₂)
            (wronskianSub Q (upSlot 0 k)) = 0 := by
      have hslot : upSlot 0 3 = w3Sub 2 := by decide
      have hne : w3Sub 3 ≠ w3Sub 2 := by decide
      obtain ⟨G₂, hG₂, hv2⟩ := peel_mobius_slot (α := K) (u_slot := w3Sub 2) hMA (huniq_bL0 3 (by decide))
        (hW_ne 3 (by decide)) hG₁ (fun z₃ a ↦ update (upperProf Q (a ∘ bL0Collapse) 0) (w3Sub 3) z₃)
        (fun z₃ a t _ ↦ by
          rw [hU0_upd 3 (by decide) a t, hslot, update_comm hne.symm])
        hv1
      exact ⟨G₂, hG₂, hv2⟩
    obtain ⟨G₂, hG₂, hv2⟩ := h3
    have h2 : ∃ G₃ : MvPolynomial (InitialVertex 4) K, G₃ ≠ 0 ∧
        ∀ a : InitialData 4 K, eval a G₃ ≠ 0 → ∀ (p : K × K) (z₁ : K),
          eval (update (update (update (upperProf Q (a ∘ bL0Collapse) 0) (w3Sub 3) p.1) (w3Sub 2) p.2) (w3Sub 1) z₁)
            (wronskianSub Q (upSlot 0 k)) = 0 := by
      have hslot : upSlot 0 2 = w3Sub 1 := by decide
      have hne31 : w3Sub 3 ≠ w3Sub 1 := by decide
      have hne21 : w3Sub 2 ≠ w3Sub 1 := by decide
      obtain ⟨G₃, hG₃, hv3⟩ := peel_mobius_slot (α := K × K) (u_slot := w3Sub 1) hMA (huniq_bL0 2 (by decide))
        (hW_ne 2 (by decide)) hG₂
        (fun p a ↦ update (update (upperProf Q (a ∘ bL0Collapse) 0) (w3Sub 3) p.1) (w3Sub 2) p.2)
        (fun p a t _ ↦ by
          rw [hU0_upd 2 (by decide) a t, hslot, update_comm hne31.symm, update_comm hne21.symm])
        (fun a ha p ↦ hv2 a ha p.1 p.2)
      exact ⟨G₃, hG₃, hv3⟩
    obtain ⟨G₃, hG₃, hv3⟩ := h2
    have h1 : ∃ G₄ : MvPolynomial (InitialVertex 4) K, G₄ ≠ 0 ∧
        ∀ a : InitialData 4 K, eval a G₄ ≠ 0 → ∀ z : Fin 4 → K,
          eval (updW3 (upperProf Q (a ∘ bL0Collapse) 0) z) (wronskianSub Q (upSlot 0 k)) = 0 := by
      have hslot : upSlot 0 1 = w3Sub 0 := by decide
      have hne30 : w3Sub 3 ≠ w3Sub 0 := by decide
      have hne20 : w3Sub 2 ≠ w3Sub 0 := by decide
      have hne10 : w3Sub 1 ≠ w3Sub 0 := by decide
      obtain ⟨G₄, hG₄, hv4⟩ := peel_mobius_slot (α := K × K × K) (u_slot := w3Sub 0) hMA (huniq_bL0 1 (by decide))
        (hW_ne 1 (by decide)) hG₃
        (fun p a ↦ update (update (update (upperProf Q (a ∘ bL0Collapse) 0) (w3Sub 3) p.1) (w3Sub 2) p.2.1) (w3Sub 1) p.2.2)
        (fun p a t _ ↦ by
          rw [hU0_upd 1 (by decide) a t, hslot, update_comm hne30.symm,
            update_comm hne20.symm, update_comm hne10.symm])
        (fun a ha p ↦ hv3 a ha (p.1, p.2.1) p.2.2)
      exact ⟨G₄, hG₄, fun a ha z ↦ by rw [updW3_eq_updates]; exact hv4 a ha (z 3, z 2, z 1) (z 0)⟩
    obtain ⟨G₄, hG₄, hv4⟩ := h1
    -- Conclude `wronskianSub Q (upSlot 0 k) = 0`, contradicting Lemma 0!
    apply wronskianSub_ne_zero h.cand.irreducible h.cand.fullSupport h.cand.multiAffine (upSlot 0 k)
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : InitialData 4 K, eval a₀ G₄ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hG₄ (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ hall a)
    let toNonTop (w : InitialVertex 4) : MvPolynomial NonTop4 K :=
      if hw : w.1 0 = true then
        X ⟨fun i : Fin 4 ↦ w.1 i.succ, (show ∀ v : InitialVertex 4, v.1 0 = true →
          (fun i : Fin 4 ↦ v.1 i.succ) ≠ top4V by decide) w hw⟩
      else C (a₀ w)
    let G_U0 : MvPolynomial NonTop4 K := aeval toNonTop G₄
    have hGU0_ne : G_U0 ≠ 0 := fun h0 ↦ ha₀ (by
      let g₀ : NonTop4 → K := fun u ↦
        if hw : Cube.weight (Fin.insertNth 0 true u.1) < 4 then a₀ ⟨Fin.insertNth 0 true u.1, hw⟩ else 0
      have hev := congrArg (MvPolynomial.eval g₀) h0
      rw [map_zero] at hev
      have heq : eval g₀ G_U0 = eval a₀ G₄ := by
        unfold G_U0; simp only [aeval_def, eval_eval₂]
        have hid : (MvPolynomial.eval g₀).comp (algebraMap K (MvPolynomial NonTop4 K)) = RingHom.id K := by
          ext c; simp
        change eval₂ ((MvPolynomial.eval g₀).comp (algebraMap K _)) _ G₄ = eval a₀ G₄
        rw [hid]; change eval _ G₄ = eval a₀ G₄
        refine congrArg (fun f ↦ eval f G₄) (funext fun w ↦ ?_)
        dsimp only [toNonTop]
        by_cases hw : w.1 0 = true
        · rw [dite_eq_left hw, eval_X]
          have hins : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true (fun i : Fin 4 ↦ w.1 i.succ) = w.1 := by
            funext j; exact Fin.cases (by simp [hw]) (fun i ↦ by simp) j
          have hwt : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true (fun i : Fin 4 ↦ w.1 i.succ)) < 4 := by
            rw [hins]; exact w.2
          dsimp only [g₀]; rw [dite_eq_left hwt]; congr 1; exact Subtype.ext hins
        · rw [dite_eq_right hw, eval_C]
      rw [heq] at hev; exact hev)
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGU0_ne fun g hg ↦ ?_
    let ag : InitialData 4 K := fun w ↦
      if hw : w.1 0 = true then
        g ⟨fun i : Fin 4 ↦ w.1 i.succ, (show ∀ v : InitialVertex 4, v.1 0 = true →
          (fun i : Fin 4 ↦ v.1 i.succ) ≠ top4V by decide) w hw⟩
      else a₀ w
    have hag_G4 : eval ag G₄ ≠ 0 := by
      have heq : eval g G_U0 = eval ag G₄ := by
        unfold G_U0; simp only [aeval_def, eval_eval₂]
        have hid : (MvPolynomial.eval g).comp (algebraMap K (MvPolynomial NonTop4 K)) = RingHom.id K := by
          ext c; simp
        change eval₂ ((MvPolynomial.eval g).comp (algebraMap K _)) _ G₄ = eval ag G₄
        rw [hid]; change eval _ G₄ = eval ag G₄
        refine congrArg (fun f ↦ eval f G₄) (funext fun w ↦ ?_)
        dsimp only [toNonTop, ag]
        by_cases hw : w.1 0 = true <;> simp [hw]
      rwa [← heq]
    have hprof : updW3 (upperProf Q (ag ∘ bL0Collapse) 0) ![g (w3Sub 0), g (w3Sub 1), g (w3Sub 2), g (w3Sub 3)] = g := by
      funext u
      by_cases hle : Cube.weight u.1 ≤ 2
      · rw [updW3_of_le2 _ _ u hle]
        have hw := upperInitMap_weight_lt4 0 u hle
        rw [upperProf_of_lt Q (ag ∘ bL0Collapse) 0 u hw]
        dsimp only [Function.comp_apply]
        rw [bL0_upper0_fixed u hw]
        dsimp only [ag]
        have h0t : (Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true u.1) 0 = true := by simp
        rw [dite_eq_left h0t]
        congr 1
      · have h3 : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 := by
          revert u hle; decide
        have hne3 : ∀ i j : Fin 4, i ≠ j → w3Sub i ≠ w3Sub j := by decide
        rcases h3 with rfl | rfl | rfl | rfl
        · simp [updW3]
        · simp [updW3, hne3 1 0 (by decide)]
        · simp [updW3, hne3 2 0 (by decide), hne3 2 1 (by decide)]
        · simp [updW3, hne3 3 0 (by decide), hne3 3 1 (by decide), hne3 3 2 (by decide)]
    rw [← hprof]
    exact hv4 ag hag_G4 ![g (w3Sub 0), g (w3Sub 1), g (w3Sub 2), g (w3Sub 3)]
  exact ⟨hkill (topASub Q) (degreeOf_topASub_le_one hMA) (Or.inl rfl),
    hkill (topBSub Q) (degreeOf_topBSub_le_one hMA) (Or.inr rfl)⟩

/-- Helper: if `eval (updW3 (upperProf Q (a ∘ φ) r) ![0, z₁, z₂, z₃]) R = 0` on a nonempty
open set of `InitialData 4 K` where `φ ∘ upperInitMap r` collapses the 11 weight-`≤ 2`
vertices of `U_r'` onto `S₁^{(0)}` via an injection on the 7 `s1Collapse4`-representatives,
then `evalZeroVar (w3Sub 0) (rename s1Collapse4 R) = 0`. -/
private theorem evalZeroVar_y0_s1_eq_zero_of_open_sweep [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {r : Fin 5}
    {φ : InitialVertex 4 → InitialVertex 4}
    (hfac_le2 : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) →
      φ ⟨Fin.insertNth r true u.1, hw⟩ =
        φ (upperInitMap r (s1Collapse4 u)))
    (hinj_s1 : ∀ u v : NonTop4, Cube.weight u.1 ≤ 2 → Cube.weight v.1 ≤ 2 →
      s1Collapse4 u = u → s1Collapse4 v = v →
      φ (upperInitMap r u) = φ (upperInitMap r v) → u = v)
    {G : MvPolynomial (InitialVertex 4) K} (hG : G ≠ 0)
    {R : MvPolynomial NonTop4 K}
    (hvan : ∀ a : InitialData 4 K, eval a G ≠ 0 → ∀ z₁ z₂ z₃ : K,
      eval (updW3 (upperProf Q (a ∘ φ) r) ![0, z₁, z₂, z₃]) R = 0) :
    evalZeroVar (w3Sub 0) (rename s1Collapse4 R) = 0 := by
  classical
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : InitialData 4 K, eval a₀ G ≠ 0 := by
    by_contra hall; push Not at hall
    exact hG (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ hall a)
  let s1Rep (u : NonTop4) : Prop := Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u
  let toNonTop (w : InitialVertex 4) : MvPolynomial NonTop4 K :=
    if h : ∃ u : NonTop4, s1Rep u ∧ φ (upperInitMap r u) = w then X (Classical.choose h)
    else C (a₀ w)
  let G_s1 : MvPolynomial NonTop4 K := aeval toNonTop G
  have hGs1_ne : G_s1 ≠ 0 := fun h0 ↦ ha₀ (by
    let g₀ : NonTop4 → K := fun u ↦ a₀ (φ (upperInitMap r u))
    have hev := congrArg (MvPolynomial.eval g₀) h0
    rw [map_zero] at hev
    have heq : eval g₀ G_s1 = eval a₀ G := by
      unfold G_s1; simp only [aeval_def, eval_eval₂]
      have hid : (MvPolynomial.eval g₀).comp (algebraMap K (MvPolynomial NonTop4 K)) = RingHom.id K := by
        ext c; simp
      change eval₂ ((MvPolynomial.eval g₀).comp (algebraMap K _)) _ G = eval a₀ G
      rw [hid]; change eval _ G = eval a₀ G
      refine congrArg (fun f ↦ eval f G) (funext fun w ↦ ?_)
      dsimp only [toNonTop]
      by_cases hex : ∃ u : NonTop4, s1Rep u ∧ φ (upperInitMap r u) = w
      · rw [dite_eq_left hex, eval_X]; dsimp only [g₀]; exact congrArg a₀ (Classical.choose_spec hex).2
      · rw [dite_eq_right hex, eval_C]
    rw [heq] at hev; exact hev)
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGs1_ne fun g hg ↦ ?_
  let ag : InitialData 4 K := fun w ↦
    if h : ∃ u : NonTop4, s1Rep u ∧ φ (upperInitMap r u) = w then g (Classical.choose h) else a₀ w
  have hag_G : eval ag G ≠ 0 := by
    have heq : eval g G_s1 = eval ag G := by
      unfold G_s1; simp only [aeval_def, eval_eval₂]
      have hid : (MvPolynomial.eval g).comp (algebraMap K (MvPolynomial NonTop4 K)) = RingHom.id K := by
        ext c; simp
      change eval₂ ((MvPolynomial.eval g).comp (algebraMap K _)) _ G = eval ag G
      rw [hid]; change eval _ G = eval ag G
      refine congrArg (fun f ↦ eval f G) (funext fun w ↦ ?_)
      dsimp only [toNonTop, ag]
      by_cases hex : ∃ u : NonTop4, s1Rep u ∧ φ (upperInitMap r u) = w <;> simp [hex]
    rwa [← heq]
  rw [eval_evalZeroVar, eval_rename]
  have hprof : updW3 (upperProf Q (ag ∘ φ) r) ![0, g (w3Sub 1), g (w3Sub 2), g (w3Sub 3)] =
      update g (w3Sub 0) 0 ∘ s1Collapse4 := by
    funext u
    by_cases hle : Cube.weight u.1 ≤ 2
    · rw [updW3_of_le2 _ _ u hle]
      have hw := upperInitMap_weight_lt4 r u hle
      rw [upperProf_of_lt Q (ag ∘ φ) r u hw]
      dsimp only [Function.comp_apply]
      rw [hfac_le2 u hw]
      have hs1_rep : s1Rep (s1Collapse4 u) := by
        refine ⟨(show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 → Cube.weight (s1Collapse4 v).1 ≤ 2 by decide) u hle,
          (show ∀ v : NonTop4, s1Collapse4 (s1Collapse4 v) = s1Collapse4 v by decide) u⟩
      have hex : ∃ v : NonTop4, s1Rep v ∧ φ (upperInitMap r v) = φ (upperInitMap r (s1Collapse4 u)) :=
        ⟨s1Collapse4 u, hs1_rep, rfl⟩
      dsimp only [ag]; rw [dite_eq_left hex]
      have heq_u : Classical.choose hex = s1Collapse4 u :=
        hinj_s1 _ _ (Classical.choose_spec hex).1.1 hs1_rep.1 (Classical.choose_spec hex).1.2 hs1_rep.2
          (Classical.choose_spec hex).2
      rw [heq_u]
      have hne0 : s1Collapse4 u ≠ w3Sub 0 :=
        (show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 → s1Collapse4 v ≠ w3Sub 0 by decide) u hle
      rw [update_of_ne hne0]
    · have h3 : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 := by
        revert u hle; decide
      have hs1_w3 : ∀ q : Fin 4, s1Collapse4 (w3Sub q) = w3Sub q := by decide
      have hne3 : ∀ i j : Fin 4, i ≠ j → w3Sub i ≠ w3Sub j := by decide
      rcases h3 with rfl | rfl | rfl | rfl
      · simp [updW3, hs1_w3 0]
      · simp [updW3, hs1_w3 1, hne3 1 0 (by decide)]
      · simp [updW3, hs1_w3 2, hne3 2 0 (by decide), hne3 2 1 (by decide)]
      · simp [updW3, hs1_w3 3, hne3 3 0 (by decide), hne3 3 1 (by decide), hne3 3 2 (by decide)]
  rw [← hprof]
  exact hvan ag hag_G (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3))

/-- If both `A|_{S₁^{(0)}}` and `B|_{S₁^{(0)}}` vanish at `y₀ = 0`, then `W_{y₀}|_{S₁^{(0)}} = 0`. -/
private theorem wronskianSub_y0_s1_eq_zero_of_evalZeroVar [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hA0 : evalZeroVar (w3Sub 0) (rename s1Collapse4 (topASub Q)) = 0)
    (hB0 : evalZeroVar (w3Sub 0) (rename s1Collapse4 (topBSub Q)) = 0) :
    rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0 := by
  have huniq : ∀ y : NonTop4, s1Collapse4 y = w3Sub 0 ↔ y = w3Sub 0 := by decide
  have hdegA : (rename s1Collapse4 (topASub Q)).degreeOf (w3Sub 0) ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub Q) (w3Sub 0)
      (fun y hy ↦ (huniq y).mp (hy.trans ((huniq (w3Sub 0)).mpr rfl)))
    rw [(huniq (w3Sub 0)).mpr rfl] at h1
    exact h1.trans (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hdegB : (rename s1Collapse4 (topBSub Q)).degreeOf (w3Sub 0) ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topBSub Q) (w3Sub 0)
      (fun y hy ↦ (huniq y).mp (hy.trans ((huniq (w3Sub 0)).mpr rfl)))
    rw [(huniq (w3Sub 0)).mpr rfl] at h1
    exact h1.trans (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hAeq := eq_X_mul_pderiv_add_evalZeroVar hdegA
  have hBeq := eq_X_mul_pderiv_add_evalZeroVar hdegB
  rw [hA0, add_zero] at hAeq
  rw [hB0, add_zero] at hBeq
  have hpd (R : MvPolynomial NonTop4 K) :
      rename s1Collapse4 (pderiv (w3Sub 0) R) = pderiv (w3Sub 0) (rename s1Collapse4 R) := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p u ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul]
      by_cases hu : u = w3Sub 0
      · subst hu
        rw [(huniq (w3Sub 0)).mpr rfl, pderiv_X_self, map_add, map_mul, map_mul,
          rename_X, (huniq (w3Sub 0)).mpr rfl, map_one, ih]
      · have hne : s1Collapse4 u ≠ w3Sub 0 := fun h ↦ hu ((huniq u).mp h)
        rw [pderiv_X_of_ne (Ne.symm hu), pderiv_X_of_ne hne.symm, mul_zero, zero_add,
          mul_zero, zero_add, map_mul, rename_X, ih]
  rw [wronskianSub, map_sub, map_mul, map_mul, hpd, hpd]
  conv_lhs => rw [hAeq, hBeq]
  simp only [Derivation.leibniz, pderiv_X_self, smul_eq_mul,
    MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hdegA),
    MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hdegB)]
  ring

/-- `bL0` further collapsed by `a₀₃, a₀₄ ↦ a₀₂` (for `U₁'`, Step 1.2). -/
def bL0U1 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = edgeY5 0 3 (by decide) ∨ w = edgeY5 0 4 (by decide) then edgeY5 0 2 (by decide)
  else bL0Collapse w

/-- `bL0` further collapsed by `a₀₂, a₀₃ ↦ a₀₁` (for `U₄'`, Step 1.2). -/
def bL0U4 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = edgeY5 0 2 (by decide) ∨ w = edgeY5 0 3 (by decide) then edgeY5 0 1 (by decide)
  else bL0Collapse w

/-- `bL0` further collapsed by `a₀₃, a₀₄ ↦ a₀₁` (for `U₂'`, Step 1.3a). -/
def bL0U2 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = edgeY5 0 3 (by decide) ∨ w = edgeY5 0 4 (by decide) then edgeY5 0 1 (by decide)
  else bL0Collapse w

/-- `bL0` further collapsed by `a₀₂, a₀₄ ↦ a₀₁` (for `U₃'`, Step 1.3b). -/
def bL0U3 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = edgeY5 0 2 (by decide) ∨ w = edgeY5 0 4 (by decide) then edgeY5 0 1 (by decide)
  else bL0Collapse w

private theorem bL0U1_comp : ∀ w, bL0U1 w = bL0U1 (bL0Collapse w) := by decide
private theorem bL0U4_comp : ∀ w, bL0U4 w = bL0U4 (bL0Collapse w) := by decide
private theorem bL0U2_comp : ∀ w, bL0U2 w = bL0U2 (bL0Collapse w) := by decide
private theorem bL0U3_comp : ∀ w, bL0U3 w = bL0U3 (bL0Collapse w) := by decide

private theorem fin5_cover_three :
    ∀ r k₁ k₂ k₃ m : Fin 5, r ≠ 0 → k₁ ≠ 0 → k₂ ≠ 0 → k₃ ≠ 0 →
    k₁ ≠ r → k₂ ≠ r → k₃ ≠ r → k₁ ≠ k₂ → k₁ ≠ k₃ → k₂ ≠ k₃ →
    m ≠ 0 → m ≠ r → m ≠ k₁ → m ≠ k₂ → m = k₃ := by
  intro r k₁ k₂ k₃ m hr hk₁ hk₂ hk₃ hk₁r hk₂r hk₃r hk₁₂ hk₁₃ hk₂₃ hm0 hmr hm1 hm2
  let S : Finset (Fin 5) := {0, r, k₁, k₂, k₃}
  have hcard : S.card = 5 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hr.symm, hk₁.symm, hk₂.symm, hk₃.symm]),
      Finset.card_insert_of_notMem (by simp [hk₁r.symm, hk₂r.symm, hk₃r.symm]),
      Finset.card_insert_of_notMem (by simp [hk₁₂, hk₁₃]),
      Finset.card_insert_of_notMem (by simp [hk₂₃]), Finset.card_singleton]
  have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
  have hmem : m ∈ S := by rw [huniv]; exact Finset.mem_univ m
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hm0
  · exact absurd rfl hmr
  · exact absurd rfl hm1
  · exact absurd rfl hm2
  · rfl

private theorem upSlot_cover_three :
    ∀ r k₁ k₂ k₃ : Fin 5, r ≠ 0 → k₁ ≠ 0 → k₂ ≠ 0 → k₃ ≠ 0 →
    k₁ ≠ r → k₂ ≠ r → k₃ ≠ r → k₁ ≠ k₂ → k₁ ≠ k₃ → k₂ ≠ k₃ →
    ∀ u : NonTop4, ¬ Cube.weight u.1 ≤ 2 →
    u = w3Sub 0 ∨ u = upSlot r k₁ ∨ u = upSlot r k₂ ∨ u = upSlot r k₃ := by decide

set_option maxHeartbeats 800000 in
/-- Generic 3-slot sweep on `U_r'` (`r ∈ {1, 2, 3, 4}`) under a collapse `φ` factoring through
`bL0Collapse`, eliminating `R|_{S₁^{(0)}, y₀=0}` whenever 3 disjoint/ordered slots `(k₁, e₁, s₁)`,
`(k₂, e₂, s₂)`, `(k₃, e₃, s₃)` are alive on `S₁^{(0)}`. -/
private theorem step12_13_kill_of_three_slots [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0WLowHyp Q) (hWy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    (r : Fin 5) (hr : r ≠ 0) (φ : InitialVertex 4 → InitialVertex 4)
    (hφ_comp : ∀ w, φ w = φ (bL0Collapse w))
    (hφ_A0_ne : rename φ (lowerA4 (polyFn Q) 0) ≠ 0)
    (hφ_facS : ∀ m : Fin 5, m ≠ 0 → ∀ u, φ (lowerInitSub m u) = collEmb φ s1Collapse4 m (s1Collapse4 u))
    (hφ_injS : ∀ m : Fin 5, m ≠ 0 → Injective (collEmb φ s1Collapse4 m))
    (hφ_le2 : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) →
      φ ⟨Fin.insertNth r true u.1, hw⟩ = φ (upperInitMap r (s1Collapse4 u)))
    (hφ_injU : ∀ u v : NonTop4, Cube.weight u.1 ≤ 2 → Cube.weight v.1 ≤ 2 →
      s1Collapse4 u = u → s1Collapse4 v = v →
      φ (upperInitMap r u) = φ (upperInitMap r v) → u = v)
    (k₁ k₂ k₃ : Fin 5) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0)
    (hk₁r : k₁ ≠ r) (hk₂r : k₂ ≠ r) (hk₃r : k₃ ≠ r)
    (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃)
    (e₁ e₂ e₃ : InitialVertex 4) (s₁ s₂ s₃ : NonTop4)
    (hslot1 : upSlot r k₁ = w3Sub 1 ∨ upSlot r k₁ = w3Sub 2 ∨ upSlot r k₁ = w3Sub 3)
    (hslot2 : upSlot r k₂ = w3Sub 1 ∨ upSlot r k₂ = w3Sub 2 ∨ upSlot r k₂ = w3Sub 3)
    (hslot3 : upSlot r k₃ = w3Sub 1 ∨ upSlot r k₃ = w3Sub 2 ∨ upSlot r k₃ = w3Sub 3)
    (huniq1 : ∀ u : NonTop4, φ (lowerInitSub k₁ u) = e₁ ↔ u = s₁)
    (huniq2 : ∀ u : NonTop4, φ (lowerInitSub k₂ u) = e₂ ↔ u = s₂)
    (huniq3 : ∀ u : NonTop4, φ (lowerInitSub k₃ u) = e₃ ↔ u = s₃)
    (hnot1_U : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) → φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e₁)
    (hnot2_U : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) → φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e₂)
    (hnot3_U : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) → φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e₃)
    (hnot1_L : ∀ m : Fin 5, m ≠ 0 → m ≠ r → m ≠ k₁ → ∀ u : NonTop4, φ (lowerInitSub m u) ≠ e₁)
    (hnot2_L : ∀ m : Fin 5, m ≠ 0 → m ≠ r → m ≠ k₁ → m ≠ k₂ → ∀ u : NonTop4, φ (lowerInitSub m u) ≠ e₂)
    (hW1 : rename s1Collapse4 (wronskianSub Q s₁) ≠ 0)
    (hW2 : rename s1Collapse4 (wronskianSub Q s₂) ≠ 0)
    (hW3 : rename s1Collapse4 (wronskianSub Q s₃) ≠ 0) :
    False := by
  have hMA := h.cand.multiAffine
  have hB0_phi : rename φ (lowerB4 (polyFn Q) 0) = 0 := by
    have hc : φ = φ ∘ bL0Collapse := funext hφ_comp
    rw [hc, ← rename_rename, bL0_lower0_B_eq_zero h, map_zero]
  have hA_ne (m : Fin 5) : rename φ (lowerA4 (polyFn Q) m) ≠ 0 := by
    by_cases hm : m = 0
    · subst hm; exact hφ_A0_ne
    · rw [rename_lowerA4_eq hMA]
      exact lower_rename_ne_zero_of_fac (hφ_facS m hm) (hφ_injS m hm) h.s1A_ne
  have hW_ne (m : Fin 5) (hm : m ≠ 0) (s : NonTop4) (hWs : rename s1Collapse4 (wronskianSub Q s) ≠ 0) :
      rename (φ ∘ lowerInitSub m) (wronskianSub Q s) ≠ 0 :=
    lower_rename_ne_zero_of_fac (hφ_facS m hm) (hφ_injS m hm) hWs
  have hUp0 : upSlot r 0 = w3Sub 0 := upSlot_zero_eq_w3Sub_0 r hr
  have hkillR (R : MvPolynomial NonTop4 K) (hR_deg : ∀ u, R.degreeOf u ≤ 1)
      (hR_zero : rename bL0Collapse (clearedUpperEval Q r R) = 0) :
      evalZeroVar (w3Sub 0) (rename s1Collapse4 R) = 0 := by
    have hR_phi : rename φ (clearedUpperEval Q r R) = 0 := by
      have hc : φ = φ ∘ bL0Collapse := funext hφ_comp
      rw [hc, ← rename_rename, hR_zero, map_zero]
    let H : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, rename φ (lowerA4 (polyFn Q) m)
    have hH_ne : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m
    have hbase : ∀ a : InitialData 4 K, eval a H ≠ 0 →
        eval (update (upperProf Q (a ∘ φ) r) (w3Sub 0) 0) R = 0 := by
      intro a ha
      dsimp only [H] at ha; rw [map_prod] at ha
      have haA : ∀ m : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦ by
        have h1 := (Finset.prod_ne_zero_iff.mp ha) m (Finset.mem_univ m)
        rwa [eval_rename] at h1
      have h0 := congrArg (MvPolynomial.eval a) hR_phi
      rw [map_zero, eval_rename, eval_clearedUpperEval r hR_deg (a ∘ φ) (fun m _ ↦ haA m)] at h0
      have hR0 : eval (upperProf Q (a ∘ φ) r) R = 0 :=
        (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun m hm ↦ haA m)
      have hz0 : upperProf Q (a ∘ φ) r (w3Sub 0) = 0 := by
        rw [← hUp0, upperProf_upSlot Q (a ∘ φ) hr.symm]
        unfold lowerZ; simp only [Function.comp_id]
        have hb0 := congrArg (MvPolynomial.eval a) hB0_phi
        rw [map_zero, eval_rename] at hb0; rw [hb0, neg_zero, zero_div]
      have harg : update (upperProf Q (a ∘ φ) r) (w3Sub 0) 0 = upperProf Q (a ∘ φ) r := by
        rw [← hz0, update_eq_self]
      rw [harg]; exact hR0
    have hne01 : upSlot r k₁ ≠ w3Sub 0 := by rcases hslot1 with h | h | h <;> rw [h] <;> decide
    have hne02 : upSlot r k₂ ≠ w3Sub 0 := by rcases hslot2 with h | h | h <;> rw [h] <;> decide
    have hne03 : upSlot r k₃ ≠ w3Sub 0 := by rcases hslot3 with h | h | h <;> rw [h] <;> decide
    have hne12 : upSlot r k₁ ≠ upSlot r k₂ := fun he ↦ hk₁₂ (upSlot_injective r hk₁r hk₂r he)
    have hne13 : upSlot r k₁ ≠ upSlot r k₃ := fun he ↦ hk₁₃ (upSlot_injective r hk₁r hk₃r he)
    have hne23 : upSlot r k₂ ≠ upSlot r k₃ := fun he ↦ hk₂₃ (upSlot_injective r hk₂r hk₃r he)
    -- Step 1: peel `e₁` into slot `upSlot r k₁`!
    obtain ⟨G₁, hG₁, hv1⟩ := peel_mobius_slot (α := Unit) (u_slot := upSlot r k₁) hMA huniq1
      (hW_ne k₁ hk₁ s₁ hW1) hH_ne
      (fun _ a ↦ update (upperProf Q (a ∘ φ) r) (w3Sub 0) 0)
      (fun _ a t _ ↦ by
        funext u
        by_cases hu0 : u = w3Sub 0
        · subst hu0; simp [hne01.symm]
        · by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
          · have hne1 : u ≠ upSlot r k₁ := fun h ↦ not_lt_upSlot hk₁r (h ▸ hw)
            rw [update_of_ne hu0, update_of_ne hne1, update_of_ne hu0,
              upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
            exact update_of_ne (hnot1_U u hw) t a
          · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hw
            have hm0 : missCoord (Fin.insertNth r true u.1) ≠ 0 := fun h0 ↦
              hu0 (heq.trans (by rw [h0, hUp0]))
            rw [heq, update_of_ne (by rwa [← heq]), upperProf_upSlot _ _ hne]
            by_cases hmk : missCoord (Fin.insertNth r true u.1) = k₁
            · rw [hmk, update_self]
            · have hune : upSlot r (missCoord (Fin.insertNth r true u.1)) ≠ upSlot r k₁ :=
                fun hu ↦ hmk (upSlot_injective r hne hk₁r hu)
              rw [update_of_ne hune, update_of_ne (by rwa [← heq]), upperProf_upSlot _ _ hne,
                lowerZ_id_eq hMA, lowerZ_id_eq hMA]
              have hL : update a e₁ t ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth r true u.1)) =
                  a ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth r true u.1)) := by
                funext v; dsimp only [Function.comp_apply]
                exact update_of_ne (hnot1_L _ hm0 hne hmk v) t a
              change -eval (update a e₁ t ∘ φ ∘ lowerInitSub _) (topBSub Q) /
                eval (update a e₁ t ∘ φ ∘ lowerInitSub _) (topASub Q) = _
              rw [hL]; rfl)
      (fun a ha _ ↦ hbase a ha)
    -- Step 2: peel `e₂` into slot `upSlot r k₂`!
    obtain ⟨G₂, hG₂, hv2⟩ := peel_mobius_slot (α := K) (u_slot := upSlot r k₂) hMA huniq2
      (hW_ne k₂ hk₂ s₂ hW2) hG₁
      (fun z₁ a ↦ update (update (upperProf Q (a ∘ φ) r) (w3Sub 0) 0) (upSlot r k₁) z₁)
      (fun z₁ a t _ ↦ by
        funext u
        by_cases hu1 : u = upSlot r k₁
        · subst hu1; simp [hne12]
        · by_cases hu0 : u = w3Sub 0
          · subst hu0; simp [hne02.symm, hne01.symm]
          · by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
            · have hne2 : u ≠ upSlot r k₂ := fun h ↦ not_lt_upSlot hk₂r (h ▸ hw)
              rw [update_of_ne hu1, update_of_ne hu0, update_of_ne hne2, update_of_ne hu1,
                update_of_ne hu0, upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
              exact update_of_ne (hnot2_U u hw) t a
            · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hw
              have hm0 : missCoord (Fin.insertNth r true u.1) ≠ 0 := fun h0 ↦
                hu0 (heq.trans (by rw [h0, hUp0]))
              have hmk1 : missCoord (Fin.insertNth r true u.1) ≠ k₁ := fun h1 ↦
                hu1 (heq.trans (by rw [h1]))
              rw [heq, update_of_ne (by rwa [← heq]), update_of_ne (by rwa [← heq]),
                upperProf_upSlot _ _ hne]
              by_cases hmk : missCoord (Fin.insertNth r true u.1) = k₂
              · rw [hmk, update_self]
              · have hune : upSlot r (missCoord (Fin.insertNth r true u.1)) ≠ upSlot r k₂ :=
                  fun hu ↦ hmk (upSlot_injective r hne hk₂r hu)
                rw [update_of_ne hune, update_of_ne (by rwa [← heq]), update_of_ne (by rwa [← heq]),
                  upperProf_upSlot _ _ hne, lowerZ_id_eq hMA, lowerZ_id_eq hMA]
                have hL : update a e₂ t ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth r true u.1)) =
                    a ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth r true u.1)) := by
                  funext v; dsimp only [Function.comp_apply]
                  exact update_of_ne (hnot2_L _ hm0 hne hmk1 hmk v) t a
                change -eval (update a e₂ t ∘ φ ∘ lowerInitSub _) (topBSub Q) /
                  eval (update a e₂ t ∘ φ ∘ lowerInitSub _) (topASub Q) = _
                rw [hL]; rfl)
      (fun a ha z₁ ↦ hv1 a ha () z₁)
    -- Step 3: peel `e₃` into slot `upSlot r k₃`! (Now `0, k₁, k₂` are already replaced by constants!)
    have hcover : ∀ m : Fin 5, m ≠ 0 → m ≠ r → m ≠ k₁ → m ≠ k₂ → m = k₃ :=
      fun m hm0 hmr hm1 hm2 ↦
        fin5_cover_three r k₁ k₂ k₃ m hr hk₁ hk₂ hk₃ hk₁r hk₂r hk₃r hk₁₂ hk₁₃ hk₂₃ hm0 hmr hm1 hm2
    obtain ⟨G₃, hG₃, hv3⟩ := peel_mobius_slot (α := K × K) (u_slot := upSlot r k₃) hMA huniq3
      (hW_ne k₃ hk₃ s₃ hW3) hG₂
      (fun p a ↦ update (update (update (upperProf Q (a ∘ φ) r) (w3Sub 0) 0) (upSlot r k₁) p.1) (upSlot r k₂) p.2)
      (fun p a t _ ↦ by
        funext u
        by_cases hu2 : u = upSlot r k₂
        · subst hu2; simp [hne23]
        · by_cases hu1 : u = upSlot r k₁
          · subst hu1; simp [hne13, hne12]
          · by_cases hu0 : u = w3Sub 0
            · subst hu0; simp [hne03.symm, hne02.symm, hne01.symm]
            · by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
              · have hne3 : u ≠ upSlot r k₃ := fun h ↦ not_lt_upSlot hk₃r (h ▸ hw)
                rw [update_of_ne hu2, update_of_ne hu1, update_of_ne hu0, update_of_ne hne3,
                  update_of_ne hu2, update_of_ne hu1, update_of_ne hu0,
                  upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
                exact update_of_ne (hnot3_U u hw) t a
              · obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hw
                have hm0 : missCoord (Fin.insertNth r true u.1) ≠ 0 := fun h0 ↦
                  hu0 (heq.trans (by rw [h0, hUp0]))
                have hmk1 : missCoord (Fin.insertNth r true u.1) ≠ k₁ := fun h1 ↦
                  hu1 (heq.trans (by rw [h1]))
                have hmk2 : missCoord (Fin.insertNth r true u.1) ≠ k₂ := fun h2 ↦
                  hu2 (heq.trans (by rw [h2]))
                have hmk3 : missCoord (Fin.insertNth r true u.1) = k₃ := hcover _ hm0 hne hmk1 hmk2
                rw [heq, hmk3, update_of_ne hne23.symm, update_of_ne hne13.symm, update_of_ne hne03,
                  upperProf_upSlot _ _ hk₃r, update_self]
      )
      (fun a ha p ↦ hv2 a ha p.1 p.2)
    -- Finish: all 4 weight-3 slots `(0, z₁, z₂, z₃)` are free!
    refine evalZeroVar_y0_s1_eq_zero_of_open_sweep (Q := Q) hφ_le2 hφ_injU hG₃ fun a ha z₁ z₂ z₃ ↦ ?_
    let fz : NonTop4 → K := fun u ↦ if u = w3Sub 1 then z₁ else if u = w3Sub 2 then z₂ else z₃
    have hne3 : ∀ i j : Fin 4, i ≠ j → w3Sub i ≠ w3Sub j := by decide
    have hprof : updW3 (upperProf Q (a ∘ φ) r) ![0, z₁, z₂, z₃] =
        update (update (update (update (upperProf Q (a ∘ φ) r) (w3Sub 0) 0)
          (upSlot r k₁) (fz (upSlot r k₁))) (upSlot r k₂) (fz (upSlot r k₂)))
          (upSlot r k₃) (fz (upSlot r k₃)) := by
      funext u
      by_cases hle : Cube.weight u.1 ≤ 2
      · rw [updW3_of_le2 _ _ u hle]
        have hu0 : u ≠ w3Sub 0 := fun h ↦ by subst h; revert hle; decide
        have hu1 : u ≠ upSlot r k₁ := fun h ↦ by rcases hslot1 with h1 | h1 | h1 <;> rw [h1] at h <;> (subst h; revert hle; decide)
        have hu2 : u ≠ upSlot r k₂ := fun h ↦ by rcases hslot2 with h2 | h2 | h2 <;> rw [h2] at h <;> (subst h; revert hle; decide)
        have hu3 : u ≠ upSlot r k₃ := fun h ↦ by rcases hslot3 with h3 | h3 | h3 <;> rw [h3] at h <;> (subst h; revert hle; decide)
        simp [hu0, hu1, hu2, hu3]
      · have hmem := upSlot_cover_three r k₁ k₂ k₃ hr hk₁ hk₂ hk₃ hk₁r hk₂r hk₃r hk₁₂ hk₁₃ hk₂₃ u hle
        rcases hmem with rfl | rfl | rfl | rfl
        · simp [updW3, hne01.symm, hne02.symm, hne03.symm]
        · rw [update_of_ne hne13, update_of_ne hne12, update_self]
          rcases hslot1 with h1 | h1 | h1
          · simp [h1, updW3, fz, hne3 1 0 (by decide)]
          · simp [h1, updW3, fz, hne3 2 0 (by decide), hne3 2 1 (by decide)]
          · simp [h1, updW3, fz, hne3 3 0 (by decide), hne3 3 1 (by decide), hne3 3 2 (by decide)]
        · rw [update_of_ne hne23, update_self]
          rcases hslot2 with h2 | h2 | h2
          · simp [h2, updW3, fz, hne3 1 0 (by decide)]
          · simp [h2, updW3, fz, hne3 2 0 (by decide), hne3 2 1 (by decide)]
          · simp [h2, updW3, fz, hne3 3 0 (by decide), hne3 3 1 (by decide), hne3 3 2 (by decide)]
        · rw [update_self]
          rcases hslot3 with h3 | h3 | h3
          · simp [h3, updW3, fz, hne3 1 0 (by decide)]
          · simp [h3, updW3, fz, hne3 2 0 (by decide), hne3 2 1 (by decide)]
          · simp [h3, updW3, fz, hne3 3 0 (by decide), hne3 3 1 (by decide), hne3 3 2 (by decide)]
    rw [hprof]
    exact hv3 a ha (fz (upSlot r k₁), fz (upSlot r k₂)) (fz (upSlot r k₃))
  obtain ⟨hUA, hUB⟩ := step11_bL0_clearedUpper_eq_zero h hWy0 r hr
  exact hWy0 (wronskianSub_y0_s1_eq_zero_of_evalZeroVar hMA
    (hkillR (topASub Q) (degreeOf_topASub_le_one hMA) hUA)
    (hkillR (topBSub Q) (degreeOf_topBSub_le_one hMA) hUB))

/-- Helper: `rename φ (lowerA4 (polyFn Q) 0) ≠ 0` when `wLowCollapse` factors through `φ ∘ lowerInitSub 0`. -/
private theorem lowerA4_zero_ne_of_wLow_fac [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0WLowHyp Q) (φ : InitialVertex 4 → InitialVertex 4)
    (hfac : ∃ g : InitialVertex 4 → Fin 4, ∀ u : NonTop4, g (φ (lowerInitSub 0 u)) = wLowCollapse u) :
    rename φ (lowerA4 (polyFn Q) 0) ≠ 0 := by
  obtain ⟨g, hg⟩ := hfac
  intro h0; apply h.wLowA_ne
  rw [rename_lowerA4_eq h.cand.multiAffine] at h0
  have hc : wLowCollapse = g ∘ (φ ∘ lowerInitSub 0) := funext fun u ↦ (hg u).symm
  rw [hc, ← rename_rename, h0, map_zero]

/-- 8-coefficient lemma (characteristic-free!): if `F` has `degreeOf ≤ 1` in three distinct
variables `v₁, v₂, v₃`, and `F` vanishes both on `{v₃ = v₂}` and on `{v₂ = v₁}`, then `F = 0`. -/
theorem eq_zero_of_diag_23_and_12 [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {v₁ v₂ v₃ : σ} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    {F : MvPolynomial σ K}
    (hd1 : F.degreeOf v₁ ≤ 1) (hd2 : F.degreeOf v₂ ≤ 1) (hd3 : F.degreeOf v₃ ≤ 1)
    (hdiag23 : rename (update id v₃ v₂) F = 0)
    (hdiag12 : rename (update id v₂ v₁) F = 0) :
    F = 0 := by
  let e1 := evalZeroVar (K := K) v₁
  let p1 := pderiv (R := K) v₁
  let e2 := evalZeroVar (K := K) v₂
  let p2 := pderiv (R := K) v₂
  let e3 := evalZeroVar (K := K) v₃
  let p3 := pderiv (R := K) v₃
  let c000 := e1 (e2 (e3 F))
  let c001 := e1 (e2 (p3 F))
  let c010 := e1 (p2 (e3 F))
  let c011 := e1 (p2 (p3 F))
  let c100 := p1 (e2 (e3 F))
  let c101 := p1 (e2 (p3 F))
  let c110 := p1 (p2 (e3 F))
  let c111 := p1 (p2 (p3 F))
  have hdec (g : σ → K) (x y z : K) :
      eval (update (update (update g v₁ x) v₂ y) v₃ z) F =
        eval g c000 + z * eval g c001 + y * eval g c010 + y * z * eval g c011 +
        x * eval g c100 + x * z * eval g c101 + x * y * eval g c110 + x * y * z * eval g c111 := by
    have h3 := eval_update_linear hd3 (update (update g v₁ x) v₂ y) z
    have h2e := eval_update_linear ((degreeOf_evalZeroVar_le v₃ v₂ F).trans hd2) (update g v₁ x) y
    have h2p := eval_update_linear ((degreeOf_pderiv_le v₃ v₂ F).trans hd2) (update g v₁ x) y
    have h1ee := eval_update_linear ((degreeOf_evalZeroVar_le v₂ v₁ _).trans ((degreeOf_evalZeroVar_le v₃ v₁ F).trans hd1)) g x
    have h1ep := eval_update_linear ((degreeOf_evalZeroVar_le v₂ v₁ _).trans ((degreeOf_pderiv_le v₃ v₁ F).trans hd1)) g x
    have h1pe := eval_update_linear ((degreeOf_pderiv_le v₂ v₁ _).trans ((degreeOf_evalZeroVar_le v₃ v₁ F).trans hd1)) g x
    have h1pp := eval_update_linear ((degreeOf_pderiv_le v₂ v₁ _).trans ((degreeOf_pderiv_le v₃ v₁ F).trans hd1)) g x
    dsimp only [c000, c001, c010, c011, c100, c101, c110, c111, e1, p1, e2, p2, e3, p3]
    rw [h3, h2e, h2p, h1ee, h1ep, h1pe, h1pp]; ring
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial σ K)) one_ne_zero fun g _ ↦ ?_
  have hev23 (x y : K) : eval (update (update (update g v₁ x) v₂ y) v₃ y) F = 0 := by
    have h0 := congrArg (MvPolynomial.eval (update (update g v₁ x) v₂ y)) hdiag23
    rw [map_zero, eval_rename] at h0
    have harg : update (update g v₁ x) v₂ y ∘ update id v₃ v₂ =
        update (update (update g v₁ x) v₂ y) v₃ y := by
      funext u; dsimp only [Function.comp_apply]
      by_cases hu3 : u = v₃
      · subst hu3; simp
      · simp [hu3]
    rwa [harg] at h0
  have hev12 (x z : K) : eval (update (update (update g v₁ x) v₂ x) v₃ z) F = 0 := by
    have h0 := congrArg (MvPolynomial.eval (update (update g v₁ x) v₃ z)) hdiag12
    rw [map_zero, eval_rename] at h0
    have harg : update (update g v₁ x) v₃ z ∘ update id v₂ v₁ =
        update (update (update g v₁ x) v₂ x) v₃ z := by
      funext u; dsimp only [Function.comp_apply]
      by_cases hu3 : u = v₃
      · subst hu3; simp [h23.symm]
      · by_cases hu2 : u = v₂
        · subst hu2; simp [hu3, h13]
        · simp [hu2, hu3]
    rwa [harg] at h0
  have hq0 := quad_coeffs_eq_zero_outside (eval g c000) (eval g c001 + eval g c010) (eval g c011)
    1 one_ne_zero fun y _ ↦ by
      have := hev23 0 y; rw [hdec] at this; linear_combination this
  have hq1 := quad_coeffs_eq_zero_outside (eval g c100) (eval g c101 + eval g c110) (eval g c111)
    1 one_ne_zero fun y _ ↦ by
      have h0 := hev23 0 y; have h1 := hev23 1 y; rw [hdec] at h0 h1; linear_combination h1 - h0
  have hq2 := quad_coeffs_eq_zero_outside (eval g c000) (eval g c010 + eval g c100) (eval g c110)
    1 one_ne_zero fun x _ ↦ by
      have := hev12 x 0; rw [hdec] at this; linear_combination this
  have hq3 := quad_coeffs_eq_zero_outside (eval g c001) (eval g c011 + eval g c101) (eval g c111)
    1 one_ne_zero fun x _ ↦ by
      have h0 := hev12 x 0; have h1 := hev12 x 1; rw [hdec] at h0 h1; linear_combination h1 - h0
  have hself : update (update (update g v₁ (g v₁)) v₂ (g v₂)) v₃ (g v₃) = g := by
    rw [update_eq_self, update_eq_self, update_eq_self]
  rw [← hself, hdec]
  obtain ⟨h000, h01_00, h011⟩ := hq0
  obtain ⟨h100, h11_10, h111⟩ := hq1
  obtain ⟨_, h010_100, h110⟩ := hq2
  obtain ⟨h001, h011_101, _⟩ := hq3
  have h010 : eval g c010 = 0 := by linear_combination h01_00 - h001
  have h101 : eval g c101 = 0 := by linear_combination h011_101 - h011
  rw [h000, h001, h010, h011, h100, h101, h110, h111]; ring

/-- Step 1.4 collapse for Move 1 (`U₁'`): `bL0U1` plus `w2Init 0 3, w2Init 0 4 ↦ w2Init 0 2`. -/
def m1Collapse (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 3 (by decide) ∨ w = w2Init 0 4 (by decide) then w2Init 0 2 (by decide)
  else bL0U1 w

/-- Step 1.4 collapse for Move 2 (`U₄'`): `bL0U4` plus `w2Init 0 2 ↦ w2Init 0 1` and `w2Init 0 3 ↦ w2Init 0 1`. -/
def m2Collapse (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 2 (by decide) ∨ w = w2Init 0 3 (by decide) then w2Init 0 1 (by decide)
  else bL0U4 w

def dmap1 (u : NonTop4) : NonTop4 :=
  if u = w2Sub 0 3 (by decide) then w2Sub 0 2 (by decide) else u

def dmap2 (u : NonTop4) : NonTop4 :=
  if u = w2Sub 0 2 (by decide) then w2Sub 0 1 (by decide) else u

private theorem dmap1_eq_update : dmap1 = update id (w2Sub 0 3 (by decide)) (w2Sub 0 2 (by decide)) := by
  funext u; unfold dmap1; by_cases h : u = w2Sub 0 3 (by decide) <;> simp [h]

private theorem dmap2_eq_update : dmap2 = update id (w2Sub 0 2 (by decide)) (w2Sub 0 1 (by decide)) := by
  funext u; unfold dmap2; by_cases h : u = w2Sub 0 2 (by decide) <;> simp [h]

private def m1SubU0 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 0 then m1Collapse (lowerInitSub 2 (w1Sub 1)) else w

private def m1SubBoth (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 2 (by decide) then m1Collapse (lowerInitSub 2 (w2Sub 1 2 (by decide))) else m1SubU0 w

private def m2SubU0 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 0 then m2Collapse (lowerInitSub 1 (w1Sub 1)) else w

private def m2SubBoth (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 1 (by decide) then m2Collapse (lowerInitSub 1 (w2Sub 1 2 (by decide))) else m2SubU0 w

private theorem m1Collapse_comp : ∀ w, m1Collapse w = m1Collapse (bL0Collapse w) := by decide
private theorem m2Collapse_comp : ∀ w, m2Collapse w = m2Collapse (bL0Collapse w) := by decide

private theorem pderiv_rename_of_unique_preimage {σ : Type*} [DecidableEq σ]
    (f : σ → σ) (v : σ) (hf : ∀ y, f y = v ↔ y = v) (F : MvPolynomial σ K) :
    pderiv v (rename f F) = rename f (pderiv v F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul]
    by_cases hu : u = v
    · subst hu
      rw [(hf u).mpr rfl, pderiv_X_self, map_add, map_mul, map_mul,
        rename_X, (hf u).mpr rfl, map_one, ih]
    · have hne : f u ≠ v := fun he ↦ hu ((hf u).mp he)
      rw [pderiv_X_of_ne (Ne.symm hu), pderiv_X_of_ne hne.symm, mul_zero, zero_add,
        mul_zero, zero_add, map_mul, rename_X, ih]

private def s1D1Finset : Finset NonTop4 :=
  {bSub, w1Sub 0, w1Sub 1, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide), w2Sub 1 2 (by decide), w3Sub 0}

private def s1D2Finset : Finset NonTop4 :=
  {bSub, w1Sub 0, w1Sub 1, w2Sub 0 1 (by decide), w2Sub 0 3 (by decide), w2Sub 1 2 (by decide), w3Sub 0}

private theorem m1_L_inj : ∀ u v : NonTop4,
    u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
    v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
    s1Collapse4 u = u → s1Collapse4 v = v → dmap1 u = u → dmap1 v = v →
    m1Collapse (lowerInitSub 2 u) = m1Collapse (lowerInitSub 2 v) → u = v := by
  have hmem : ∀ u : NonTop4, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
      s1Collapse4 u = u → dmap1 u = u → u ∈ s1D1Finset := by decide
  have hcard : (s1D1Finset.image (fun u ↦ m1Collapse (lowerInitSub 2 u))).card = s1D1Finset.card := by decide
  have hinj := Finset.injOn_of_card_image_eq hcard
  intro u v hu hv hsu hsv hdu hdv heq
  exact hinj (hmem u hu hsu hdu) (hmem v hv hsv hdv) heq

private theorem m2_L_inj : ∀ u v : NonTop4,
    u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
    v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
    s1Collapse4 u = u → s1Collapse4 v = v → dmap2 u = u → dmap2 v = v →
    m2Collapse (lowerInitSub 1 u) = m2Collapse (lowerInitSub 1 v) → u = v := by
  have hmem : ∀ u : NonTop4, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
      s1Collapse4 u = u → dmap2 u = u → u ∈ s1D2Finset := by decide
  have hcard : (s1D2Finset.image (fun u ↦ m2Collapse (lowerInitSub 1 u))).card = s1D2Finset.card := by decide
  have hinj := Finset.injOn_of_card_image_eq hcard
  intro u v hu hv hsu hsv hdu hdv heq
  exact hinj (hmem u hu hsu hdu) (hmem v hv hsv hdv) heq

private theorem m1_subBoth_wLow : ∀ u : NonTop4,
    u ∈ s1D1Finset → u ≠ w2Sub 0 1 (by decide) →
    m1SubBoth (m1Collapse (lowerInitSub 2 u)) =
      ![m1Collapse (lowerInitSub 2 bSub), m1Collapse (lowerInitSub 2 (w1Sub 1)),
        m1Collapse (lowerInitSub 2 (w2Sub 1 2 (by decide))),
        m1Collapse (lowerInitSub 2 (w3Sub 0))] (wLowCollapse u) := by decide

private theorem m2_subBoth_wLow : ∀ u : NonTop4,
    u ∈ s1D2Finset → u ≠ w2Sub 0 3 (by decide) →
    m2SubBoth (m2Collapse (lowerInitSub 1 u)) =
      ![m2Collapse (lowerInitSub 1 bSub), m2Collapse (lowerInitSub 1 (w1Sub 1)),
        m2Collapse (lowerInitSub 1 (w2Sub 1 2 (by decide))),
        m2Collapse (lowerInitSub 1 (w3Sub 0))] (wLowCollapse u) := by decide

set_option maxHeartbeats 1200000 in
/-- **Theorem 1 (`wronskianSub_y0_s1Collapse4_eq_zero`):**
Under `TopB0Hyp Q`, the `y₀`-Wronskian vanishes identically on `S₁^{(0)}`. -/
theorem wronskianSub_y0_s1Collapse4_eq_zero_of_wLow [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0WLowHyp Q) :
    rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0 := by
  by_contra hWy0
  have hMA := h.cand.multiAffine
  -- Step 1.2a: `W_{y₁}|_{S₁^{(0)}} = 0` (via `U₁'` and `bL0U1`).
  have hWy1 : rename s1Collapse4 (wronskianSub Q (w3Sub 1)) = 0 := by
    by_contra hne
    exact step12_13_kill_of_three_slots h hWy0 1 (by decide) bL0U1 bL0U1_comp
      (lowerA4_zero_ne_of_wLow_fac h bL0U1 ⟨fun w ↦ ⟨Cube.weight w.1, by
        have := w.2; omega⟩, by decide⟩)
      (by decide) (by decide) (by decide) (by decide)
      2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (edgeY5 1 2 (by decide)) (edgeY5 1 3 (by decide)) (edgeY5 1 4 (by decide))
      (w3Sub 1) (w3Sub 1) (w3Sub 1)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) hne hne hne
  -- Step 1.2b: `W_{y₃}|_{S₁^{(0)}} = 0` (via `U₄'` and `bL0U4`).
  have hWy3 : rename s1Collapse4 (wronskianSub Q (w3Sub 3)) = 0 := by
    by_contra hne
    exact step12_13_kill_of_three_slots h hWy0 4 (by decide) bL0U4 bL0U4_comp
      (lowerA4_zero_ne_of_wLow_fac h bL0U4 ⟨fun w ↦ ⟨Cube.weight w.1, by
        have := w.2; omega⟩, by decide⟩)
      (by decide) (by decide) (by decide) (by decide)
      1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (edgeY5 1 4 (by decide)) (edgeY5 2 4 (by decide)) (edgeY5 3 4 (by decide))
      (w3Sub 3) (w3Sub 3) (w3Sub 3)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) hne hne hne
  -- Helper: `rename s1Collapse4 (wronskianSub Q v)` is `-(hS^2 * (α ∂β - β ∂α))` for uncollapsed `v`.
  obtain ⟨hS, α, β, hhS, hα, hAeq, hBeq, hcop⟩ :=
    exists_coprime_factor (rename s1Collapse4 (topASub Q)) (rename s1Collapse4 (topBSub Q)) h.s1A_ne
  have hpd_s1 {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) (R : MvPolynomial NonTop4 K) :
      rename s1Collapse4 (pderiv v R) = pderiv v (rename s1Collapse4 R) := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p u ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul]
      by_cases hu : u = v
      · subst hu
        rw [(hcv u).mpr rfl, pderiv_X_self, map_add, map_mul, map_mul,
          rename_X, (hcv u).mpr rfl, map_one, ih]
      · have hne : s1Collapse4 u ≠ v := fun he ↦ hu ((hcv u).mp he)
        rw [pderiv_X_of_ne (Ne.symm hu), pderiv_X_of_ne hne.symm, mul_zero, zero_add,
          mul_zero, zero_add, map_mul, rename_X, ih]
  have hdeg_s1 {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
      (rename s1Collapse4 (topASub Q)).degreeOf v ≤ 1 ∧
        (rename s1Collapse4 (topBSub Q)).degreeOf v ≤ 1 := by
    have hcvv := (hcv v).mpr rfl
    refine ⟨?_, ?_⟩
    · have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub Q) v
        (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
      rw [hcvv] at h1; exact h1.trans (degreeOf_topASub_le_one hMA v)
    · have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topBSub Q) v
        (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
      rw [hcvv] at h1; exact h1.trans (degreeOf_topBSub_le_one hMA v)
  have hwron_fac {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
      rename s1Collapse4 (wronskianSub Q v) = -(hS ^ 2 * (α * pderiv v β - β * pderiv v α)) := by
    rw [wronskianSub, map_sub, map_mul, map_mul, hpd_s1 hcv, hpd_s1 hcv, hAeq, hBeq,
      Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]; ring
  have hnot_vars_of_wron0 {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v)
      (hw0 : rename s1Collapse4 (wronskianSub Q v) = 0) : v ∉ α.vars ∧ v ∉ β.vars := by
    rw [hwron_fac hcv, neg_eq_zero] at hw0
    have hsub := sub_eq_zero.mp ((mul_eq_zero.mp hw0).resolve_left (pow_ne_zero 2 hhS))
    have hαdeg : α.degreeOf v ≤ 1 :=
      (degreeOf_dvd_le h.s1A_ne ⟨hS, by rw [hAeq, mul_comm]⟩ v).trans (hdeg_s1 hcv).1
    have hβdeg : β.degreeOf v ≤ 1 := by
      by_cases hB0 : rename s1Collapse4 (topBSub Q) = 0
      · have hβ0 : β = 0 := (mul_eq_zero.mp (hBeq.symm.trans hB0)).resolve_left hhS
        rw [hβ0, degreeOf_zero]; exact Nat.zero_le 1
      · exact (degreeOf_dvd_le hB0 ⟨hS, by rw [hBeq, mul_comm]⟩ v).trans (hdeg_s1 hcv).2
    exact notMem_vars_of_coprime_wron_zero hα hcop hαdeg hβdeg hsub
  -- Step 1.3: `W_{y₂}|_{S₁^{(0)}} = 0`.
  have hWy2 : rename s1Collapse4 (wronskianSub Q (w3Sub 2)) = 0 := by
    by_contra hWy2_ne
    have h4alive :
        rename s1Collapse4 (wronskianSub Q (w1Sub 0)) ≠ 0 ∨
        rename s1Collapse4 (wronskianSub Q (w2Sub 0 2 (by decide))) ≠ 0 ∨
        rename s1Collapse4 (wronskianSub Q (w2Sub 0 3 (by decide))) ≠ 0 ∨
        rename s1Collapse4 (wronskianSub Q (w2Sub 0 1 (by decide))) ≠ 0 := by
      by_contra hall; push Not at hall
      obtain ⟨h0, h02, h03, h01⟩ := hall
      have hn0 := (hnot_vars_of_wron0 (by decide) h0).2
      have hn02 := (hnot_vars_of_wron0 (by decide) h02).2
      have hn03 := (hnot_vars_of_wron0 (by decide) h03).2
      have hn01 := (hnot_vars_of_wron0 (by decide) h01).2
      have hBs1_ne : rename s1Collapse4 (topBSub Q) ≠ 0 := fun hB0 ↦ hWy0 (by
        have hβ0 : β = 0 := (mul_eq_zero.mp (hBeq.symm.trans hB0)).resolve_left hhS
        rw [hwron_fac (by decide), hβ0]; simp)
      have hβ_sub : β.vars ⊆ (rename s1Collapse4 (topBSub Q)).vars := fun u hu ↦ by
        by_contra hnot; exact notMem_vars_of_dvd hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ hnot hu
      have htop_hS : rename topProfCollapse hS ≠ 0 := fun h0' ↦ h.wLowA_ne (by
        have hc : wLowCollapse = wLowCollapse ∘ topProfCollapse :=
          funext fun u ↦ (wLowCollapse_topProfCollapse u).symm
        have hc2 : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
          funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
        rw [hc2, ← rename_rename, hAeq, hc, ← rename_rename, map_mul, h0', zero_mul, map_zero])
      have htop_β : rename topProfCollapse β = 0 := by
        have h1 : rename topProfCollapse (rename s1Collapse4 (topBSub Q)) = 0 := by
          rw [rename_rename]
          have hc : topProfCollapse ∘ s1Collapse4 = topProfCollapse := funext topProfCollapse_s1Collapse4
          rw [hc]; exact h.topProfB_zero
        rw [hBeq, map_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left htop_hS
      have hinj_β : ∀ u ∈ β.vars, ∀ v ∈ β.vars, topProfCollapse u = topProfCollapse v → u = v := by
        intro u hu v hv heq
        have hu' : u ∈ (Set.range s1Collapse4) := by
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topBSub Q) (hβ_sub hu))
          exact ⟨x, hx⟩
        have hv' : v ∈ (Set.range s1Collapse4) := by
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topBSub Q) (hβ_sub hv))
          exact ⟨x, hx⟩
        obtain ⟨xu, hxu⟩ := hu'; obtain ⟨xv, hxv⟩ := hv'
        subst hxu; subst hxv
        exact s1_topProf_inj xu xv (fun e ↦ hn0 (e ▸ hu)) (fun e ↦ hn01 (e ▸ hu)) (fun e ↦ hn02 (e ▸ hu))
          (fun e ↦ hn03 (e ▸ hu)) (fun e ↦ hn0 (e ▸ hv)) (fun e ↦ hn01 (e ▸ hv))
          (fun e ↦ hn02 (e ▸ hv)) (fun e ↦ hn03 (e ▸ hv)) heq
      have hβ0 : β = 0 := by
        by_contra hβne
        let S := {u : NonTop4 // u ∈ β.vars}
        obtain ⟨β', hβ'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := β)
          (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
        have hinjS : Injective (fun u : S ↦ topProfCollapse u.1) := fun a b hab ↦
          Subtype.ext (hinj_β a.1 a.2 b.1 b.2 hab)
        rw [← hβ', rename_rename] at htop_β
        have hβ'0 : β' = 0 := rename_injective _ hinjS (htop_β.trans (map_zero _).symm)
        exact hβne (by rw [← hβ', hβ'0, map_zero])
      exact hBs1_ne (by rw [hBeq, hβ0, mul_zero])
    rcases h4alive with hW_u0 | hW_02 | hW_03 | hW_01
    · exact step12_13_kill_of_three_slots h hWy0 2 (by decide) bL0U2 bL0U2_comp
        (lowerA4_zero_ne_of_wLow_fac h bL0U2 ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
        (by decide) (by decide) (by decide) (by decide)
        3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (edgeY5 2 3 (by decide)) (edgeY5 2 4 (by decide)) (w1Init 0)
        (w3Sub 2) (w3Sub 2) (w1Sub 0)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hWy2_ne hWy2_ne hW_u0
    · exact step12_13_kill_of_three_slots h hWy0 2 (by decide) bL0U2 bL0U2_comp
        (lowerA4_zero_ne_of_wLow_fac h bL0U2 ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
        (by decide) (by decide) (by decide) (by decide)
        3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (edgeY5 2 3 (by decide)) (edgeY5 2 4 (by decide)) (w2Init 0 3 (by decide))
        (w3Sub 2) (w3Sub 2) (w2Sub 0 2 (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hWy2_ne hWy2_ne hW_02
    · exact step12_13_kill_of_three_slots h hWy0 2 (by decide) bL0U2 bL0U2_comp
        (lowerA4_zero_ne_of_wLow_fac h bL0U2 ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
        (by decide) (by decide) (by decide) (by decide)
        3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (edgeY5 2 3 (by decide)) (edgeY5 2 4 (by decide)) (w2Init 0 4 (by decide))
        (w3Sub 2) (w3Sub 2) (w2Sub 0 3 (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hWy2_ne hWy2_ne hW_03
    · exact step12_13_kill_of_three_slots h hWy0 3 (by decide) bL0U3 bL0U3_comp
        (lowerA4_zero_ne_of_wLow_fac h bL0U3 ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
        (by decide) (by decide) (by decide) (by decide)
        1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (edgeY5 1 3 (by decide)) (edgeY5 2 3 (by decide)) (w2Init 0 1 (by decide))
        (w3Sub 2) (w3Sub 2) (w2Sub 0 1 (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hWy2_ne hWy2_ne hW_01
  -- Step 1.4: `W_{y₁} = W_{y₂} = W_{y₃} = 0` on `S₁^{(0)}`!
  have hBs1_ne : rename s1Collapse4 (topBSub Q) ≠ 0 := fun hB0 ↦ hWy0 (by
    have hβ0 : β = 0 := (mul_eq_zero.mp (hBeq.symm.trans hB0)).resolve_left hhS
    rw [hwron_fac (by decide), hβ0]; simp)
  have hβ_ne : β ≠ 0 := fun h0 ↦ hBs1_ne (by rw [hBeq, h0, mul_zero])
  have hy0_hS : w3Sub 0 ∉ hS.vars := by
    intro hmem
    have hdeg1 := (hdeg_s1 (v := w3Sub 0) (by decide)).1
    have hdeg1B := (hdeg_s1 (v := w3Sub 0) (by decide)).2
    have hh1 : 1 ≤ hS.degreeOf (w3Sub 0) :=
      Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hmem)
    have hα0 : α.degreeOf (w3Sub 0) = 0 := by
      have := degreeOf_mul_eq hhS hα (n := w3Sub 0); rw [← hAeq] at this; omega
    have hβ0 : β.degreeOf (w3Sub 0) = 0 := by
      have := degreeOf_mul_eq hhS hβ_ne (n := w3Sub 0); rw [← hBeq] at this; omega
    have hαn : w3Sub 0 ∉ α.vars := fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm hα0
    have hβn : w3Sub 0 ∉ β.vars := fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm hβ0
    apply hWy0
    rw [hwron_fac (by decide), MvPolynomial.pderiv_eq_zero_of_notMem_vars hαn,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hβn]
    simp
  have hy1_ab := hnot_vars_of_wron0 (by decide) hWy1
  have hy2_ab := hnot_vars_of_wron0 (by decide) hWy2
  have hy3_ab := hnot_vars_of_wron0 (by decide) hWy3
  have hwLow_hS : rename wLowCollapse hS ≠ 0 := fun h0 ↦ h.wLowA_ne (by
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 := funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, hAeq, map_mul, h0, zero_mul])
  have hwLow_α : rename wLowCollapse α ≠ 0 := fun h0 ↦ h.wLowA_ne (by
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 := funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, hAeq, map_mul, h0, mul_zero])
  have hwLow_β : rename wLowCollapse β = 0 := by
    have h1 : rename wLowCollapse (hS * β) = 0 := by
      rw [← hBeq, rename_rename]
      have hc : wLowCollapse ∘ s1Collapse4 = wLowCollapse := funext wLowCollapse_comp_s1Collapse4
      rw [hc]; exact h.wLowB_zero
    rw [map_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hwLow_hS
  have hwLow_pd_β {v : NonTop4} (hv : Cube.weight v.1 = 2) (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
      rename wLowCollapse (pderiv v β) = 0 := by
    have h1 : rename wLowCollapse (pderiv v (hS * β)) = 0 := by
      rw [← hBeq, ← hpd_s1 hcv, rename_rename]
      have hc : wLowCollapse ∘ s1Collapse4 = wLowCollapse := funext wLowCollapse_comp_s1Collapse4
      rw [hc]; exact h.wLowB_pderiv v hv
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hwLow_β,
      zero_mul, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hwLow_hS
  -- Show `β` vanishes on both `{w₀₃ = w₀₂}` (via `U₁'` / `m1Collapse`) and `{w₀₂ = w₀₁}` (via `U₄'` / `m2Collapse`)!
  have hdiag_kill (r m0 : Fin 5) (hr : r ≠ 0) (φ : InitialVertex 4 → InitialVertex 4)
      (hφ_comp : ∀ w, φ w = φ (bL0Collapse w))
      (hφ_A0_ne : rename φ (lowerA4 (polyFn Q) 0) ≠ 0)
      (hφ_U_le2 : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) →
        φ ⟨Fin.insertNth r true u.1, hw⟩ = φ (upperInitMap r (s1Collapse4 u)))
      (hφ_U_inj : ∀ u v : NonTop4, Cube.weight u.1 ≤ 2 → Cube.weight v.1 ≤ 2 →
        s1Collapse4 u = u → s1Collapse4 v = v →
        φ (upperInitMap r u) = φ (upperInitMap r v) → u = v)
      (dmap : NonTop4 → NonTop4) (v_free : NonTop4)
      (hv_free_w2 : Cube.weight v_free.1 = 2)
      (hv_free_uncoll : ∀ y, s1Collapse4 y = v_free ↔ y = v_free)
      (hdmap_idem : ∀ u : NonTop4, dmap (dmap u) = dmap u)
      (hdmap_pres : ∀ u : NonTop4, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
        s1Collapse4 u = u →
        dmap u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 (dmap u) = dmap u)
      (hdmap_wLow : ∀ u, wLowCollapse (dmap u) = wLowCollapse u)
      (hdmap_vfree : ∀ y, dmap y = v_free ↔ y = v_free)
      (hφ_agree : ∀ m : Fin 5, m ≠ 0 → m ≠ r → ∀ u : NonTop4,
        u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
        φ (lowerInitSub m u) = φ (lowerInitSub m0 (dmap (s1Collapse4 u))))
      (hφ_facS_m : ∀ m : Fin 5, m ≠ 0 → rename φ (lowerA4 (polyFn Q) m) ≠ 0)
      (e_u0 e_e0 : InitialVertex 4)
      (subU0 subBoth : InitialVertex 4 → InitialVertex 4)
      (hsubU0_def : ∀ w, subU0 w = if w = e_u0 then φ (lowerInitSub m0 (w1Sub 1)) else w)
      (hsubBoth_def : ∀ w, subBoth w = if w = e_e0 then φ (lowerInitSub m0 (w2Sub 1 2 (by decide))) else subU0 w)
      (he_ne : e_e0 ≠ e_u0 ∧ e_e0 ≠ φ (lowerInitSub m0 (w1Sub 1)))
      (hnot_U : (∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) → φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e_u0) ∧
        (∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) → φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e_e0))
      (hφ_L_inj : ∀ u v : NonTop4,
        u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
        v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
        s1Collapse4 u = u → s1Collapse4 v = v → dmap u = u → dmap v = v →
        φ (lowerInitSub m0 u) = φ (lowerInitSub m0 v) → u = v)
      (hwt_subU0 : ∀ m : Fin 5, ∀ u : NonTop4,
        Cube.weight (subU0 (φ (lowerInitSub m u))).1 = Cube.weight u.1)
      (hsub_both_wLow : ∀ u : NonTop4,
        u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) → s1Collapse4 u = u → dmap u = u →
        u ≠ v_free →
        subBoth (φ (lowerInitSub m0 u)) =
        ![φ (lowerInitSub m0 bSub), φ (lowerInitSub m0 (w1Sub 1)),
          φ (lowerInitSub m0 (w2Sub 1 2 (by decide))),
          φ (lowerInitSub m0 (w3Sub 0))] (wLowCollapse u))
      (hwt_subBoth : ∀ u : NonTop4,
        Cube.weight (subBoth (φ (lowerInitSub m0 u))).1 = Cube.weight u.1) :
      rename dmap β = 0 := by
    classical
    have hα_sub : ∀ u ∈ α.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u := by
      intro u hu
      have h1 : u ∈ (rename s1Collapse4 (topASub Q)).vars := by
        by_contra hnot; exact notMem_vars_of_dvd h.s1A_ne ⟨hS, by rw [hAeq, mul_comm]⟩ hnot hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topASub Q) h1)
      refine ⟨?_, (show ∀ z : NonTop4, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) x⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e ↦ hy1_ab.1 (e ▸ hu), fun e ↦ hy2_ab.1 (e ▸ hu), fun e ↦ hy3_ab.1 (e ▸ hu)⟩
    have hβ_sub : ∀ u ∈ β.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u := by
      intro u hu
      have h1 : u ∈ (rename s1Collapse4 (topBSub Q)).vars := by
        by_contra hnot; exact notMem_vars_of_dvd hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ hnot hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topBSub Q) h1)
      refine ⟨?_, (show ∀ z : NonTop4, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) x⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e ↦ hy1_ab.2 (e ▸ hu), fun e ↦ hy2_ab.2 (e ▸ hu), fun e ↦ hy3_ab.2 (e ▸ hu)⟩
    -- On `φ`, for every `m ∉ {0, r}`, `lowerZ Q id (a ∘ φ) m = -eval (a ∘ φ ∘ L_{m0}) (rename dmap β) / eval (a ∘ φ ∘ L_{m0}) (rename dmap α)`!
    have hzm_common (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0)
        (m : Fin 5) (hm0 : m ≠ 0) (hmr : m ≠ r) :
        lowerZ Q id (a ∘ φ) m =
          -eval (a ∘ φ ∘ lowerInitSub m0) (rename dmap β) /
            eval (a ∘ φ ∘ lowerInitSub m0) (rename dmap α) := by
      rw [lowerZ_id_eq hMA]
      have hcomp_s1 : a ∘ φ ∘ lowerInitSub m = (a ∘ φ ∘ lowerInitSub m) ∘ s1Collapse4 := by
        funext u; dsimp only [Function.comp_apply]
        have hs1w3 : ∀ q : Fin 4, s1Collapse4 (w3Sub q) = w3Sub q := by decide
        have h2 : s1Collapse4 (s1Collapse4 u) = s1Collapse4 u :=
          (show ∀ z, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) u
        by_cases hw3 : u ∈ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
          rcases hw3 with rfl | rfl | rfl
          · rw [hs1w3 1]
          · rw [hs1w3 2]
          · rw [hs1w3 3]
        · rw [hφ_agree m hm0 hmr u hw3, hφ_agree m hm0 hmr (s1Collapse4 u) (by
            have : ∀ z : NonTop4, z ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
              s1Collapse4 z ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) := by decide
            exact this u hw3), h2]
      have hAs1_m : eval (a ∘ φ ∘ lowerInitSub m) (topASub Q) =
          eval (a ∘ φ ∘ lowerInitSub m) (hS * α) := by
        rw [← hAeq, eval_rename]; exact congrArg (fun f ↦ eval f (topASub Q)) hcomp_s1
      have hBs1_m : eval (a ∘ φ ∘ lowerInitSub m) (topBSub Q) =
          eval (a ∘ φ ∘ lowerInitSub m) (hS * β) := by
        rw [← hBeq, eval_rename]; exact congrArg (fun f ↦ eval f (topBSub Q)) hcomp_s1
      have hAm_ne : eval (a ∘ φ ∘ lowerInitSub m) (topASub Q) ≠ 0 := by
        have := haA m; rwa [lowerA4_eq_rename_topASub hMA, eval_rename] at this
      rw [hAs1_m, map_mul] at hAm_ne
      have hhS_m : eval (a ∘ φ ∘ lowerInitSub m) hS ≠ 0 := left_ne_zero_of_mul hAm_ne
      have hα_eq : eval (a ∘ φ ∘ lowerInitSub m) α =
          eval (a ∘ φ ∘ lowerInitSub m0) (rename dmap α) := by
        rw [eval_rename]
        refine eval_congr_vars fun u hu ↦ ?_
        obtain ⟨hn3, hs1⟩ := hα_sub u hu
        dsimp only [Function.comp_apply]
        rw [hφ_agree m hm0 hmr u hn3, hs1]
      have hβ_eq : eval (a ∘ φ ∘ lowerInitSub m) β =
          eval (a ∘ φ ∘ lowerInitSub m0) (rename dmap β) := by
        rw [eval_rename]
        refine eval_congr_vars fun u hu ↦ ?_
        obtain ⟨hn3, hs1⟩ := hβ_sub u hu
        dsimp only [Function.comp_apply]
        rw [hφ_agree m hm0 hmr u hn3, hs1]
      change -eval (a ∘ φ ∘ lowerInitSub m) (topBSub Q) / eval (a ∘ φ ∘ lowerInitSub m) (topASub Q) = _
      rw [hAs1_m, hBs1_m, map_mul, map_mul, hα_eq, hβ_eq]
      field_simp [hhS_m]
    -- On `U_r'`, `hS(U_r'^{\le 2}; 0, z, z, z) = 0` where `z = -β₁ / α₁`!
    have hα0_or_β0 : evalZeroVar (w3Sub 0) α ≠ 0 ∨ evalZeroVar (w3Sub 0) β ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hdα : X (w3Sub 0) ∣ α := by
        have hdeg : α.degreeOf (w3Sub 0) ≤ 1 :=
          (degreeOf_dvd_le h.s1A_ne ⟨hS, by rw [hAeq, mul_comm]⟩ _).trans (hdeg_s1 (by decide)).1
        exact ⟨pderiv (w3Sub 0) α, by have := eq_X_mul_pderiv_add_evalZeroVar hdeg; rwa [hboth.1, add_zero] at this⟩
      have hdβ : X (w3Sub 0) ∣ β := by
        have hdeg : β.degreeOf (w3Sub 0) ≤ 1 :=
          (degreeOf_dvd_le hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ _).trans (hdeg_s1 (by decide)).2
        exact ⟨pderiv (w3Sub 0) β, by have := eq_X_mul_pderiv_add_evalZeroVar hdeg; rwa [hboth.2, add_zero] at this⟩
      have hu := hcop (X (w3Sub 0)) hdα hdβ
      have hc := eq_C_of_isUnit hu
      have hcoeff := congrArg (fun p : MvPolynomial NonTop4 K ↦ p.coeff (Finsupp.single (w3Sub 0) 1)) hc
      rw [MvPolynomial.coeff_X, MvPolynomial.coeff_C, ite_eq_left rfl,
        ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm] at hcoeff
      exact one_ne_zero hcoeff
    obtain ⟨hUA, hUB⟩ := step11_bL0_clearedUpper_eq_zero h hWy0 r hr
    have hB0_phi : rename φ (lowerB4 (polyFn Q) 0) = 0 := by
      have hc : φ = φ ∘ bL0Collapse := funext hφ_comp
      rw [hc, ← rename_rename, bL0_lower0_B_eq_zero h, map_zero]
    have hA_phi_all : ∀ m : Fin 5, rename φ (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦ by
      by_cases hm : m = 0
      · subst hm; exact hφ_A0_ne
      · exact hφ_facS_m m hm
    let w3Diag (u : NonTop4) : NonTop4 :=
      if u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 then w3Sub 0 else u
    have hwLow_hS_diag : rename wLowCollapse (rename w3Diag hS) ≠ 0 := by
      rw [rename_rename]
      have hc : wLowCollapse ∘ w3Diag = wLowCollapse := by funext u; revert u; decide
      rw [hc]; exact hwLow_hS
    let α₁ := rename dmap α
    let β₁ := rename dmap β
    have hα₁_ne : rename wLowCollapse α₁ ≠ 0 := by
      rw [rename_rename]
      have hc : wLowCollapse ∘ dmap = wLowCollapse := funext hdmap_wLow
      rw [hc]; exact hwLow_α
    have hH_all_ne : (∏ m : Fin 5, rename φ (lowerA4 (polyFn Q) m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_phi_all m
    let R_ab : MvPolynomial NonTop4 K := if evalZeroVar (w3Sub 0) α ≠ 0 then evalZeroVar (w3Sub 0) α else evalZeroVar (w3Sub 0) β
    have hRab_ne : R_ab ≠ 0 := by dsimp only [R_ab]; split_ifs with h1 <;> [exact h1; exact hα0_or_β0.resolve_left h1]
    have hRab_vars : ∀ u ∈ R_ab.vars, Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u := by
      intro u hu
      have hne0 : u ≠ w3Sub 0 := by
        dsimp only [R_ab] at hu; split_ifs at hu with h1
        · exact fun e ↦ notMem_vars_evalZeroVar (w3Sub 0) α (e ▸ hu)
        · exact fun e ↦ notMem_vars_evalZeroVar (w3Sub 0) β (e ▸ hu)
      have hmem : u ∈ α.vars ∨ u ∈ β.vars := by
        dsimp only [R_ab] at hu; split_ifs at hu with h1
        · left; exact mem_vars_iff_degreeOf_ne_zero.mpr (fun h0 ↦
            mem_vars_iff_degreeOf_ne_zero.mp hu (Nat.eq_zero_of_le_zero ((degreeOf_evalZeroVar_le _ _ _).trans (le_of_eq h0))))
        · right; exact mem_vars_iff_degreeOf_ne_zero.mpr (fun h0 ↦
            mem_vars_iff_degreeOf_ne_zero.mp hu (Nat.eq_zero_of_le_zero ((degreeOf_evalZeroVar_le _ _ _).trans (le_of_eq h0))))
      have hn3_s1 : u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ s1Collapse4 u = u :=
        hmem.elim (hα_sub u) (hβ_sub u)
      refine ⟨?_, hn3_s1.2⟩
      have hcl : ∀ v : NonTop4, v ≠ w3Sub 0 → v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
          Cube.weight v.1 ≤ 2 := by decide
      exact hcl u hne0 hn3_s1.1
    have hhS_diag_ne : rename w3Diag hS ≠ 0 := fun h0 ↦ hwLow_hS_diag (by rw [h0, map_zero])
    obtain ⟨G_hS, hGhS_ne, hGhS_not0, hGhS_sub, hGhS_slice⟩ :=
      exists_slice_guard_ne_zero (w3Sub 0) hhS_diag_ne
    have hGhS_vars : ∀ u ∈ G_hS.vars, Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u := by
      intro u hu
      have hu1 := hGhS_sub hu
      obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp (vars_rename w3Diag hS hu1)
      have hne0 : u ≠ w3Sub 0 := fun e ↦ hGhS_not0 (e ▸ hu)
      have hx_not123 : ¬ (x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3) := fun h123 ↦
        hne0 (by rw [← hxu]; simp [w3Diag, h123])
      have hxu_eq : x = u := by rw [← hxu]; simp [w3Diag, hx_not123]
      subst hxu_eq
      have hx_s1 : x ∈ (rename s1Collapse4 (topASub Q)).vars := by
        by_contra hnot; exact notMem_vars_of_dvd h.s1A_ne ⟨α, hAeq⟩ hnot hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 (topASub Q) hx_s1)
      refine ⟨?_, (show ∀ z : NonTop4, s1Collapse4 (s1Collapse4 z) = s1Collapse4 z by decide) y⟩
      have hcl : ∀ v : NonTop4, v ≠ w3Sub 0 → ¬ (v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3) →
          Cube.weight v.1 ≤ 2 := by decide
      exact hcl (s1Collapse4 y) hne0 hx_not123
    have hGR_ne : G_hS * R_ab ≠ 0 := mul_ne_zero hGhS_ne hRab_ne
    have hGR_vars : ∀ u ∈ (G_hS * R_ab).vars, Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u := fun u hu ↦
      (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hu)).elim (hGhS_vars u) (hRab_vars u)
    let G_U : MvPolynomial (InitialVertex 4) K := rename (φ ∘ upperInitMap r) (G_hS * R_ab)
    have hGU_ne : G_U ≠ 0 := by
      intro h0; apply hGR_ne
      let S := {u : NonTop4 // u ∈ (G_hS * R_ab).vars}
      obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective
        (p := G_hS * R_ab) (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
      have hinjS : Injective (fun u : S ↦ φ (upperInitMap r u.1)) := fun a b hab ↦
        Subtype.ext (hφ_U_inj a.1 b.1 (hGR_vars a.1 a.2).1 (hGR_vars b.1 b.2).1
          (hGR_vars a.1 a.2).2 (hGR_vars b.1 b.2).2 hab)
      dsimp only [G_U] at h0
      rw [← hP', rename_rename] at h0
      have hP'0 : P' = 0 := rename_injective _ hinjS (h0.trans (map_zero _).symm)
      rw [← hP', hP'0, map_zero]
    have hGU_not_ue : e_u0 ∉ G_U.vars ∧ e_e0 ∉ G_U.vars := by
      constructor <;> intro hmem <;>
      · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
        have hw := upperInitMap_weight_lt4 r u (hGR_vars u hu).1
        dsimp only [Function.comp_apply, upperInitMap] at heq
        rw [dite_eq_left hw] at heq
        first | exact hnot_U.1 u hw heq | exact hnot_U.2 u hw heq
    let H_tot : MvPolynomial (InitialVertex 4) K := G_U * ∏ m : Fin 5, rename φ (lowerA4 (polyFn Q) m)
    have hHtot_ne : H_tot ≠ 0 := mul_ne_zero hGU_ne hH_all_ne
    have hroot_on_H (a : InitialData 4 K) (ha : eval a H_tot ≠ 0) :
        let z := -eval (a ∘ φ ∘ lowerInitSub m0) β₁ / eval (a ∘ φ ∘ lowerInitSub m0) α₁
        (polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS)).eval z = 0 ∧
        polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS) ≠ 0 := by
      dsimp only [H_tot] at ha
      rw [map_mul, map_prod] at ha
      have haGU : eval a G_U ≠ 0 := left_ne_zero_of_mul ha
      have haA : ∀ m : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦ by
        have h1 := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        rwa [eval_rename] at h1
      have hGR_up : eval (upperProf Q (a ∘ φ) r) (G_hS * R_ab) = eval a G_U := by
        dsimp only [G_U]; rw [eval_rename]
        refine eval_congr_vars fun u hu ↦ ?_
        have hw := upperInitMap_weight_lt4 r u (hGR_vars u hu).1
        dsimp only [Function.comp_apply, upperInitMap]
        rw [dite_eq_left hw, upperProf_of_lt Q (a ∘ φ) r u hw]; rfl
      rw [← hGR_up, map_mul] at haGU
      have hp_ne : polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS) ≠ 0 :=
        hGhS_slice _ (left_ne_zero_of_mul haGU)
      refine ⟨?_, hp_ne⟩
      have hRab_ne_ev : eval (upperProf Q (a ∘ φ) r) R_ab ≠ 0 := right_ne_zero_of_mul haGU
      have hA_up0 : eval (upperProf Q (a ∘ φ) r) (topASub Q) = 0 := by
        have h0 := congrArg (MvPolynomial.eval a) (by
          have hc : φ = φ ∘ bL0Collapse := funext hφ_comp
          rw [show rename φ (clearedUpperEval Q r (topASub Q)) = 0 by
            rw [hc, ← rename_rename, hUA, map_zero]] :
            rename φ (clearedUpperEval Q r (topASub Q)) = 0)
        rw [map_zero, eval_rename, eval_clearedUpperEval r (degreeOf_topASub_le_one hMA) (a ∘ φ)
          (fun m _ ↦ haA m)] at h0
        exact (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
      have hB_up0 : eval (upperProf Q (a ∘ φ) r) (topBSub Q) = 0 := by
        have h0 := congrArg (MvPolynomial.eval a) (by
          have hc : φ = φ ∘ bL0Collapse := funext hφ_comp
          rw [show rename φ (clearedUpperEval Q r (topBSub Q)) = 0 by
            rw [hc, ← rename_rename, hUB, map_zero]] :
            rename φ (clearedUpperEval Q r (topBSub Q)) = 0)
        rw [map_zero, eval_rename, eval_clearedUpperEval r (degreeOf_topBSub_le_one hMA) (a ∘ φ)
          (fun m _ ↦ haA m)] at h0
        exact (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m)
      have hup_s1 : upperProf Q (a ∘ φ) r ∘ s1Collapse4 = upperProf Q (a ∘ φ) r := by
        funext u; dsimp only [Function.comp_apply]
        by_cases hle : Cube.weight u.1 ≤ 2
        · have hw1 := upperInitMap_weight_lt4 r u hle
          have hw2 := upperInitMap_weight_lt4 r (s1Collapse4 u)
            ((show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 → Cube.weight (s1Collapse4 v).1 ≤ 2 by decide) u hle)
          rw [upperProf_of_lt _ _ _ _ hw1, upperProf_of_lt _ _ _ _ hw2]
          dsimp only [Function.comp_apply]
          rw [hφ_U_le2 u hw1]; unfold upperInitMap; rw [dite_eq_left hw2]
        · have h3 : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 := by revert u hle; decide
          have hs1w3 : ∀ q : Fin 4, s1Collapse4 (w3Sub q) = w3Sub q := by decide
          rcases h3 with rfl | rfl | rfl | rfl <;> rw [hs1w3]
      have hA_fac : eval (upperProf Q (a ∘ φ) r) hS * eval (upperProf Q (a ∘ φ) r) α = 0 := by
        rw [← map_mul, ← hAeq, eval_rename, hup_s1]; exact hA_up0
      have hB_fac : eval (upperProf Q (a ∘ φ) r) hS * eval (upperProf Q (a ∘ φ) r) β = 0 := by
        rw [← map_mul, ← hBeq, eval_rename, hup_s1]; exact hB_up0
      have hz0_up : upperProf Q (a ∘ φ) r (w3Sub 0) = 0 := by
        rw [← upSlot_zero_eq_w3Sub_0 r hr, upperProf_upSlot Q (a ∘ φ) hr.symm]
        unfold lowerZ; simp only [Function.comp_id]
        have hb0 := congrArg (MvPolynomial.eval a) hB0_phi
        rw [map_zero, eval_rename] at hb0; rw [hb0, neg_zero, zero_div]
      have hupd0_self : update (upperProf Q (a ∘ φ) r) (w3Sub 0) 0 = upperProf Q (a ∘ φ) r := by
        rw [← hz0_up, update_eq_self]
      have hhS_up0 : eval (upperProf Q (a ∘ φ) r) hS = 0 := by
        dsimp only [R_ab] at hRab_ne_ev
        split_ifs at hRab_ne_ev with h1
        · rw [eval_evalZeroVar, hupd0_self] at hRab_ne_ev
          exact (mul_eq_zero.mp hA_fac).resolve_right hRab_ne_ev
        · rw [eval_evalZeroVar, hupd0_self] at hRab_ne_ev
          exact (mul_eq_zero.mp hB_fac).resolve_right hRab_ne_ev
      rw [eval_polyInVar, eval_rename]
      have hdiag_eq : update (upperProf Q (a ∘ φ) r) (w3Sub 0)
            (-eval (a ∘ φ ∘ lowerInitSub m0) β₁ / eval (a ∘ φ ∘ lowerInitSub m0) α₁) ∘ w3Diag =
          update (upperProf Q (a ∘ φ) r) (w3Sub 0)
            (-eval (a ∘ φ ∘ lowerInitSub m0) β₁ / eval (a ∘ φ ∘ lowerInitSub m0) α₁) := by
        funext u; dsimp only [Function.comp_apply, w3Diag]
        split_ifs with h123
        · rw [update_self]
          have hne0 : u ≠ w3Sub 0 := by rcases h123 with rfl | rfl | rfl <;> decide
          rw [update_of_ne hne0]
          have hnot_lt : ¬ Cube.weight (Fin.insertNth r true u.1) < 4 := by
            rcases h123 with rfl | rfl | rfl
            · exact (show ∀ r' : Fin 5, ¬ Cube.weight (Fin.insertNth r' true (w3Sub 1).1) < 4 by decide) r
            · exact (show ∀ r' : Fin 5, ¬ Cube.weight (Fin.insertNth r' true (w3Sub 2).1) < 4 by decide) r
            · exact (show ∀ r' : Fin 5, ¬ Cube.weight (Fin.insertNth r' true (w3Sub 3).1) < 4 by decide) r
          obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hnot_lt
          have hm0' : missCoord (Fin.insertNth r true u.1) ≠ 0 := fun h0 ↦
            hne0 (heq.trans (by rw [h0, upSlot_zero_eq_w3Sub_0 r hr]))
          rw [heq, upperProf_upSlot Q (a ∘ φ) hne, hzm_common a haA _ hm0' hne]
        · rfl
      rw [hdiag_eq, eval_update_of_notMem hy0_hS]
      exact hhS_up0
    have hp_indep (e : InitialVertex 4) (he : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) →
        φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e) (a : InitialData 4 K) (t : K) :
        polyInVar (w3Sub 0) (upperProf Q (update a e t ∘ φ) r) (rename w3Diag hS) =
          polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS) := by
      refine Polynomial.funext fun z ↦ ?_
      rw [eval_polyInVar, eval_polyInVar]
      refine eval_congr_vars fun u hu ↦ ?_
      by_cases hu0 : u = w3Sub 0
      · subst hu0; simp
      · rw [update_of_ne hu0, update_of_ne hu0]
        obtain ⟨x, _, hxu⟩ := Finset.mem_image.mp (vars_rename w3Diag hS hu)
        have hx123 : ¬ (x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3) := fun h123 ↦
          hu0 (by rw [← hxu]; simp [w3Diag, h123])
        have hxu_eq : x = u := by rw [← hxu]; simp [w3Diag, hx123]
        subst hxu_eq
        have hle : Cube.weight x.1 ≤ 2 := by
          have hcl : ∀ v : NonTop4, v ≠ w3Sub 0 → ¬ (v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3) →
              Cube.weight v.1 ≤ 2 := by decide
          exact hcl x hu0 hx123
        have hw := upperInitMap_weight_lt4 r x hle
        rw [upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
        exact update_of_ne (he x hw) t a
    let α₁_L : MvPolynomial (InitialVertex 4) K := rename (φ ∘ lowerInitSub m0) α₁
    let β₁_L : MvPolynomial (InitialVertex 4) K := rename (φ ∘ lowerInitSub m0) β₁
    let x1_init : InitialVertex 4 := φ (lowerInitSub m0 (w1Sub 1))
    let x2_init : InitialVertex 4 := φ (lowerInitSub m0 (w2Sub 1 2 (by decide)))
    have hHtot_subU0_ne : rename subU0 H_tot ≠ 0 := by
      rw [map_mul, map_prod]
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_)
      · have heq : rename subU0 G_U = G_U := by
          refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
            (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ ?_)
          rw [map_sub, eval_rename]
          have hc : eval (a ∘ subU0) G_U = eval a G_U :=
            eval_congr_vars fun w hw ↦ by
              have hne : w ≠ e_u0 := fun h ↦ hGU_not_ue.1 (h ▸ hw)
              dsimp only [Function.comp_apply]; rw [hsubU0_def, if_neg hne]
          rw [hc, sub_self]
        rw [heq]; exact hGU_ne
      · intro h0; apply h.wLowA_ne
        rw [rename_lowerA4_eq hMA, rename_rename] at h0
        have hfac : ∀ u : NonTop4, (⟨Cube.weight (subU0 (φ (lowerInitSub m u))).1, by
            have := (subU0 (φ (lowerInitSub m u))).2; omega⟩ : Fin 4) = wLowCollapse u := fun u ↦ by
          apply Fin.ext; exact hwt_subU0 m u
        have hc : wLowCollapse = (fun w : InitialVertex 4 ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩) ∘
            (subU0 ∘ (φ ∘ lowerInitSub m)) := funext fun u ↦ (hfac u).symm
        rw [hc, ← rename_rename, h0, map_zero]
    have hβ₁_vars : ∀ u ∈ β₁.vars, u ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧
        s1Collapse4 u = u ∧ dmap u = u := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (vars_rename dmap β hu)
      obtain ⟨hn3, hs1⟩ := hβ_sub x hx
      obtain ⟨hn3', hs1'⟩ := hdmap_pres x hn3 hs1
      exact ⟨hn3', hs1', hdmap_idem x⟩
    have hdeg_β₁ : β₁.degreeOf v_free ≤ 1 := by
      have h1 := degreeOf_rename_le_of_unique_preimage dmap β v_free
        (fun x hx ↦ (hdmap_vfree x).mp (hx.trans ((hdmap_vfree v_free).mpr rfl)))
      rw [(hdmap_vfree v_free).mpr rfl] at h1
      exact h1.trans ((degreeOf_dvd_le hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ v_free).trans (hdeg_s1 hv_free_uncoll).2)
    have hwLow_β₁ : rename wLowCollapse β₁ = 0 := by
      rw [rename_rename]; have hc : wLowCollapse ∘ dmap = wLowCollapse := funext hdmap_wLow
      rw [hc]; exact hwLow_β
    have hwLow_pd_β₁ : rename wLowCollapse (pderiv v_free β₁) = 0 := by
      rw [pderiv_rename_of_unique_preimage dmap v_free hdmap_vfree β, rename_rename]
      have hc : wLowCollapse ∘ dmap = wLowCollapse := funext hdmap_wLow
      rw [hc]; exact hwLow_pd_β hv_free_w2 hv_free_uncoll
    have hβ₁_subBoth : rename subBoth β₁_L = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ ?_
      dsimp only [β₁_L]; rw [eval_rename, eval_rename]
      let g0 : NonTop4 → K := wLowNonTop (a (φ (lowerInitSub m0 bSub)))
        (a (φ (lowerInitSub m0 (w1Sub 1)))) (a (φ (lowerInitSub m0 (w2Sub 1 2 (by decide)))))
        (a (φ (lowerInitSub m0 (w3Sub 0))))
      have harg : eval ((a ∘ subBoth) ∘ φ ∘ lowerInitSub m0) β₁ =
          eval (update g0 v_free (a (subBoth (φ (lowerInitSub m0 v_free))))) β₁ := by
        refine eval_congr_vars fun u hu ↦ ?_
        obtain ⟨hn3, hs1, hd⟩ := hβ₁_vars u hu
        by_cases huv : u = v_free
        · subst huv; simp
        · rw [update_of_ne huv]; dsimp only [Function.comp_apply]
          rw [hsub_both_wLow u hn3 hs1 hd huv]
          dsimp only [g0, wLowNonTop]; generalize wLowCollapse u = i; fin_cases i <;> rfl
      rw [harg, eval_update_linear hdeg_β₁]
      have h0 := congrArg (MvPolynomial.eval ![a (φ (lowerInitSub m0 bSub)),
        a (φ (lowerInitSub m0 (w1Sub 1))), a (φ (lowerInitSub m0 (w2Sub 1 2 (by decide)))),
        a (φ (lowerInitSub m0 (w3Sub 0)))]) hwLow_β₁
      have h1 := congrArg (MvPolynomial.eval ![a (φ (lowerInitSub m0 bSub)),
        a (φ (lowerInitSub m0 (w1Sub 1))), a (φ (lowerInitSub m0 (w2Sub 1 2 (by decide)))),
        a (φ (lowerInitSub m0 (w3Sub 0)))]) hwLow_pd_β₁
      rw [eval_rename_wLowCollapse, map_zero] at h0 h1
      have h0' := eval_update_linear hdeg_β₁ g0 (g0 v_free)
      rw [update_eq_self] at h0'
      have hev0 : eval g0 (evalZeroVar v_free β₁) = 0 := by
        change eval g0 β₁ = 0 at h0; change eval g0 (pderiv v_free β₁) = 0 at h1
        linear_combination h0 - h0' - g0 v_free * h1
      change eval g0 (pderiv v_free β₁) = 0 at h1
      rw [hev0, h1, mul_zero, add_zero]
    have hα₁_subBoth_ne : rename subBoth α₁_L ≠ 0 := by
      intro h0; apply hα₁_ne
      dsimp only [α₁_L] at h0; rw [rename_rename] at h0
      have hfac : ∀ u : NonTop4, (⟨Cube.weight (subBoth (φ (lowerInitSub m0 u))).1, by
          have := (subBoth (φ (lowerInitSub m0 u))).2; omega⟩ : Fin 4) = wLowCollapse u := fun u ↦ by
        apply Fin.ext; exact hwt_subBoth u
      have hc : wLowCollapse = (fun w : InitialVertex 4 ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩) ∘
          (subBoth ∘ (φ ∘ lowerInitSub m0)) := funext fun u ↦ (hfac u).symm
      rw [hc, ← rename_rename, h0, map_zero]
    have hsubBoth_comp : subBoth = (fun w ↦ if w = e_e0 then x2_init else w) ∘ subU0 := by
      funext w; dsimp only [Function.comp_apply, x2_init]
      rw [hsubBoth_def w, hsubU0_def w]
      by_cases h1 : w = e_e0
      · subst h1; simp [he_ne.1]
      · by_cases h2 : w = e_u0
        · subst h2; simp [h1, he_ne.2.symm]
        · simp [h1, h2]
    have hα₁_subU0_ne : rename subU0 α₁_L ≠ 0 := by
      intro h0; apply hα₁_subBoth_ne
      rw [hsubBoth_comp, ← rename_rename, h0, map_zero]
    have hupd_subU0 (a : InitialData 4 K) (t : K) :
        update a e_e0 t ∘ subU0 = update (a ∘ subU0) e_e0 t := by
      funext w; dsimp only [Function.comp_apply]
      by_cases h1 : w = e_e0
      · subst h1; simp [hsubU0_def, he_ne.1]
      · by_cases h2 : w = e_u0
        · subst h2; simp [hsubU0_def, h1, he_ne.2.symm]
        · simp [hsubU0_def, h1, h2]
    have hupd_subBoth (a : InitialData 4 K) :
        update a e_e0 (a x2_init) ∘ subU0 = a ∘ subBoth := by
      funext w; dsimp only [Function.comp_apply, x2_init]
      rw [hsubBoth_def w, hsubU0_def w]
      by_cases h1 : w = e_e0
      · subst h1; simp [he_ne.1]
      · by_cases h2 : w = e_u0
        · subst h2; simp [h1, he_ne.2.symm]
        · simp [h1, h2]
    -- Step A: `rename subU0 β₁_L = 0` via `const_ratio_or_eval_zero_of_rat_sweep` in `e_e0`!
    have hβ₁_subU0 : rename subU0 β₁_L = 0 := by
      obtain ⟨G_e0, hGe0_ne, _, _, hGe0_slice⟩ := exists_slice_guard_ne_zero e_e0 hHtot_subU0_ne
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero hGe0_ne hα₁_subBoth_ne) fun a ha ↦ ?_
      rw [map_mul] at ha
      have hq_ne : polyInVar e_e0 a (rename subU0 H_tot) ≠ 0 := hGe0_slice a (left_ne_zero_of_mul ha)
      have hα_b_ne : eval a (rename subBoth α₁_L) ≠ 0 := right_ne_zero_of_mul ha
      have hden_ne : polyInVar e_e0 a (rename subU0 α₁_L) ≠ 0 := fun h0 ↦ hα_b_ne (by
        have he := congrArg (fun p : Polynomial K ↦ p.eval (a x2_init)) h0
        rw [Polynomial.eval_zero, eval_polyInVar, eval_rename, hupd_subBoth, ← eval_rename] at he
        exact he)
      obtain ⟨t₀, ht₀⟩ : ∃ t₀ : K, (polyInVar e_e0 a (rename subU0 H_tot)).eval t₀ ≠ 0 := by
        obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset (polyInVar e_e0 a (rename subU0 H_tot)).roots.toFinset
        exact ⟨t₀, fun h0 ↦ ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))⟩
      have hp_ne : polyInVar (w3Sub 0) (upperProf Q (a ∘ subU0 ∘ φ) r) (rename w3Diag hS) ≠ 0 := by
        rw [eval_polyInVar, eval_rename, hupd_subU0] at ht₀
        have hp0 := (hroot_on_H (update (a ∘ subU0) e_e0 t₀) ht₀).2
        rwa [hp_indep e_e0 hnot_U.2 (a ∘ subU0) t₀] at hp0
      have hrat := const_ratio_or_eval_zero_of_rat_sweep
        (polyInVar (w3Sub 0) (upperProf Q (a ∘ subU0 ∘ φ) r) (rename w3Diag hS))
        (-polyInVar e_e0 a (rename subU0 β₁_L)) (polyInVar e_e0 a (rename subU0 α₁_L))
        (polyInVar e_e0 a (rename subU0 H_tot)) hden_ne hq_ne fun t _ hqt ↦ by
          rw [eval_polyInVar, eval_rename, hupd_subU0] at hqt
          have hrt := (hroot_on_H (update (a ∘ subU0) e_e0 t) hqt).1
          rw [hp_indep e_e0 hnot_U.2 (a ∘ subU0) t] at hrt
          have hnum : (-polyInVar e_e0 a (rename subU0 β₁_L)).eval t =
              -eval (update (a ∘ subU0) e_e0 t ∘ φ ∘ lowerInitSub m0) β₁ := by
            dsimp only [β₁_L]; rw [Polynomial.eval_neg, eval_polyInVar, eval_rename, hupd_subU0, eval_rename]
          have hden' : (polyInVar e_e0 a (rename subU0 α₁_L)).eval t =
              eval (update (a ∘ subU0) e_e0 t ∘ φ ∘ lowerInitSub m0) α₁ := by
            dsimp only [α₁_L]; rw [eval_polyInVar, eval_rename, hupd_subU0, eval_rename]
          rw [hnum, hden']; exact hrt
      obtain ⟨c, hc⟩ := hrat.resolve_left hp_ne
      have hc0 : c = 0 := by
        have he := congrArg (fun p : Polynomial K ↦ p.eval (a x2_init)) hc
        simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, eval_polyInVar,
          eval_rename, hupd_subBoth] at he
        have hβ0 : eval (a ∘ subBoth) β₁_L = 0 := by rw [← eval_rename, hβ₁_subBoth, map_zero]
        have hαne : eval (a ∘ subBoth) α₁_L ≠ 0 := by rwa [← eval_rename]
        rw [hβ0, neg_zero] at he
        exact (mul_eq_zero.mp he.symm).resolve_right hαne
      have he_self := congrArg (fun p : Polynomial K ↦ p.eval (a e_e0)) hc
      rw [hc0, map_zero, zero_mul, Polynomial.eval_zero, Polynomial.eval_neg, eval_polyInVar,
        update_eq_self, neg_eq_zero] at he_self
      exact he_self
    -- Step B: `β₁_L = 0` via `const_ratio_or_eval_zero_of_rat_sweep` in `e_u0`!
    have hβ₁_L_zero : β₁_L = 0 := by
      obtain ⟨G_u0, hGu0_ne, _, _, hGu0_slice⟩ := exists_slice_guard_ne_zero e_u0 hHtot_ne
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero hGu0_ne hα₁_subU0_ne) fun a ha ↦ ?_
      rw [map_mul] at ha
      have hq_ne : polyInVar e_u0 a H_tot ≠ 0 := hGu0_slice a (left_ne_zero_of_mul ha)
      have hα_u_ne : eval a (rename subU0 α₁_L) ≠ 0 := right_ne_zero_of_mul ha
      have harg_u0 : update a e_u0 (a x1_init) = a ∘ subU0 := by
        funext w; dsimp only [Function.comp_apply, x1_init]; rw [hsubU0_def w]
        by_cases h1 : w = e_u0 <;> simp [h1]
      have hden_ne : polyInVar e_u0 a α₁_L ≠ 0 := fun h0 ↦ hα_u_ne (by
        have he := congrArg (fun p : Polynomial K ↦ p.eval (a x1_init)) h0
        rw [Polynomial.eval_zero, eval_polyInVar, harg_u0, ← eval_rename] at he
        exact he)
      obtain ⟨t₀, ht₀⟩ : ∃ t₀ : K, (polyInVar e_u0 a H_tot).eval t₀ ≠ 0 := by
        obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset (polyInVar e_u0 a H_tot).roots.toFinset
        exact ⟨t₀, fun h0 ↦ ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))⟩
      have hp_ne : polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS) ≠ 0 := by
        rw [eval_polyInVar] at ht₀
        have hp0 := (hroot_on_H (update a e_u0 t₀) ht₀).2
        rwa [hp_indep e_u0 hnot_U.1 a t₀] at hp0
      have hrat := const_ratio_or_eval_zero_of_rat_sweep
        (polyInVar (w3Sub 0) (upperProf Q (a ∘ φ) r) (rename w3Diag hS))
        (-polyInVar e_u0 a β₁_L) (polyInVar e_u0 a α₁_L)
        (polyInVar e_u0 a H_tot) hden_ne hq_ne fun t _ hqt ↦ by
          rw [eval_polyInVar] at hqt
          have hrt := (hroot_on_H (update a e_u0 t) hqt).1
          rw [hp_indep e_u0 hnot_U.1 a t] at hrt
          have hnum : (-polyInVar e_u0 a β₁_L).eval t =
              -eval (update a e_u0 t ∘ φ ∘ lowerInitSub m0) β₁ := by
            dsimp only [β₁_L]; rw [Polynomial.eval_neg, eval_polyInVar, eval_rename]
          have hden' : (polyInVar e_u0 a α₁_L).eval t =
              eval (update a e_u0 t ∘ φ ∘ lowerInitSub m0) α₁ := by
            dsimp only [α₁_L]; rw [eval_polyInVar, eval_rename]
          rw [hnum, hden']; exact hrt
      obtain ⟨c, hc⟩ := hrat.resolve_left hp_ne
      have hc0 : c = 0 := by
        have he := congrArg (fun p : Polynomial K ↦ p.eval (a x1_init)) hc
        rw [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, eval_polyInVar, eval_polyInVar,
          harg_u0, ← eval_rename, ← eval_rename, hβ₁_subU0, map_zero, neg_zero] at he
        exact (mul_eq_zero.mp he.symm).resolve_right hα_u_ne
      have he_self := congrArg (fun p : Polynomial K ↦ p.eval (a e_u0)) hc
      rw [hc0, map_zero, zero_mul, Polynomial.eval_zero, Polynomial.eval_neg, eval_polyInVar,
        update_eq_self, neg_eq_zero] at he_self
      exact he_self
    by_contra hβ₁_ne
    let S := {u : NonTop4 // u ∈ β₁.vars}
    obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := β₁)
      (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinjS : Injective (fun u : S ↦ φ (lowerInitSub m0 u.1)) := fun a b hab ↦
      Subtype.ext (hφ_L_inj a.1 b.1 (hβ₁_vars a.1 a.2).1 (hβ₁_vars b.1 b.2).1
        (hβ₁_vars a.1 a.2).2.1 (hβ₁_vars b.1 b.2).2.1 (hβ₁_vars a.1 a.2).2.2 (hβ₁_vars b.1 b.2).2.2 hab)
    dsimp only [β₁_L] at hβ₁_L_zero
    rw [← hP', rename_rename] at hβ₁_L_zero
    have hP'0 : P' = 0 := rename_injective _ hinjS (hβ₁_L_zero.trans (map_zero _).symm)
    exact hβ₁_ne (by dsimp only [β₁] at hP'; rw [← hP', hP'0, map_zero])
  -- Apply `hdiag_kill` to Move 1 (`U₁'`, `m1Collapse`) and Move 2 (`U₄'`, `m2Collapse`)!
  have hβ_diag23 : rename (update id (w2Sub 0 3 (by decide)) (w2Sub 0 2 (by decide))) β = 0 := by
    rw [← dmap1_eq_update]
    exact hdiag_kill 1 2 (by decide) m1Collapse m1Collapse_comp
      (lowerA4_zero_ne_of_wLow_fac h m1Collapse ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
      (by decide) (by decide)
      dmap1 (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide)
      (fun u hu hs ↦ by
        have h1 := (show ∀ v : NonTop4, (v ≠ w3Sub 1 ∧ v ≠ w3Sub 2 ∧ v ≠ w3Sub 3) →
          s1Collapse4 v = v →
          (dmap1 v ≠ w3Sub 1 ∧ dmap1 v ≠ w3Sub 2 ∧ dmap1 v ≠ w3Sub 3) ∧ s1Collapse4 (dmap1 v) = dmap1 v by decide)
          u (by simpa using hu) hs
        exact ⟨by simpa using h1.1, h1.2⟩)
      (by decide) (by decide) (by decide)
      (fun m hm ↦ by
        rw [rename_lowerA4_eq hMA]
        intro h0; apply h.wLowA_ne
        have hfac : ∀ u : NonTop4, (⟨Cube.weight (m1Collapse (lowerInitSub m u)).1, by
            have := (m1Collapse (lowerInitSub m u)).2; omega⟩ : Fin 4) = wLowCollapse u := fun u ↦
          Fin.ext ((show ∀ (m' : Fin 5) (v : NonTop4), m' ≠ 0 →
            Cube.weight (m1Collapse (lowerInitSub m' v)).1 = Cube.weight v.1 by decide) m u hm)
        have hc : wLowCollapse = (fun w : InitialVertex 4 ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩) ∘
            (m1Collapse ∘ lowerInitSub m) := funext fun u ↦ (hfac u).symm
        rw [hc, ← rename_rename, h0, map_zero])
      (w1Init 0) (w2Init 0 2 (by decide)) m1SubU0 m1SubBoth (fun _ ↦ rfl) (fun _ ↦ rfl)
      (by decide) ⟨by decide, by decide⟩ m1_L_inj (by decide)
      (fun u hu hsu hdu hne ↦ m1_subBoth_wLow u ((show ∀ v : NonTop4,
        v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) → s1Collapse4 v = v → dmap1 v = v →
        v ∈ s1D1Finset by decide) u hu hsu hdu) hne)
      (by decide)
  have hβ_diag12 : rename (update id (w2Sub 0 2 (by decide)) (w2Sub 0 1 (by decide))) β = 0 := by
    rw [← dmap2_eq_update]
    exact hdiag_kill 4 1 (by decide) m2Collapse m2Collapse_comp
      (lowerA4_zero_ne_of_wLow_fac h m2Collapse ⟨fun w ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩, by decide⟩)
      (by decide) (by decide)
      dmap2 (w2Sub 0 3 (by decide)) (by decide) (by decide) (by decide)
      (fun u hu hs ↦ by
        have h1 := (show ∀ v : NonTop4, (v ≠ w3Sub 1 ∧ v ≠ w3Sub 2 ∧ v ≠ w3Sub 3) →
          s1Collapse4 v = v →
          (dmap2 v ≠ w3Sub 1 ∧ dmap2 v ≠ w3Sub 2 ∧ dmap2 v ≠ w3Sub 3) ∧ s1Collapse4 (dmap2 v) = dmap2 v by decide)
          u (by simpa using hu) hs
        exact ⟨by simpa using h1.1, h1.2⟩)
      (by decide) (by decide) (by decide)
      (fun m hm ↦ by
        rw [rename_lowerA4_eq hMA]
        intro h0; apply h.wLowA_ne
        have hfac : ∀ u : NonTop4, (⟨Cube.weight (m2Collapse (lowerInitSub m u)).1, by
            have := (m2Collapse (lowerInitSub m u)).2; omega⟩ : Fin 4) = wLowCollapse u := fun u ↦
          Fin.ext ((show ∀ (m' : Fin 5) (v : NonTop4), m' ≠ 0 →
            Cube.weight (m2Collapse (lowerInitSub m' v)).1 = Cube.weight v.1 by decide) m u hm)
        have hc : wLowCollapse = (fun w : InitialVertex 4 ↦ ⟨Cube.weight w.1, by have := w.2; omega⟩) ∘
            (m2Collapse ∘ lowerInitSub m) := funext fun u ↦ (hfac u).symm
        rw [hc, ← rename_rename, h0, map_zero])
      (w1Init 0) (w2Init 0 1 (by decide)) m2SubU0 m2SubBoth (fun _ ↦ rfl) (fun _ ↦ rfl)
      (by decide) ⟨by decide, by decide⟩ m2_L_inj (by decide)
      (fun u hu hsu hdu hne ↦ m2_subBoth_wLow u ((show ∀ v : NonTop4,
        v ∉ ({w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) → s1Collapse4 v = v → dmap2 v = v →
        v ∈ s1D2Finset by decide) u hu hsu hdu) hne)
      (by decide)
  -- Apply the 8-coefficient lemma to `β` in `(w₀₁, w₀₂, w₀₃)` ⇒ `β = 0`, contradiction!
  have hβ_zero : β = 0 := eq_zero_of_diag_23_and_12 (by decide) (by decide) (by decide)
    ((degreeOf_dvd_le hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ _).trans (hdeg_s1 (by decide)).2)
    ((degreeOf_dvd_le hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ _).trans (hdeg_s1 (by decide)).2)
    ((degreeOf_dvd_le hBs1_ne ⟨hS, by rw [hBeq, mul_comm]⟩ _).trans (hdeg_s1 (by decide)).2)
    hβ_diag23 hβ_diag12
  exact hβ_ne hβ_zero

/-- Build the Link 1 hypotheses from the restricted normalization bundle. -/
theorem topB0Hyp_of_s2GZeroNorm23 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm23 Q)
    (htopB0 : ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0) :
    TopB0Hyp Q :=
  let hW := topB0WLowHyp_of_s2GZeroNorm23 hN htopB0
  { cand := hW.cand
    wLowA_ne := hW.wLowA_ne
    s1_wy0_zero := wronskianSub_y0_s1Collapse4_eq_zero_of_wLow hW
    s1_wy3_zero := wronskianSub_y0_s1Collapse4_eq_zero_of_wLow (topB0WLowHyp_revDirPoly hW)
    topB_zero := hW.topB_zero }

/-- Entry bridge from `S2GZeroNorm Q` + `topB = 0` to `TopB0Hyp Q` (via Theorem 1 on `Q` and `revDirPoly Q`). -/
theorem topB0Hyp_of_s2GZeroNorm [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm Q)
    (htopB0 : ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0) :
    TopB0Hyp Q :=
  topB0Hyp_of_s2GZeroNorm23 hN.to23 htopB0

/-! ## Section 2. Theorem 2 (`B|_{S₁^{(0)}} = B|_{S₁^{(3)}} = 0` and `B = y₀ y₃ · Bhat`) -/

/-- Part of Theorem 2 on `S₁^{(0)}`: `B|_{S₁^{(0)}} = 0`, `y₀ ∣ B`, and `y₀ ∤ A`. -/
private theorem s1_zero_and_y0_dvd_B [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) :
    rename s1Collapse4 (topBSub Q) = 0 ∧
      evalZeroVar (w3Sub 0) (topBSub Q) = 0 ∧
      evalZeroVar (w3Sub 0) (topASub Q) ≠ 0 := by
  have hy0 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0 := h.s1_wy0_zero
  obtain ⟨hS, α, β, hhS, hα, hAeq, hBeq, _, _, hβ_vars⟩ :=
    exists_s1_classA_factor h.cand hy0 h.s1A_ne
  have hwLow_hS : rename wLowCollapse hS ≠ 0 := fun h0 ↦ h.wLowA_ne (by
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
      funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, hAeq, map_mul, h0, zero_mul])
  have hwLow_β : rename wLowCollapse β = 0 := by
    have h1 : rename wLowCollapse (hS * β) = 0 := by
      rw [← hBeq, rename_rename]
      have hc : wLowCollapse ∘ s1Collapse4 = wLowCollapse := funext wLowCollapse_comp_s1Collapse4
      rw [hc]; exact h.wLowB_zero
    rw [map_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hwLow_hS
  have hβ0 : β = 0 := by
    by_contra hβne
    let S := {u : NonTop4 // u ∈ s1ClassAVars}
    obtain ⟨β', hβ'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := β)
      (fun u hu ↦ ⟨⟨u, hβ_vars hu⟩, rfl⟩)
    have hinj : Injective (fun u : S ↦ wLowCollapse u.1) := by
      intro a b hab; apply Subtype.ext
      have hcl : ∀ x y : NonTop4, x ∈ s1ClassAVars → y ∈ s1ClassAVars →
          wLowCollapse x = wLowCollapse y → x = y := by decide
      exact hcl a.1 b.1 a.2 b.2 hab
    rw [← hβ', rename_rename] at hwLow_β
    have hβ'0 : β' = 0 := rename_injective _ hinj (hwLow_β.trans (map_zero _).symm)
    exact hβne (by rw [← hβ', hβ'0, map_zero])
  have hBs1 : rename s1Collapse4 (topBSub Q) = 0 := by rw [hBeq, hβ0, mul_zero]
  have hII' : (evalZeroVar (w3Sub 0) (topASub Q) ≠ 0 ∧
        ∃ c' : K, evalZeroVar (w3Sub 0) (topBSub Q) = -(C c' * evalZeroVar (w3Sub 0) (topASub Q))) ∨
      (evalZeroVar (w3Sub 0) (topASub Q) = 0 ∧ evalZeroVar (w3Sub 0) (topBSub Q) ≠ 0) := by
    rcases phi1_branchI_or_branchII_const h.cand h.s1A_ne hBs1 with ⟨hLamA, hLamB⟩ | ⟨_, hconst⟩
    · have hdead := branchI_implies_dead_slot h.cand h.s1A_ne hBs1 hLamA hLamB
      exact (branchIDead_implies_branchII' h.cand h.s1A_ne hBs1 hLamA hLamB hdead).2
    · exact hconst
  rcases hII' with ⟨hA0_ne, c', hB0_eq⟩ | ⟨hA0, hB0_ne⟩
  · by_cases hc' : c' = 0
    · subst hc'; rw [map_zero, zero_mul, neg_zero] at hB0_eq
      exact ⟨hBs1, hB0_eq, hA0_ne⟩
    · exact False.elim (not_branchIIa_const h.cand h.s1A_ne hBs1 (Or.inr ⟨hA0_ne, c', hc', hB0_eq⟩))
  · exact False.elim (not_branchIIa_const h.cand h.s1A_ne hBs1 (Or.inl ⟨hA0, hB0_ne⟩))

/-- **Theorem 2 (`exists_topBSub_y0_y3_factor`):**
Under `TopB0Hyp Q`:
1. `B|_{S₁^{(0)}} = 0` and `B|_{S₁^{(3)}} = 0`;
2. `y₀ ∤ A` and `y₃ ∤ A`;
3. `topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat` for a nonzero multiaffine `Bhat` with
   `w3Sub 0 ∉ Bhat.vars`, `w3Sub 3 ∉ Bhat.vars`, `rename s1Collapse4 Bhat = 0`, and
   `rename s1c3 Bhat = 0`. -/
theorem exists_topBSub_y0_y3_factor [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) :
    rename s1Collapse4 (topBSub Q) = 0 ∧
    rename s1c3 (topBSub Q) = 0 ∧
    evalZeroVar (w3Sub 0) (topASub Q) ≠ 0 ∧
    evalZeroVar (w3Sub 3) (topASub Q) ≠ 0 ∧
    ∃ Bhat : MvPolynomial NonTop4 K,
      Bhat ≠ 0 ∧
      w3Sub 0 ∉ Bhat.vars ∧
      w3Sub 3 ∉ Bhat.vars ∧
      (∀ v : NonTop4, Bhat.degreeOf v ≤ 1) ∧
      rename s1Collapse4 Bhat = 0 ∧
      rename s1c3 Bhat = 0 ∧
      rename wLowCollapse Bhat = 0 ∧
      topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat := by
  have hMA := h.cand.multiAffine
  obtain ⟨hBs1, hB_y0, hA_y0⟩ := s1_zero_and_y0_dvd_B h
  obtain ⟨hBs1_rev, hB_y0_rev, hA_y0_rev⟩ := s1_zero_and_y0_dvd_B (topB0Hyp_revDirPoly h)
  -- Transport reversal facts back to `Q`:
  have hevalZero_rev (v : NonTop4) (F : MvPolynomial NonTop4 K) :
      evalZeroVar v (rename revNonTop F) = rename revNonTop (evalZeroVar (revNonTop v) F) := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
    rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
    have harg : update g v 0 ∘ revNonTop = update (g ∘ revNonTop) (revNonTop v) 0 := by
      funext u; dsimp only [Function.comp_apply]
      by_cases hu : u = revNonTop v
      · subst hu; rw [revNonTop_involutive, update_self, update_self]
      · have hne : revNonTop u ≠ v := fun he ↦ hu (by rw [← revNonTop_involutive u, he])
        rw [update_of_ne hne, update_of_ne hu]; rfl
    rw [harg, sub_self]
  have hBs1c3 : rename s1c3 (topBSub Q) = 0 := by
    rw [topBSub_revDirPoly' Q, rename_rename] at hBs1_rev
    have hc : s1Collapse4 ∘ revNonTop = (revNonTop ∘ s1c3Swap) ∘ s1c3 := funext s1Collapse4_revNonTop
    rw [hc, ← rename_rename] at hBs1_rev
    exact rename_injective (revNonTop ∘ s1c3Swap) (revNonTop_injective.comp s1c3Swap_injective)
      (hBs1_rev.trans (map_zero _).symm)
  have hB_y3 : evalZeroVar (w3Sub 3) (topBSub Q) = 0 := by
    rw [topBSub_revDirPoly' Q, hevalZero_rev, revNonTop_w3Sub_0] at hB_y0_rev
    exact rename_injective revNonTop revNonTop_injective (hB_y0_rev.trans (map_zero _).symm)
  have hA_y3 : evalZeroVar (w3Sub 3) (topASub Q) ≠ 0 := by
    rw [topASub_revDirPoly' hMA, hevalZero_rev, revNonTop_w3Sub_0] at hA_y0_rev
    intro h0; exact hA_y0_rev (by rw [h0, map_zero])
  -- Factor `topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat`:
  have hB1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
  rw [hB_y0, add_zero] at hB1
  set B1 := pderiv (w3Sub 0) (topBSub Q)
  have hB1_y3 : evalZeroVar (w3Sub 3) B1 = 0 := by
    dsimp only [B1]
    rw [evalZeroVar_pderiv (by decide) (degreeOf_topBSub_le_one hMA (w3Sub 0)), hB_y3, map_zero]
  have hB2 := eq_X_mul_pderiv_add_evalZeroVar
    ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 3) (topBSub Q)).trans (degreeOf_topBSub_le_one hMA (w3Sub 3)))
  rw [hB1_y3, add_zero] at hB2
  set Bhat := pderiv (w3Sub 3) B1
  have hB_eq : topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat := by
    calc topBSub Q = X (w3Sub 0) * B1 := hB1
      _ = X (w3Sub 0) * (X (w3Sub 3) * Bhat) := by dsimp only [B1]; rw [hB2]
      _ = X (w3Sub 0) * X (w3Sub 3) * Bhat := by ring
  have hBhat_ne : Bhat ≠ 0 := fun h0 ↦ (coprime_topABSub_of_topB0 h).2.1 (by rw [hB_eq, h0, mul_zero])
  have hnot0 : w3Sub 0 ∉ Bhat.vars := fun hm ↦
    notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
      (vars_pderiv_sub (w3Sub 3) B1 hm)
  have hnot3 : w3Sub 3 ∉ Bhat.vars :=
    notMem_vars_pderiv_of_degreeOf_le_one
      ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 3) (topBSub Q)).trans (degreeOf_topBSub_le_one hMA (w3Sub 3)))
  have hdeg_Bhat : ∀ v : NonTop4, Bhat.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le (coprime_topABSub_of_topB0 h).2.1 ⟨X (w3Sub 0) * X (w3Sub 3), by rw [hB_eq, mul_comm]⟩ v).trans
      (degreeOf_topBSub_le_one hMA v)
  have hXne {c : NonTop4 → NonTop4} (u : NonTop4) : rename c (X u : MvPolynomial NonTop4 K) ≠ 0 := by
    rw [rename_X]; exact X_ne_zero _
  have hBhat_s1 : rename s1Collapse4 Bhat = 0 := by
    rw [hB_eq, map_mul, map_mul] at hBs1
    exact (mul_eq_zero.mp hBs1).resolve_left (mul_ne_zero (hXne _) (hXne _))
  have hBhat_s1c3 : rename s1c3 Bhat = 0 := by
    rw [hB_eq, map_mul, map_mul] at hBs1c3
    exact (mul_eq_zero.mp hBs1c3).resolve_left (mul_ne_zero (hXne _) (hXne _))
  have hBhat_wLow : rename wLowCollapse Bhat = 0 := by
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
      funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, hBhat_s1, map_zero]
  exact ⟨hBs1, hBs1c3, hA_y0, hA_y3, Bhat, hBhat_ne, hnot0, hnot3, hdeg_Bhat,
    hBhat_s1, hBhat_s1c3, hBhat_wLow, hB_eq⟩

/-! ## Section 3. Lemma 3.0 (Unique Same-Weight Pair Divisibility) -/

/-- **Lemma 3.0 (`sub_dvd_of_wLow_eq_zero_unique_pair`):**
If `P : MvPolynomial NonTop4 K` is multiaffine, vanishes on `W_low` (`rename wLowCollapse P = 0`),
and its variable support `P.vars` has at most one pair `{u, v}` of equal weight (while every
other vertex in `P.vars \ {u, v}` has a weight distinct from `wLowCollapse u` and pairwise distinct
weights), then `P = (X u - X v) * c` with `u, v ∉ c.vars`. -/
theorem sub_dvd_of_wLow_eq_zero_unique_pair [Infinite K] {u v : NonTop4} (_huv : u ≠ v)
    (hwt : wLowCollapse u = wLowCollapse v) {P : MvPolynomial NonTop4 K}
    (hdeg : ∀ w : NonTop4, P.degreeOf w ≤ 1)
    (hinj : ∀ w₁ ∈ P.vars, ∀ w₂ ∈ P.vars, wLowCollapse w₁ = wLowCollapse w₂ →
      w₁ = w₂ ∨ (w₁ = u ∧ w₂ = v) ∨ (w₁ = v ∧ w₂ = u))
    (hdist : ∀ w ∈ P.vars, w ≠ u → w ≠ v → wLowCollapse w ≠ wLowCollapse u)
    (hwlow : rename wLowCollapse P = 0) :
    ∃ c : MvPolynomial NonTop4 K, P = (X u - X v) * c ∧ u ∉ c.vars ∧ v ∉ c.vars := by
  let c₁₁ := pderiv u (pderiv v P)
  let c₁₀ := pderiv u (evalZeroVar v P)
  let c₀₁ := evalZeroVar u (pderiv v P)
  let c₀₀ := evalZeroVar u (evalZeroVar v P)
  have hdec : P = c₀₀ + X u * c₁₀ + X v * c₀₁ + X u * X v * c₁₁ := by
    have hv := eq_X_mul_pderiv_add_evalZeroVar (hdeg v)
    have hup := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le v u P).trans (hdeg u))
    have hue := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le v u P).trans (hdeg u))
    dsimp only [c₁₁, c₁₀, c₀₁, c₀₀]
    conv_lhs => rw [hv, hup, hue]
    ring
  have hvars_sub (F : MvPolynomial NonTop4 K)
      (hsub : F.vars ⊆ P.vars) (hnu : u ∉ F.vars) (hnv : v ∉ F.vars) :
      wLowCollapse u ∉ (rename wLowCollapse F).vars ∧
      (rename wLowCollapse F = 0 → F = 0) := by
    refine ⟨fun hmem ↦ ?_, fun h0 ↦ ?_⟩
    · obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename wLowCollapse F hmem)
      exact hdist w (hsub hw) (fun e ↦ hnu (e ▸ hw)) (fun e ↦ hnv (e ▸ hw)) heq
    · by_contra hFne
      let S := {w : NonTop4 // w ∈ F.vars}
      obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := F)
        (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩)
      have hinjS : Injective (fun w : S ↦ wLowCollapse w.1) := fun a b hab ↦ Subtype.ext <| by
        rcases hinj a.1 (hsub a.2) b.1 (hsub b.2) hab with h1 | ⟨ha, _⟩ | ⟨_, hb⟩
        · exact h1
        · exact absurd (ha ▸ a.2) hnu
        · exact absurd (hb ▸ b.2) hnu
      rw [← hF', rename_rename] at h0
      have hF'0 : F' = 0 := rename_injective _ hinjS (h0.trans (map_zero _).symm)
      exact hFne (by rw [← hF', hF'0, map_zero])
  have hsub_ev (w : NonTop4) (F : MvPolynomial NonTop4 K) : (evalZeroVar w F).vars ⊆ F.vars :=
    fun z hz ↦ mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦
      mem_vars_iff_degreeOf_ne_zero.mp hz
        (Nat.eq_zero_of_le_zero ((degreeOf_evalZeroVar_le w z F).trans (le_of_eq h0)))
  have hc00_s : c₀₀.vars ⊆ P.vars := (hsub_ev u _).trans (hsub_ev v P)
  have hc10_s : c₁₀.vars ⊆ P.vars := (vars_pderiv_sub u _).trans (hsub_ev v P)
  have hc01_s : c₀₁.vars ⊆ P.vars := (hsub_ev u _).trans (vars_pderiv_sub v P)
  have hc11_s : c₁₁.vars ⊆ P.vars := (vars_pderiv_sub u _).trans (vars_pderiv_sub v P)
  have hc00_nu : u ∉ c₀₀.vars := notMem_vars_evalZeroVar u _
  have hc00_nv : v ∉ c₀₀.vars := fun hm ↦ notMem_vars_evalZeroVar v P (hsub_ev u _ hm)
  have hc10_nu : u ∉ c₁₀.vars := notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le v u P).trans (hdeg u))
  have hc10_nv : v ∉ c₁₀.vars := fun hm ↦ notMem_vars_evalZeroVar v P (vars_pderiv_sub u _ hm)
  have hc01_nu : u ∉ c₀₁.vars := notMem_vars_evalZeroVar u _
  have hc01_nv : v ∉ c₀₁.vars := fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hdeg v) (hsub_ev u _ hm)
  have hc11_nu : u ∉ c₁₁.vars := notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le v u P).trans (hdeg u))
  have hc11_nv : v ∉ c₁₁.vars := fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hdeg v) (vars_pderiv_sub u _ hm)
  have hsum_s : (c₁₀ + c₀₁).vars ⊆ P.vars := fun z hz ↦
    (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hz)).elim (fun h ↦ hc10_s h) (fun h ↦ hc01_s h)
  have hsum_nu : u ∉ (c₁₀ + c₀₁).vars := fun hm ↦
    (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hc10_nu hc01_nu
  have hsum_nv : v ∉ (c₁₀ + c₀₁).vars := fun hm ↦
    (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hc10_nv hc01_nv
  have hren : rename wLowCollapse c₀₀ + X (wLowCollapse u) * rename wLowCollapse (c₁₀ + c₀₁) +
      X (wLowCollapse u) ^ 2 * rename wLowCollapse c₁₁ = 0 := by
    have h1 := congrArg (rename wLowCollapse) hdec
    rw [hwlow, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      rename_X, rename_X, ← hwt] at h1
    rw [map_add]
    linear_combination -h1
  have hq : rename wLowCollapse c₀₀ = 0 ∧ rename wLowCollapse (c₁₀ + c₀₁) = 0 ∧
      rename wLowCollapse c₁₁ = 0 := by
    have h0_ev : ∀ x : Fin 4 → K,
        eval x (rename wLowCollapse c₀₀) = 0 ∧
        eval x (rename wLowCollapse (c₁₀ + c₀₁)) = 0 ∧
        eval x (rename wLowCollapse c₁₁) = 0 := fun x ↦ by
      refine quad_coeffs_eq_zero_outside _ _ _ 1 one_ne_zero fun t _ ↦ ?_
      have hev := congrArg (MvPolynomial.eval (update x (wLowCollapse u) t)) hren
      rw [map_zero, map_add, map_add, map_mul, map_mul, map_pow, eval_X, update_self,
        eval_update_of_notMem (hvars_sub c₀₀ hc00_s hc00_nu hc00_nv).1,
        eval_update_of_notMem (hvars_sub (c₁₀ + c₀₁) hsum_s hsum_nu hsum_nv).1,
        eval_update_of_notMem (hvars_sub c₁₁ hc11_s hc11_nu hc11_nv).1] at hev
      linear_combination hev
    exact ⟨CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 4) K))
        one_ne_zero fun x _ ↦ (h0_ev x).1,
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 4) K))
        one_ne_zero fun x _ ↦ (h0_ev x).2.1,
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 4) K))
        one_ne_zero fun x _ ↦ (h0_ev x).2.2⟩
  have hc00_0 : c₀₀ = 0 := (hvars_sub c₀₀ hc00_s hc00_nu hc00_nv).2 hq.1
  have hsum_0 : c₁₀ + c₀₁ = 0 := (hvars_sub (c₁₀ + c₀₁) hsum_s hsum_nu hsum_nv).2 hq.2.1
  have hc11_0 : c₁₁ = 0 := (hvars_sub c₁₁ hc11_s hc11_nu hc11_nv).2 hq.2.2
  have hc01_eq : c₀₁ = -c₁₀ := eq_neg_of_add_eq_zero_right hsum_0
  refine ⟨c₁₀, ?_, hc10_nu, hc10_nv⟩
  rw [hdec, hc00_0, hc01_eq, hc11_0]; ring

end TopB0Part1

end
end IntegrableSystems.BHCC.GlobalO1Branch2W2

