module

public import IntegrableSystems.BHCC.Quadric.QuadricDefs
public import IntegrableSystems.BHCC.IrreducibleConverse4Support
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Generic face regularity and corner reversal (`REV`)

Over an infinite field `K`, for every irreducible, full-support, multiaffine polynomial
`P ∈ K[Vertex 4]` satisfying original `Consistent5 (polyFn P)`, the corner-reversed
polynomial `complementPoly P` (`P^ρ(u) = P(u_{T \ v})`) also satisfies `Consistent5`.
In particular, `QuadricCandidate P → QuadricCandidate (complementPoly P)`.

## Proof outline
1. Extend `exists_lowerRegular_upper_eval_ne_zero_of_irreducible` to arbitrary-degree test
   polynomials `F` with `F.vars ⊆ P.vars.erase top4V`, by extracting the leading coefficient
   in the private variable `v = upperPos i j` and using injectivity of the lower solve on
   the infinite good line (`solve4_update_injOn_of_solveDet4`) against the finite root set
   of a nonzero univariate polynomial.
2. Decompose `P = (A₀ + A₁ X_bot) X_top + (B₀ + B₁ X_bot)` and apply
   `splitDet_ne_zero_of_irreducible` to get `D = A₀ B₁ - A₁ B₀ ≠ 0`. At any regular solved
   face, `(∂_bot P)(solved face) = D / slope4`. Hence all ten `bot4V`-derivatives of `P`
   evaluated on the generic completed five-cube `zLoc` in `Localization.Away (regPoly4 P)`
   are nonzero.
3. Since `complementPoly` swaps `top4V ↔ bot4V` and lower/upper faces, those ten nonzero
   `bot4V`-derivatives are the ten forward slopes of `Q = complementPoly P` on the reversed
   completion `zLoc^ρ`. Specialization shows `aeval bLoc (crossPoly4 (polyFn Q) i 0) = 0`.
4. Passing to `E = FractionRing R0`, the nonvanishing of the five upper and one lower
   `bot4V`-derivatives expresses all 26 original coordinates `X_w` inside
   `IntermediateField.adjoin K (Set.range bE)`, so `IntermediateField.adjoin K (Set.range bE) = ⊤`.
   By transcendence degree (`isTranscendenceBasis_of_lift_le_trdeg_of_finite`), the 26
   elements `bE` are algebraically independent over `K`, forcing `crossPoly4 (polyFn Q) i 0 = 0`
   for all `i`. Combined with `regPoly4_ne_zero_of_irreducible_top`, this yields
   `GenericAgree4 (polyFn Q)` and hence `Consistent5 (polyFn Q)`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function
open scoped Cardinal

section GenericFaceRegularity

variable {K : Type*} [Field K]

local notation "𝓡" => MvPolynomial (Cube.InitialVertex 4) K

/-! ### Arbitrary-degree coefficient extraction in one variable -/

/-- The coefficient of `(X v)^k` in `F`, as a polynomial free of `v`. -/
private noncomputable def coeffVar {σ : Type*} [DecidableEq σ] (v : σ) (k : ℕ)
    (F : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ m ∈ F.support.filter (fun m ↦ m v = k), monomial (m.erase v) (F.coeff m)

private theorem coeffVar_vars_subset {σ : Type*} [DecidableEq σ] (v : σ) (k : ℕ)
    (F : MvPolynomial σ K) : (coeffVar v k F).vars ⊆ F.vars.erase v := by
  classical
  have haux : ∀ (s : Finset (σ →₀ ℕ)), (∀ m ∈ s, m ∈ F.support) →
      (∑ m ∈ s, monomial (m.erase v) (F.coeff m)).vars ⊆ F.vars.erase v := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs w hw
      rw [Finset.sum_insert ha] at hw
      rcases Finset.mem_union.mp (vars_add_subset _ _ hw) with h1 | h2
      · have haF : a ∈ F.support := hs a (Finset.mem_insert_self a s)
        obtain ⟨m, hm_supp, hwm⟩ := (mem_vars_iff_mem_support _).mp h1
        have hma : m = a.erase v :=
          Finset.mem_singleton.mp (support_monomial_subset hm_supp)
        have hwa : w ∈ (a.erase v).support := hma ▸ hwm
        have hwne : w ≠ v := by
          intro heq; subst heq; simp at hwa
        have hwa' : w ∈ a.support := by
          rw [Finsupp.mem_support_iff] at hwa ⊢
          rwa [Finsupp.erase_ne hwne] at hwa
        exact Finset.mem_erase.mpr ⟨hwne, (mem_vars_iff_mem_support _).mpr ⟨a, haF, hwa'⟩⟩
      · exact ih (fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)) h2
  exact haux _ fun m hm ↦ (Finset.mem_filter.mp hm).1

private theorem monomial_erase_mul_X_pow {σ : Type*} [DecidableEq σ] (v : σ)
    (m : σ →₀ ℕ) (c : K) :
    monomial (m.erase v) c * (X v : MvPolynomial σ K) ^ (m v) = monomial m c := by
  have hadd : m.erase v + Finsupp.single v (m v) = m := by
    ext w
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw, Finsupp.erase_ne hw]
  rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, hadd]

private theorem coeffVar_sum_eq {σ : Type*} [DecidableEq σ] (v : σ)
    (F : MvPolynomial σ K) :
    F = ∑ k ∈ Finset.range (F.degreeOf v + 1), coeffVar v k F * X v ^ k := by
  classical
  have hmaps : ∀ m ∈ F.support, m v ∈ Finset.range (F.degreeOf v + 1) := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (monomial_le_degreeOf v hm))
  conv_lhs => rw [F.as_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeffVar, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmv : m v = k := (Finset.mem_filter.mp hm).2
  rw [← hmv, monomial_erase_mul_X_pow]

private theorem coeffVar_degreeOf_ne_zero {σ : Type*} [DecidableEq σ] (v : σ)
    {F : MvPolynomial σ K} (hF : F ≠ 0) : coeffVar v (F.degreeOf v) F ≠ 0 := by
  classical
  have hne : F.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hF)
  obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup F.support hne (fun m ↦ m v)
  have hdeg : m₀ v = F.degreeOf v := by
    rw [degreeOf_eq_sup, ← hsup]
  intro hzero
  have hc := congrArg (fun G : MvPolynomial σ K ↦ G.coeff (m₀.erase v)) hzero
  rw [AddMonoidAlgebra.coeff_zero, coeffVar] at hc
  have hsum : (∑ m ∈ F.support.filter (fun m ↦ m v = F.degreeOf v),
      monomial (m.erase v) (F.coeff m)).coeff (m₀.erase v) =
      ∑ m ∈ F.support.filter (fun m ↦ m v = F.degreeOf v),
        (monomial (m.erase v) (F.coeff m)).coeff (m₀.erase v) := by
    induction (F.support.filter (fun m ↦ m v = F.degreeOf v)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hsum, Finset.sum_eq_single m₀] at hc
  · simp only [coeff_monomial, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] at hc
    exact (mem_support_iff.mp hm₀) hc
  · intro m hm hmm₀
    rw [coeff_monomial]
    have hne' : m.erase v ≠ m₀.erase v := by
      intro heq
      apply hmm₀
      ext w
      by_cases hw : w = v
      · subst hw
        rw [(Finset.mem_filter.mp hm).2, hdeg]
      · have := congrArg (fun f : σ →₀ ℕ ↦ f w) heq
        simpa [Finsupp.erase_ne hw] using this
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨hm₀, hdeg⟩) hnot

private theorem eval_update_eq_univar {σ : Type*} [DecidableEq σ] (v : σ)
    (F : MvPolynomial σ K) (f : σ → K) (t : K) :
    eval (update f v t) F =
      (∑ k ∈ Finset.range (F.degreeOf v + 1),
        Polynomial.C (eval f (coeffVar v k F)) * Polynomial.X ^ k).eval t := by
  classical
  conv_lhs => rw [coeffVar_sum_eq v F]
  rw [map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, eval_X, update_self, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  have hvnot : v ∉ (coeffVar v k F).vars := fun hv ↦
    Finset.notMem_erase v F.vars (coeffVar_vars_subset v k F hv)
  exact CubeType.eval_update_of_notMem_vars hvnot f t

private theorem univar_coeff_top {σ : Type*} [DecidableEq σ] (v : σ)
    (F : MvPolynomial σ K) (f : σ → K) :
    (∑ k ∈ Finset.range (F.degreeOf v + 1),
      Polynomial.C (eval f (coeffVar v k F)) * Polynomial.X ^ k).coeff (F.degreeOf v) =
      eval f (coeffVar v (F.degreeOf v) F) := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (F.degreeOf v)]
  · simp
  · intro k _ hkd
    simp [hkd.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

private theorem eval_congr_vars' {σ : Type*} {F : MvPolynomial σ K} {x y : σ → K}
    (h : ∀ v ∈ F.vars, x v = y v) : eval x F = eval y F := by
  refine MvPolynomial.eval₂_congr (p := F) (f := RingHom.id K) _ _ fun {i} {c} hi hc ↦ ?_
  exact h i ((mem_vars_iff_mem_support _).mpr ⟨c, mem_support_iff.mpr hc, hi⟩)

private theorem upper_weight_four' : ∀ (i : Fin 5) (v : Cube.Vertex 4),
    Cube.weight (Fin.insertNth i true v) = 4 →
      missCoord (Fin.insertNth i true v) ≠ i ∧ v = upperPos i (missCoord (Fin.insertNth i true v)) := by
  decide

/-- **Arbitrary-degree density of regular upper faces.** Generalizes
`exists_lowerRegular_upper_eval_ne_zero_of_irreducible` by removing the multiaffine
assumption on the test polynomial `F`. -/
theorem exists_lowerRegular_upper_eval_ne_zero_of_irreducible_anyDeg [Infinite K]
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1) (hirr : Irreducible P)
    (htop : top4V ∈ P.vars) (i : Fin 5) (F : MvPolynomial (Cube.Vertex 4) K) (H : 𝓡)
    (hF0 : F ≠ 0) (hFv : F.vars ⊆ P.vars.erase top4V) (hH : H ≠ 0) :
    ∃ a : Cube.InitialData 4 K, eval a H ≠ 0 ∧ (∀ j, slope4 (polyFn P) (lower4 a j) ≠ 0) ∧
      eval (upper4 (polyFn P) a i) F ≠ 0 := by
  classical
  have hQ := multiAffine4_polyFn hP
  obtain ⟨g, hg⟩ := exists_slope4_ne_zero_of_top_mem_vars hP htop
  set L : 𝓡 := ∏ j, lowerA4 (polyFn P) j with hL
  have hL0 : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ lowerA4_ne_zero_of_slope4 hQ hg j
  have hevL (a : Cube.InitialData 4 K) :
      eval a L ≠ 0 ↔ ∀ j, slope4 (polyFn P) (lower4 a j) ≠ 0 := by
    rw [hL, map_prod, Finset.prod_ne_zero_iff]
    simp [eval_lowerA4 hQ]
  suffices hmain : ∀ n, ∀ (F : MvPolynomial (Cube.Vertex 4) K) (H : 𝓡), (readSet i F).card = n →
      F ≠ 0 → F.vars ⊆ P.vars.erase top4V → H ≠ 0 →
      ∃ a : Cube.InitialData 4 K, eval a H ≠ 0 ∧ (∀ j, slope4 (polyFn P) (lower4 a j) ≠ 0) ∧
        eval (upper4 (polyFn P) a i) F ≠ 0 from hmain _ F H rfl hF0 hFv hH
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F H hn hF0 hFv hH
  have htF : top4V ∉ F.vars := fun h ↦ Finset.notMem_erase _ _ (hFv h)
  by_cases hT : readSet i F = ∅
  · have hW : H * L * upperPullPoly F i ≠ 0 :=
      mul_ne_zero (mul_ne_zero hH hL0) (upperPullPoly_ne_zero hF0 htF hT)
    obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hW
    rw [map_mul, map_mul] at ha
    refine ⟨a, left_ne_zero_of_mul (left_ne_zero_of_mul ha),
      (hevL a).mp (right_ne_zero_of_mul (left_ne_zero_of_mul ha)), ?_⟩
    rw [← eval_upperPullPoly a i htF hT]
    exact right_ne_zero_of_mul ha
  have hTne : (readSet i F).Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
  have hiT : i ∉ readSet i F := fun h ↦ (mem_readSet.mp h).1 rfl
  have hread : ∀ j ∈ readSet i F, upperPos i j ∈ P.vars := fun j hj ↦
    Finset.mem_of_mem_erase (hFv (mem_readSet.mp hj).2)
  obtain ⟨j, hjT, x, hxj, huS, hpriv, hother⟩ :=
    exists_private_lower_input4 P.vars i hTne hiT hread
  have hji : j ≠ i := (mem_readSet.mp hjT).1
  set u := Fin.removeNth j x.val with hudef
  have hu : u ≠ top4V := removeNth_ne_top x j hxj
  set v := upperPos i j with hvdef
  set F_lc := coeffVar v (F.degreeOf v) F with hFlcdef
  have hFlc0 : F_lc ≠ 0 := coeffVar_degreeOf_ne_zero v hF0
  have hFlcv : F_lc.vars ⊆ F.vars.erase v := coeffVar_vars_subset v (F.degreeOf v) F
  have hsubT : readSet i F_lc ⊆ (readSet i F).erase j := by
    intro k hk
    obtain ⟨hki, hkF⟩ := mem_readSet.mp hk
    have hk' := hFlcv hkF
    refine Finset.mem_erase.mpr ⟨fun hkj ↦ ?_, mem_readSet.mpr ⟨hki, Finset.mem_of_mem_erase hk'⟩⟩
    subst hkj
    exact Finset.notMem_erase _ _ hk'
  have hlt : (readSet i F_lc).card < n := by
    rw [← hn]
    exact lt_of_le_of_lt (Finset.card_le_card hsubT) (Finset.card_erase_lt_of_mem hjT)
  obtain ⟨f, hf⟩ := exists_solveDet4_ne_zero_of_irreducible hP hirr htop hu huS
  have hD := lowerDetPoly_ne_zero hQ hf j
  obtain ⟨a, haHD, hlow, hlc⟩ := ih _ hlt F_lc (H * lowerDetPoly (polyFn P) j u) rfl hFlc0
    (fun w hw ↦ hFv (Finset.mem_of_mem_erase (hFlcv hw))) (mul_ne_zero hH hD)
  rw [map_mul] at haHD
  have hΔ : solveDet4 (polyFn P) u (lower4 a j) ≠ 0 := by
    rw [← eval_lowerDetPoly hQ]; exact right_ne_zero_of_mul haHD
  have haG : eval a (H * L) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero (left_ne_zero_of_mul haHD) ((hevL a).mpr hlow)
  have hfin := CubeType.eval_update_zeros_finite_gen haG x
  have hinf : {s : K | eval (update a x s) (H * L) = 0}ᶜ.Infinite := hfin.infinite_compl
  have hup_eq : ∀ s, ∀ w ∈ F.vars, w ≠ v →
      upper4 (polyFn P) (update a x s) i w = upper4 (polyFn P) a i w := by
    intro s w hw hwv
    have hwtop : w ≠ top4V := fun h ↦ htF (h ▸ hw)
    rcases weight_cases (Fin.insertNth i true w) with h3 | h4 | h5
    · simp only [upper4, ext1, h3, dite_true]
      refine update_of_ne (fun he ↦ ?_) _ _
      have hxv : x.val = Fin.insertNth i true w := (congrArg Subtype.val he).symm
      rcases hpriv with hpi | hpi
      · rw [hxv, Fin.insertNth_apply_same] at hpi
        exact Bool.noConfusion hpi
      · rw [hxv, Fin.removeNth_insertNth] at hpi
        exact hpi (Finset.mem_of_mem_erase (hFv hw))
    · obtain ⟨hm, hw'⟩ := upper_weight_four' i w h4
      have hmT : missCoord (Fin.insertNth i true w) ∈ readSet i F :=
        mem_readSet.mpr ⟨hm, hw' ▸ hw⟩
      have hmj : missCoord (Fin.insertNth i true w) ≠ j := by
        intro h; apply hwv; rw [hw', h]
      have hxm := hother _ hmT hmj
      simp only [upper4, ext1, h4, lt_irrefl, dite_false, ite_true, lowerVal4,
        lower4_update_of_true a x s hxm]
    · exact absurd ((insertNth_eq_top5_iff i true w).1 h5).2 hwtop
  have hval : ∀ s, upper4 (polyFn P) (update a x s) i v =
      solve4 (polyFn P) (update (lower4 a j) u s) := by
    intro s
    rw [upper4, hvdef, insertNth_upperPos hji, ext1_lowerTop, lowerVal4,
      lower4_update_of_false a x s hxj]
  let p : Polynomial K :=
    ∑ k ∈ Finset.range (F.degreeOf v + 1),
      Polynomial.C (eval (upper4 (polyFn P) a i) (coeffVar v k F)) * Polynomial.X ^ k
  have hp0 : p ≠ 0 := by
    intro h0
    have := congrArg (fun q : Polynomial K ↦ q.coeff (F.degreeOf v)) h0
    rw [Polynomial.coeff_zero, univar_coeff_top] at this
    exact hlc this
  have heval : ∀ s, eval (upper4 (polyFn P) (update a x s) i) F =
      p.eval (solve4 (polyFn P) (update (lower4 a j) u s)) := by
    intro s
    have hcongr : eval (upper4 (polyFn P) (update a x s) i) F =
        eval (update (upper4 (polyFn P) a i) v (solve4 (polyFn P) (update (lower4 a j) u s))) F := by
      refine eval_congr_vars' fun w hw ↦ ?_
      by_cases hwv : w = v
      · subst hwv; rw [update_self, hval]
      · rw [update_of_ne hwv]; exact hup_eq s w hw hwv
    rw [hcongr, eval_update_eq_univar]
  have hgood : ∀ s ∈ {s : K | eval (update a x s) (H * L) = 0}ᶜ,
      eval (update a x s) H ≠ 0 ∧ ∀ k, slope4 (polyFn P) (lower4 (update a x s) k) ≠ 0 := by
    intro s hs
    have hs' : eval (update a x s) (H * L) ≠ 0 := hs
    rw [map_mul] at hs'
    exact ⟨left_ne_zero_of_mul hs', (hevL _).mp (right_ne_zero_of_mul hs')⟩
  have hslope_j : ∀ s ∈ {s : K | eval (update a x s) (H * L) = 0}ᶜ,
      slope4 (polyFn P) (update (lower4 a j) u s) ≠ 0 := by
    intro s hs
    have := (hgood s hs).2 j
    rwa [lower4_update_of_false a x s hxj] at this
  have hpick : ∃ s ∈ {s : K | eval (update a x s) (H * L) = 0}ᶜ,
      p.eval (solve4 (polyFn P) (update (lower4 a j) u s)) ≠ 0 := by
    by_contra hall
    push Not at hall
    set S : Set K := {s : K | eval (update a x s) (H * L) = 0}ᶜ
    set φ : K → K := fun s ↦ solve4 (polyFn P) (update (lower4 a j) u s)
    have hinj : Set.InjOn φ S :=
      (solve4_update_injOn_of_solveDet4 hQ hu hΔ).mono fun s hs ↦ hslope_j s hs
    have himg_inf : (φ '' S).Infinite := hinf.image hinj
    have hsub_roots : φ '' S ⊆ (p.roots.toFinset : Set K) := by
      rintro _ ⟨s, hs, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
      exact hall s hs
    exact himg_inf ((p.roots.toFinset.finite_toSet).subset hsub_roots)
  obtain ⟨s, hs, hne⟩ := hpick
  exact ⟨update a x s, (hgood s hs).1, (hgood s hs).2, by rw [heval]; exact hne⟩

/-! ### Bottom-corner derivative determinant on a solved face -/

private theorem pderiv_eq_zero_of_notMem_vars {σ : Type*} [DecidableEq σ] {v : σ}
    {G : MvPolynomial σ K} (h : v ∉ G.vars) : pderiv v G = 0 := by
  ext d
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hdeg : G.degreeOf v = 0 := by
    by_contra hne; exact h (mem_vars_iff_degreeOf_ne_zero.mpr hne)
  have hcoeff : G.coeff (d + Finsupp.single v 1) = 0 := by
    by_contra hne
    have hle := monomial_le_degreeOf v (mem_support_iff.mpr hne)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, hdeg] at hle
    omega
  rw [hcoeff, zero_mul]

private theorem bot4V_ne_top4V : (bot4V : Vertex 4) ≠ top4V := by
  intro h; have := congrFun h 0; simp [bot4V, top4V] at this

private theorem exists_botDetPoly {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hIrr : Irreducible P) (hFS : FullSupport P) :
    ∃ D : MvPolynomial (Vertex 4) K, D ≠ 0 ∧ D.vars ⊆ P.vars.erase top4V ∧
      ∀ f : Vertex 4 → K, slope4 (polyFn P) f ≠ 0 →
        eval (update f top4V (solve4 (polyFn P) f)) (pderiv bot4V P) =
          eval f D / slope4 (polyFn P) f := by
  classical
  set t : Vertex 4 := top4V
  set u : Vertex 4 := bot4V
  have hu : u ≠ t := bot4V_ne_top4V
  set sub : Vertex 4 → MvPolynomial (Vertex 4) K → MvPolynomial (Vertex 4) K →
      MvPolynomial (Vertex 4) K := fun w c G ↦ aeval (update X w c) G
  set H₀ := sub t 0 P
  set H₁ := sub t 1 P - H₀
  set B₀ := sub u 0 H₀
  set B₁ := sub u 1 H₀ - B₀
  set A₀ := sub u 0 H₁
  set A₁ := sub u 1 H₁ - A₀
  have hAt := CubeType.affIn_of_degreeOf_le_one (hMA t)
  have hAu := CubeType.affIn_of_degreeOf_le_one (hMA u)
  have hPsplit : P = H₀ + X t * H₁ := hAt.eq_coef
  have hH₀u : CubeType.AffIn u H₀ := hAu.aeval_update hu (by simp)
  have hH₁u : CubeType.AffIn u H₁ :=
    (hAu.aeval_update hu (by simp)).sub (hAu.aeval_update hu (by simp))
  have hR : P = (A₀ + A₁ * X u) * X t + (B₀ + B₁ * X u) := by
    rw [hPsplit, hH₀u.eq_coef, hH₁u.eq_coef]; ring
  have hvars_sub {w : Vertex 4} {c G : MvPolynomial (Vertex 4) K} (hc : c.vars = ∅) :
      (sub w c G).vars ⊆ G.vars.erase w := by
    intro y hy
    have := CubeType.vars_aeval_update_subset w c G hy
    rw [hc, Finset.union_empty] at this
    exact this
  have hsub_vars {S : Finset (Vertex 4)} {p q : MvPolynomial (Vertex 4) K}
      (hp : p.vars ⊆ S) (hq : q.vars ⊆ S) : (p - q).vars ⊆ S := fun y hy ↦
    (Finset.mem_union.mp (vars_sub_subset (p := p) (q := q) hy)).elim (fun h ↦ hp h) (fun h ↦ hq h)
  have hH₀v : H₀.vars ⊆ P.vars.erase t := hvars_sub (by simp)
  have hH₁v : H₁.vars ⊆ P.vars.erase t := hsub_vars (hvars_sub (by simp)) hH₀v
  have hB₀v : B₀.vars ⊆ (P.vars.erase t).erase u :=
    (hvars_sub (by simp)).trans (Finset.erase_subset_erase u hH₀v)
  have hB₁v : B₁.vars ⊆ (P.vars.erase t).erase u :=
    hsub_vars ((hvars_sub (by simp)).trans (Finset.erase_subset_erase u hH₀v)) hB₀v
  have hA₀v : A₀.vars ⊆ (P.vars.erase t).erase u :=
    (hvars_sub (by simp)).trans (Finset.erase_subset_erase u hH₁v)
  have hA₁v : A₁.vars ⊆ (P.vars.erase t).erase u :=
    hsub_vars ((hvars_sub (by simp)).trans (Finset.erase_subset_erase u hH₁v)) hA₀v
  have not_u {G : MvPolynomial (Vertex 4) K} (hG : G.vars ⊆ (P.vars.erase t).erase u) :
      u ∉ G.vars := fun h ↦ Finset.notMem_erase _ _ (hG h)
  have not_t {G : MvPolynomial (Vertex 4) K} (hG : G.vars ⊆ (P.vars.erase t).erase u) :
      t ∉ G.vars := fun h ↦ Finset.notMem_erase _ _ (Finset.mem_of_mem_erase (hG h))
  have deg0 {w : Vertex 4} {G : MvPolynomial (Vertex 4) K} (hw : w ∉ G.vars) : G.degreeOf w = 0 := by
    by_contra hne; exact hw (mem_vars_iff_degreeOf_ne_zero.mpr hne)
  have hdegt : P.degreeOf t = 1 :=
    le_antisymm (hMA t) (Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp (hFS t)))
  have hDne : A₀ * B₁ - A₁ * B₀ ≠ 0 :=
    splitDet_ne_zero_of_irreducible hu
      (deg0 (not_u hA₀v)) (deg0 (not_u hA₁v)) (deg0 (not_u hB₀v))
      (deg0 (not_t hA₀v)) (deg0 (not_t hA₁v)) (deg0 (not_t hB₀v)) (deg0 (not_t hB₁v))
      hR hIrr hdegt (hFS u)
  have hDv : (A₀ * B₁ - A₁ * B₀).vars ⊆ P.vars.erase t := by
    refine hsub_vars ?_ ?_
    · intro y hy
      rcases Finset.mem_union.mp (vars_mul A₀ B₁ hy) with h | h
      · exact Finset.mem_of_mem_erase (hA₀v h)
      · exact Finset.mem_of_mem_erase (hB₁v h)
    · intro y hy
      rcases Finset.mem_union.mp (vars_mul A₁ B₀ hy) with h | h
      · exact Finset.mem_of_mem_erase (hA₁v h)
      · exact Finset.mem_of_mem_erase (hB₀v h)
  have hpderiv_u : pderiv u P = A₁ * X t + B₁ := by
    conv_lhs => rw [hR]
    simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
      pderiv_eq_zero_of_notMem_vars (not_u hA₀v),
      pderiv_eq_zero_of_notMem_vars (not_u hA₁v),
      pderiv_eq_zero_of_notMem_vars (not_u hB₀v),
      pderiv_eq_zero_of_notMem_vars (not_u hB₁v),
      Pi.single_eq_same, Pi.single_eq_of_ne hu.symm]
    ring
  refine ⟨A₀ * B₁ - A₁ * B₀, hDne, hDv, fun f hs ↦ ?_⟩
  have hev_top (G : MvPolynomial (Vertex 4) K) (hG : t ∉ G.vars) (y : K) :
      eval (update f t y) G = eval f G := CubeType.eval_update_of_notMem_vars hG f y
  have hval (y : K) : polyFn P (update f t y) =
      (eval f A₀ + eval f A₁ * f u) * y + (eval f B₀ + eval f B₁ * f u) := by
    conv_lhs => rw [polyFn, hR]
    simp only [map_add, map_mul, eval_X, update_self, update_of_ne hu,
      hev_top _ (not_t hA₀v), hev_top _ (not_t hA₁v),
      hev_top _ (not_t hB₀v), hev_top _ (not_t hB₁v)]
  have hslope_eq : slope4 (polyFn P) f = eval f A₀ + eval f A₁ * f u := by
    rw [slope4, hval 1, hval 0]; ring
  have hsolve_eq : solve4 (polyFn P) f = -(eval f B₀ + eval f B₁ * f u) / slope4 (polyFn P) f := by
    rw [solve4, hval 0]; ring
  have hD_eval_f : eval f (A₀ * B₁ - A₁ * B₀) = eval f A₀ * eval f B₁ - eval f A₁ * eval f B₀ := by
    rw [map_sub, map_mul, map_mul]
  rw [hpderiv_u, map_add, map_mul, eval_X, update_self,
    hev_top _ (not_t hA₁v), hev_top _ (not_t hB₁v), hsolve_eq, hD_eval_f]
  field_simp [hs]
  rw [hslope_eq]
  ring

/-! ### Corner-reversal combinatorics and slope identity -/

private theorem vertexComplement_insertNth (i : Fin 5) (b : Bool) (v : Vertex 4) :
    vertexComplement (Fin.insertNth i b v) = Fin.insertNth i (!b) (vertexComplement v) := by
  funext k
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
  · simp [vertexComplement]
  · simp [vertexComplement]

private theorem slope4_complementPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (f : Vertex 4 → K) :
    slope4 (polyFn (complementPoly P)) f =
      eval (fun v ↦ f (vertexComplement v)) (pderiv bot4V P) := by
  have hupd (y : K) : (fun v ↦ update f top4V y (vertexComplement v)) =
      update (fun v ↦ f (vertexComplement v)) bot4V y := by
    funext v
    by_cases hv : v = bot4V
    · subst hv; simp
    · have hne : vertexComplement v ≠ top4V := by
        intro h
        apply hv
        have := congrArg vertexComplement h
        simpa using this
      rw [update_of_ne hv, update_of_ne hne]
  have hlin := eval_update_of_degreeOf_le_one (hMA bot4V) (fun v ↦ f (vertexComplement v)) 1
  simp only [slope4, polyFn_complementPoly, hupd]
  dsimp only [polyFn]
  rw [hlin]
  ring

private theorem weight_vertexComplement_five (x : Vertex 5) :
    weight (vertexComplement x) + weight x = 5 :=
  weight_vertexComplement x

private theorem weight_gt_one_of_initial_comp (w : InitialVertex 4) :
    2 ≤ weight (vertexComplement w.val) := by
  have h := weight_vertexComplement_five w.val
  have hw := w.2
  omega

private theorem initial_comp_of_weight_ge_two {x : Vertex 5} (hx : 2 ≤ weight x) :
    weight (vertexComplement x) < 4 := by
  have h := weight_vertexComplement_five x
  omega

private theorem weight_pos_of_ne_bot4V {v : Vertex 4} (hv : v ≠ bot4V) : 0 < weight v := by
  by_contra h0
  apply hv
  funext i
  by_contra hi
  have htrue : v i = true := by cases hvi : v i <;> simp_all [bot4V]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ v j = true) := by simp [htrue]
  have hpos : 0 < weight v := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

private theorem eq_insertNth_true_bot4V_of_weight_one {x : Vertex 5} (hx : weight x = 1) :
    ∃ i : Fin 5, x = Fin.insertNth i true bot4V := by
  have hcard : (Finset.univ.filter (fun m : Fin 5 ↦ x m = true)).card = 1 := hx
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, ?_⟩
  funext k
  obtain hki | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
  · rw [hki]
    have hmem : i ∈ Finset.univ.filter (fun m : Fin 5 ↦ x m = true) := by rw [hi]; simp
    simpa using (Finset.mem_filter.mp hmem).2
  · have hne : i.succAbove j ≠ i := Fin.succAbove_ne i j
    have hnot : i.succAbove j ∉ Finset.univ.filter (fun m : Fin 5 ↦ x m = true) := by
      rw [hi]; simp [hne]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hnot
    simpa [bot4V] using hnot

private theorem eq_bot5V_of_weight_zero {x : Vertex 5} (hx : weight x = 0) :
    x = Fin.insertNth (0 : Fin 5) false bot4V := by
  funext k
  have h0 : (Finset.univ.filter (fun i : Fin 5 ↦ x i = true)) = ∅ :=
    Finset.card_eq_zero.mp hx
  have hnot : k ∉ Finset.univ.filter (fun i : Fin 5 ↦ x i = true) := by rw [h0]; simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hnot
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove (0 : Fin 5) k
  · simpa using hnot
  · simpa [bot4V] using hnot

/-! ### Transcendence-degree injectivity helper -/

/-- If `b : ι → E` (`ι` finite) generates `E = FractionRing (MvPolynomial ι K)` as a field
over `K`, then `aeval b : MvPolynomial ι K →ₐ[K] E` is injective. -/
private theorem aeval_injective_of_adjoin_eq_top {ι : Type} [Finite ι]
    (b : ι → FractionRing (MvPolynomial ι K))
    (htop : IntermediateField.adjoin K (Set.range b) = ⊤) :
    Function.Injective (MvPolynomial.aeval b : MvPolynomial ι K →ₐ[K]
      FractionRing (MvPolynomial ι K)) := by
  classical
  let R0 := MvPolynomial ι K
  let E := FractionRing R0
  let Sub : Subalgebra K E := Algebra.adjoin K (Set.range b)
  have halg : Algebra.IsAlgebraic Sub E := by
    refine ⟨fun x ↦ ?_⟩
    have hxM : x ∈ IntermediateField.adjoin K (Set.range b) := by rw [htop]; trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hxM
    by_cases hv0 : v = 0
    · subst hv0; simp [isAlgebraic_zero]
    · refine ⟨Polynomial.C ⟨v, hv⟩ * Polynomial.X - Polynomial.C ⟨u, hu⟩, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (fun p : Polynomial Sub ↦ p.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero, one_ne_zero, ↓reduceIte, sub_zero] at h1
        exact hv0 (congrArg Subtype.val h1)
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change (v : E) * (u / v) - u = 0
        rw [mul_div_cancel₀ u hv0, sub_self]
  have htr_R0 : Algebra.trdeg K R0 = Cardinal.lift #ι := MvPolynomial.trdeg_of_isDomain
  have htr_le : Algebra.trdeg K R0 ≤ Algebra.trdeg K E :=
    trdeg_le_of_injective (IsScalarTower.toAlgHom K R0 E)
      (IsFractionRing.injective R0 E)
  have hle : Cardinal.lift #ι ≤ Cardinal.lift (Algebra.trdeg K E) := by
    simpa [htr_R0] using Cardinal.lift_le.mpr htr_le
  have hbasis : IsTranscendenceBasis K b :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (R := K) (A := E) b hle
  exact hbasis.1

/-! ### Main reversal theorem (`REV`) -/

/-- Generic face regularity and corner reversal (`REV`): over an infinite field, for any
irreducible, full-support, multiaffine polynomial `P` on the four-cube, `Consistent5 (polyFn P)`
implies `Consistent5 (polyFn (complementPoly P))`. -/
theorem consistent5_complementPoly [Infinite K] {P : MvPolynomial (Cube.Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P)
    (hc : Consistent5 (polyFn P)) :
    Consistent5 (polyFn (complementPoly P)) := by
  classical
  have hQP := multiAffine4_polyFn hMA
  set Q : MvPolynomial (Cube.Vertex 4) K := complementPoly P with hQdef
  have hQMA : IsMultiAffine Q := isMultiAffine_complementPoly hMA
  have hQIrr : Irreducible Q := irreducible_complementPoly hIrr
  have hQFS : FullSupport Q := fullSupport_complementPoly hFS
  have hQQ := multiAffine4_polyFn hQMA
  have hGA_P : GenericAgree4 (polyFn P) :=
    genericAgree4_of_consistent5_of_irreducible_any_support hMA hIrr hc
  obtain ⟨hH, hcrossP⟩ := (genericAgree4_iff hQP).mp hGA_P
  set H : 𝓡 := regPoly4 (polyFn P) with hHdef
  have hregQ : regPoly4 (polyFn Q) ≠ 0 :=
    regPoly4_ne_zero_of_irreducible_top hQMA hQIrr (hQFS top4V)
  -- It suffices to prove every crossPoly4 (polyFn Q) i 0 = 0
  suffices hcrossQ : ∀ i : Fin 5, crossPoly4 (polyFn Q) i 0 = 0 by
    exact consistent5_of_genericAgree4 hQQ ((genericAgree4_iff hQQ).mpr ⟨hregQ, hcrossQ⟩)
  -- Work in L = Localization.Away H and E = FractionRing 𝓡
  let L := Localization.Away H
  have hpow_le : Submonoid.powers H ≤ nonZeroDivisors 𝓡 := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hH)
  have : IsDomain L := IsLocalization.isDomain_localization hpow_le
  -- Evaluation homomorphism L →+* K at any point a with eval a H ≠ 0
  let evalLoc : ∀ (a : Cube.InitialData 4 K), eval a H ≠ 0 → (L →+* K) := fun a ha ↦
    IsLocalization.Away.lift H (g := MvPolynomial.eval a) (isUnit_iff_ne_zero.mpr ha)
  have hevalLoc_alg : ∀ (a : Cube.InitialData 4 K) (ha : eval a H ≠ 0) (p : 𝓡),
      evalLoc a ha (algebraMap 𝓡 L p) = eval a p := fun a ha p ↦
    IsLocalization.Away.lift_eq H (isUnit_iff_ne_zero.mpr ha) p
  have hloc_zero : ∀ u : L, (∀ (a : Cube.InitialData 4 K) (ha : eval a H ≠ 0),
      evalLoc a ha u = 0) → u = 0 := by
    intro u hu
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hpu⟩ := IsLocalization.surj (Submonoid.powers H) u
    dsimp only at hpu
    have hp0 : p = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hH fun a ha ↦ ?_
      have h1 := congrArg (evalLoc a ha) hpu
      rw [map_mul, hevalLoc_alg a ha, hevalLoc_alg a ha, hu a ha, zero_mul] at h1
      exact h1.symm
    rw [hp0, map_zero] at hpu
    have hunit : IsUnit (algebraMap 𝓡 L (H ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit H).pow n
    exact (hunit.mul_left_eq_zero).mp hpu
  -- Units for lowerA4 j and upperA4 0 in L
  have hdvd_low : ∀ j : Fin 5, lowerA4 (polyFn P) j ∣ H := fun j ↦
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  have hdvd_up0 : upperA4 (polyFn P) 0 ∣ H :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ 0)) _
  let invLow (j : Fin 5) : L := ((IsLocalization.Away.isUnit_of_dvd H (hdvd_low j)).unit⁻¹ : Lˣ)
  let invUp0 : L := ((IsLocalization.Away.isUnit_of_dvd H hdvd_up0).unit⁻¹ : Lˣ)
  have hmul_invLow (j : Fin 5) : algebraMap 𝓡 L (lowerA4 (polyFn P) j) * invLow j = 1 :=
    (IsLocalization.Away.isUnit_of_dvd H (hdvd_low j)).mul_val_inv
  have hmul_invUp0 : algebraMap 𝓡 L (upperA4 (polyFn P) 0) * invUp0 = 1 :=
    (IsLocalization.Away.isUnit_of_dvd H hdvd_up0).mul_val_inv
  have heval_invLow (a : Cube.InitialData 4 K) (ha : eval a H ≠ 0) (j : Fin 5) :
      evalLoc a ha (invLow j) = (eval a (lowerA4 (polyFn P) j))⁻¹ := by
    have h1 := congrArg (evalLoc a ha) (hmul_invLow j)
    rw [map_mul, hevalLoc_alg a ha, map_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have heval_invUp0 (a : Cube.InitialData 4 K) (ha : eval a H ≠ 0) :
      evalLoc a ha invUp0 = (eval a (upperA4 (polyFn P) 0))⁻¹ := by
    have h1 := congrArg (evalLoc a ha) hmul_invUp0
    rw [map_mul, hevalLoc_alg a ha, map_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  -- Rational completed five-cube zLoc in L
  let zLoc : Vertex 5 → L := fun x ↦
    if h3 : weight x < 4 then algebraMap 𝓡 L (X ⟨x, h3⟩)
    else if weight x = 4 then
      -(algebraMap 𝓡 L (lowerB4 (polyFn P) (missCoord x))) * invLow (missCoord x)
    else
      -(algebraMap 𝓡 L (upperB4 (polyFn P) 0)) * invUp0
  have heval_zLoc : ∀ (a : Cube.InitialData 4 K) (ha : eval a H ≠ 0) (x : Vertex 5),
      evalLoc a ha (zLoc x) = fill4 (polyFn P) a x := by
    intro a ha x
    have hreg := (eval_regPoly4_ne_zero_iff hQP a).mp ha
    rcases weight_cases x with h3 | h4 | h5
    · simp only [zLoc, h3, dite_true, hevalLoc_alg a ha, eval_X]
      exact (fill4_extends (polyFn P) a ⟨x, h3⟩).symm
    · have hne : x ≠ top5V := fun h ↦ by rw [h, weight_top5] at h4; omega
      have hz : zLoc x =
          -(algebraMap 𝓡 L (lowerB4 (polyFn P) (missCoord x))) * invLow (missCoord x) := by
        simp [zLoc, h4]
      rw [hz, map_mul, map_neg, hevalLoc_alg a ha, heval_invLow a ha,
        eval_lowerB4 hQP, eval_lowerA4 hQP, fill4, update_of_ne hne]
      simp [ext1, h4, lowerVal4, solve4, lower4_update_top, div_eq_mul_inv]
    · subst h5
      have hz : zLoc top5V = -(algebraMap 𝓡 L (upperB4 (polyFn P) 0)) * invUp0 := by
        simp [zLoc, weight_top5]
      rw [hz, map_mul, map_neg, hevalLoc_alg a ha, heval_invUp0 a ha,
        fill4, update_self, top4_eq_cert hQP a hreg.1 0, div_eq_mul_inv]
  -- Helper: evalLoc commutes with aeval over K
  have heval_aeval {σ : Type} (a : Cube.InitialData 4 K) (ha : eval a H ≠ 0)
      (g : σ → L) (G : MvPolynomial σ K) :
      evalLoc a ha (MvPolynomial.aeval g G) = eval (fun v ↦ evalLoc a ha (g v)) G := by
    have hcomp : (evalLoc a ha).comp (algebraMap K L) = RingHom.id K := by
      ext c
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply K 𝓡 L, hevalLoc_alg a ha]
      simp
    change evalLoc a ha (eval₂ (algebraMap K L) g G) = eval₂ (RingHom.id K) _ G
    rw [hom_eval₂, hcomp]
  -- All 10 face equations of P hold for zLoc in L
  have hfacesLoc : ∀ (i : Fin 5) (b : Bool),
      MvPolynomial.aeval (fun v ↦ zLoc (Fin.insertNth i b v)) P = 0 := by
    intro i b
    refine hloc_zero _ fun a ha ↦ ?_
    rw [heval_aeval a ha]
    have hreg := (eval_regPoly4_ne_zero_iff hQP a).mp ha
    have hagree : Agree4 (polyFn P) a :=
      (agree4_iff_cross_eval hQP ha).mpr fun k ↦ by rw [hcrossP k, map_zero]
    have hsat := (satisfiesFaces_of_agree4 hQP hreg hagree (fun _ ↦ ())).2 i b
    simpa only [heval_zLoc a ha, polyFn] using hsat
  -- All 10 bot4V-derivatives of P on the 10 faces of zLoc are nonzero in L
  obtain ⟨D, hD0, hDv, hD_eval⟩ := exists_botDetPoly hMA hIrr hFS
  have htD : top4V ∉ D.vars := fun h ↦ Finset.notMem_erase _ _ (hDv h)
  let dLow (j : Fin 5) : L :=
    MvPolynomial.aeval (fun v ↦ zLoc (Fin.insertNth j false v)) (pderiv bot4V P)
  let dUp (i : Fin 5) : L :=
    MvPolynomial.aeval (fun v ↦ zLoc (Fin.insertNth i true v)) (pderiv bot4V P)
  have hdLow_ne : ∀ j : Fin 5, dLow j ≠ 0 := by
    intro j h0
    let pullD : 𝓡 := MvPolynomial.aeval (lowerVec4 0 j) D
    have hev_pullD (a : Cube.InitialData 4 K) : eval a pullD = eval (lower4 a j) D := by
      rw [CubeType.eval_aeval_eq, eval_lowerVec4, map_zero, lower4_update_top]
    have hpullD0 : pullD ≠ 0 := by
      obtain ⟨f, hf⟩ := CubeType.exists_eval_ne_zero_iff.mpr hD0
      intro hp0
      have := congrArg (MvPolynomial.eval (fun w : InitialVertex 4 ↦ f (Fin.removeNth j w.val))) hp0
      rw [map_zero, hev_pullD] at this
      apply hf
      rw [← CubeType.eval_update_of_notMem_vars htD f 0, ← lower4_removeNth j f,
        CubeType.eval_update_of_notMem_vars htD]
      exact this
    obtain ⟨a, haHD⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hH hpullD0)
    rw [map_mul, hev_pullD] at haHD
    have haH : eval a H ≠ 0 := left_ne_zero_of_mul haHD
    have haD : eval (lower4 a j) D ≠ 0 := right_ne_zero_of_mul haHD
    have hreg := (eval_regPoly4_ne_zero_iff hQP a).mp haH
    have hface_low : (fun v ↦ fill4 (polyFn P) a (Fin.insertNth j false v)) =
        update (lower4 a j) top4V (solve4 (polyFn P) (lower4 a j)) := by
      rw [lowerFace_eq (fill4_extends (polyFn P) a) j]
      have hne : Fin.insertNth j false top4V ≠ top5V := fun h ↦
        Bool.false_ne_true ((insertNth_eq_top5_iff j false top4V).1 h).1
      rw [fill4, update_of_ne hne, ext1_lowerTop, lowerVal4]
    have hzero := congrArg (evalLoc a haH) h0
    dsimp only [dLow] at hzero
    rw [map_zero, heval_aeval a haH] at hzero
    simp only [heval_zLoc a haH, hface_low, hD_eval (lower4 a j) (hreg.1 j)] at hzero
    exact div_ne_zero haD (hreg.1 j) hzero
  have hdUp_ne : ∀ i : Fin 5, dUp i ≠ 0 := by
    intro i h0
    obtain ⟨a, haH, -, haD⟩ :=
      exists_lowerRegular_upper_eval_ne_zero_of_irreducible_anyDeg hMA hIrr (hFS top4V) i D H
        hD0 hDv hH
    have hreg := (eval_regPoly4_ne_zero_iff hQP a).mp haH
    have hagree : Agree4 (polyFn P) a :=
      (agree4_iff_cross_eval hQP haH).mpr fun k ↦ by rw [hcrossP k, map_zero]
    have hface_up : (fun v ↦ fill4 (polyFn P) a (Fin.insertNth i true v)) =
        update (upper4 (polyFn P) a i) top4V (solve4 (polyFn P) (upper4 (polyFn P) a i)) := by
      have hoff : ∀ x, x ≠ top5V → fill4 (polyFn P) a x = ext1 (polyFn P) a x :=
        fun x hx ↦ update_of_ne hx _ _
      rw [upperFace_eq hoff i, fill4, update_self, ← hagree i, top4]
    have hzero := congrArg (evalLoc a haH) h0
    dsimp only [dUp] at hzero
    rw [map_zero, heval_aeval a haH] at hzero
    simp only [heval_zLoc a haH, hface_up, hD_eval (upper4 (polyFn P) a i) (hreg.2 i)] at hzero
    exact div_ne_zero haD (hreg.2 i) hzero
  -- Product of all 10 bot4V-derivatives is nonzero in L
  let Pprod : L := (∏ j : Fin 5, dLow j) * ∏ i : Fin 5, dUp i
  have hPprod : Pprod ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hdLow_ne j)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdUp_ne i)
  -- Reversed boundary coordinates bLoc in L
  let bLoc : InitialVertex 4 → L := fun w ↦ zLoc (vertexComplement w.val)
  -- Show aeval bLoc (crossPoly4 (polyFn Q) i 0) = 0 in L for every i
  have hcrossLoc : ∀ i : Fin 5, MvPolynomial.aeval bLoc (crossPoly4 (polyFn Q) i 0) = 0 := by
    intro i
    have hmul0 : MvPolynomial.aeval bLoc (crossPoly4 (polyFn Q) i 0) * Pprod = 0 := by
      refine hloc_zero _ fun a haH ↦ ?_
      rw [map_mul]
      by_cases hPproda : evalLoc a haH Pprod = 0
      · rw [hPproda, mul_zero]
      · have hPproda' : evalLoc a haH (∏ j : Fin 5, dLow j) *
            evalLoc a haH (∏ k : Fin 5, dUp k) ≠ 0 := by
          simpa only [Pprod, map_mul] using hPproda
        have hdLow_a : ∀ j : Fin 5, evalLoc a haH (dLow j) ≠ 0 := by
          intro j
          have h1 := left_ne_zero_of_mul hPproda'
          rw [map_prod, Finset.prod_ne_zero_iff] at h1
          exact h1 j (Finset.mem_univ j)
        have hdUp_a : ∀ k : Fin 5, evalLoc a haH (dUp k) ≠ 0 := by
          intro k
          have h1 := right_ne_zero_of_mul hPproda'
          rw [map_prod, Finset.prod_ne_zero_iff] at h1
          exact h1 k (Finset.mem_univ k)
        have hregP := (eval_regPoly4_ne_zero_iff hQP a).mp haH
        have hagreeP : Agree4 (polyFn P) a :=
          (agree4_iff_cross_eval hQP haH).mpr fun k ↦ by rw [hcrossP k, map_zero]
        let F : Vertex 5 → K := fill4 (polyFn P) a
        have hFsat : SatisfiesFaces (equation (polyFn P)) (fun _ ↦ ()) F :=
          (satisfiesFaces_of_agree4 hQP hregP hagreeP (fun _ ↦ ())).2
        let Fρ : Vertex 5 → K := fun x ↦ F (vertexComplement x)
        let ba : InitialData 4 K := fun w ↦ Fρ w.val
        have hba_eq : (fun w ↦ evalLoc a haH (bLoc w)) = ba :=
          funext fun w ↦ heval_zLoc a haH (vertexComplement w.val)
        have hFρsat : SatisfiesFaces (equation (polyFn Q)) (fun _ ↦ ()) Fρ := by
          intro k b
          show polyFn Q (fun v ↦ Fρ (Fin.insertNth k b v)) = 0
          rw [hQdef, polyFn_complementPoly]
          have harg : (fun v ↦ Fρ (Fin.insertNth k b (vertexComplement v))) =
              (fun v ↦ F (Fin.insertNth k (!b) v)) := by
            funext v
            simp only [Fρ, vertexComplement_insertNth, vertexComplement_involutive]
          rw [harg]
          exact hFsat k (!b)
        have hlowQ : ∀ j : Fin 5, slope4 (polyFn Q) (lower4 ba j) ≠ 0 := by
          intro j
          have hface := lowerFace_eq (f := Fρ) (a := ba) (fun _ ↦ rfl) j
          have hsl : slope4 (polyFn Q) (lower4 ba j) =
              slope4 (polyFn Q) (fun v ↦ Fρ (Fin.insertNth j false v)) := by
            rw [hface, slope4_update_top]
          rw [hsl, hQdef, slope4_complementPoly hMA]
          have harg : (fun v ↦ Fρ (Fin.insertNth j false (vertexComplement v))) =
              (fun v ↦ F (Fin.insertNth j true v)) := by
            funext v
            simp only [Fρ, vertexComplement_insertNth, vertexComplement_involutive, Bool.not_false]
          rw [harg]
          have hdj := hdUp_a j
          dsimp only [dUp] at hdj
          rw [heval_aeval a haH] at hdj
          simpa only [heval_zLoc a haH] using hdj
        have hFρ_low (j : Fin 5) : Fρ (Fin.insertNth j false top4V) = lowerVal4 (polyFn Q) ba j := by
          have h' : polyFn Q (fun v ↦ Fρ (Fin.insertNth j false v)) = 0 := hFρsat j false
          rw [lowerFace_eq (fun _ ↦ rfl) j] at h'
          exact (solve4_spec hQQ _ (hlowQ j) _).1 h'
        have hFρ_off : ∀ x, x ≠ top5V → Fρ x = ext1 (polyFn Q) ba x := by
          intro x hx
          rcases weight_cases x with h3 | h4 | h5
          · exact (ext1_of_lt (polyFn Q) ba ⟨x, h3⟩).symm
          · rw [eq_insertNth_missCoord x h4, hFρ_low, ext1_lowerTop]
          · exact absurd h5 hx
        have hupQ : ∀ k : Fin 5, slope4 (polyFn Q) (upper4 (polyFn Q) ba k) ≠ 0 := by
          intro k
          have hface := upperFace_eq hFρ_off k
          have hsl : slope4 (polyFn Q) (upper4 (polyFn Q) ba k) =
              slope4 (polyFn Q) (fun v ↦ Fρ (Fin.insertNth k true v)) := by
            rw [hface, slope4_update_top]
          rw [hsl, hQdef, slope4_complementPoly hMA]
          have harg : (fun v ↦ Fρ (Fin.insertNth k true (vertexComplement v))) =
              (fun v ↦ F (Fin.insertNth k false v)) := by
            funext v
            simp only [Fρ, vertexComplement_insertNth, vertexComplement_involutive, Bool.not_true]
          rw [harg]
          have hdk := hdLow_a k
          dsimp only [dLow] at hdk
          rw [heval_aeval a haH] at hdk
          simpa only [heval_zLoc a haH] using hdk
        have hregQ_ba : ForwardRegular4 (polyFn Q) ba := ⟨hlowQ, hupQ⟩
        have hagreeQ_ba : Agree4 (polyFn Q) ba :=
          (agree4_of_satisfiesFaces hQQ hregQ_ba (fun _ ↦ rfl) hFρsat).1
        have hcross_ba : eval ba (crossPoly4 (polyFn Q) i 0) = 0 :=
          (agree4_iff_cross_eval hQQ ((eval_regPoly4_ne_zero_iff hQQ ba).mpr hregQ_ba)).mp
            hagreeQ_ba i
        rw [heval_aeval a haH, hba_eq, hcross_ba, zero_mul]
    exact (mul_eq_zero.mp hmul0).resolve_right hPprod
  -- Pass from L = Localization.Away H to E = FractionRing 𝓡
  let E := FractionRing 𝓡
  have hH_unitE : IsUnit (algebraMap 𝓡 E H) :=
    isUnit_iff_ne_zero.mpr (by
      intro h0
      exact hH ((IsFractionRing.injective 𝓡 E) (h0.trans (map_zero _).symm)))
  let ιLE : L →ₐ[K] E :=
    IsLocalization.Away.liftAlgHom H (f := IsScalarTower.toAlgHom K 𝓡 E) hH_unitE
  have hιLE_alg (p : 𝓡) : ιLE (algebraMap 𝓡 L p) = algebraMap 𝓡 E p :=
    IsLocalization.Away.lift_eq H hH_unitE p
  have hιLE_inj : Function.Injective ιLE := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hpu⟩ := IsLocalization.surj (Submonoid.powers H) u
    have h1 := congrArg ιLE hpu
    rw [map_mul, hu, zero_mul, hιLE_alg] at h1
    have hp0 : p = 0 := IsFractionRing.injective 𝓡 E (h1.symm.trans (map_zero _).symm)
    rw [hp0, map_zero] at hpu
    have hunit : IsUnit (algebraMap 𝓡 L (H ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit H).pow n
    exact (hunit.mul_left_eq_zero).mp hpu
  let zE : Vertex 5 → E := fun x ↦ ιLE (zLoc x)
  let bE : InitialVertex 4 → E := fun w ↦ ιLE (bLoc w)
  have hιLE_aeval {σ : Type} (g : σ → L) (G : MvPolynomial σ K) :
      ιLE (MvPolynomial.aeval g G) = MvPolynomial.aeval (fun v ↦ ιLE (g v)) G := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hfacesE : ∀ (i : Fin 5) (b : Bool),
      MvPolynomial.aeval (fun v ↦ zE (Fin.insertNth i b v)) P = 0 := by
    intro i b
    have h := congrArg ιLE (hfacesLoc i b)
    rwa [hιLE_aeval, map_zero] at h
  have hdUpE_ne : ∀ i : Fin 5,
      MvPolynomial.aeval (fun v ↦ zE (Fin.insertNth i true v)) (pderiv bot4V P) ≠ 0 := by
    intro i h0
    apply hdUp_ne i
    exact hιLE_inj (by dsimp only [dUp]; rw [hιLE_aeval, h0, map_zero])
  have hdLowE_ne : ∀ j : Fin 5,
      MvPolynomial.aeval (fun v ↦ zE (Fin.insertNth j false v)) (pderiv bot4V P) ≠ 0 := by
    intro j h0
    apply hdLow_ne j
    exact hιLE_inj (by dsimp only [dLow]; rw [hιLE_aeval, h0, map_zero])
  -- Split P = P₀ + X bot4V * pderiv bot4V P with bot4V ∉ P₀.vars, (pderiv bot4V P).vars
  set P₀ : MvPolynomial (Vertex 4) K := aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V 0) P
  have hP₀_not : bot4V ∉ P₀.vars := by
    intro h
    have := CubeType.vars_aeval_update_subset bot4V (0 : MvPolynomial (Vertex 4) K) P h
    simp at this
  have hP₁_not : bot4V ∉ (pderiv bot4V P).vars := by
    intro h
    have hdeg := mem_vars_iff_degreeOf_ne_zero.mp h
    have : (pderiv bot4V P).degreeOf bot4V = 0 := by
      have hma := hMA bot4V
      by_contra hne
      have hne_poly : pderiv bot4V P ≠ 0 := by
        intro h0; rw [h0, degreeOf_zero] at hne; exact hne rfl
      have hsupp_ne : (pderiv bot4V P).support.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hne_poly)
      obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup (pderiv bot4V P).support hsupp_ne
        (fun m ↦ m bot4V)
      have hmpos : 0 < m bot4V := by
        rw [← hsup, ← degreeOf_eq_sup]
        exact Nat.pos_of_ne_zero hne
      have hcoeff : (pderiv bot4V P).coeff m ≠ 0 := mem_support_iff.mp hm
      rw [coeff_pderiv] at hcoeff
      have hPcoeff : P.coeff (m + Finsupp.single bot4V 1) ≠ 0 := left_ne_zero_of_mul hcoeff
      have hle := monomial_le_degreeOf bot4V (mem_support_iff.mpr hPcoeff)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
      omega
    exact hdeg this
  have hP_bot_split : P = P₀ + X bot4V * pderiv bot4V P := by
    have hsplit := (CubeType.affIn_of_degreeOf_le_one (hMA bot4V)).eq_coef
    have hpderiv_eq : pderiv bot4V P =
        aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V 1) P - P₀ := by
      have hdiff := congrArg (pderiv bot4V) hsplit
      have h0_zero : pderiv bot4V P₀ = 0 := pderiv_eq_zero_of_notMem_vars hP₀_not
      have h1_not : bot4V ∉ (aeval (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) bot4V 1) P - P₀).vars := by
        intro h
        rcases Finset.mem_union.mp (vars_sub_subset (p := _) (q := P₀) h) with h1 | h2
        · have := CubeType.vars_aeval_update_subset bot4V (1 : MvPolynomial (Vertex 4) K) P h1
          simp at this
        · exact hP₀_not h2
      have h1_zero := pderiv_eq_zero_of_notMem_vars h1_not
      rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_same, h0_zero, h1_zero] at hdiff
      simp only [zero_add, smul_eq_mul, mul_one, mul_zero] at hdiff
      exact hdiff
    rwa [← hpderiv_eq] at hsplit
  -- Show M = IntermediateField.adjoin K (Set.range bE) contains every algebraMap 𝓡 E (X w)
  let M : IntermediateField K E := IntermediateField.adjoin K (Set.range bE)
  have hmem_aeval : ∀ (f : Vertex 4 → E) (G : MvPolynomial (Vertex 4) K),
      (∀ v ∈ G.vars, f v ∈ M) → MvPolynomial.aeval f G ∈ M := by
    intro f G hG
    rw [G.as_sum, map_sum]
    refine M.sum_mem fun m hm ↦ ?_
    rw [aeval_monomial]
    refine M.mul_mem (M.algebraMap_mem _) ?_
    refine M.prod_mem fun v hv ↦ M.pow_mem ?_ (m v)
    exact hG v ((mem_vars_iff_mem_support _).mpr ⟨m, hm, hv⟩)
  have hzE_mem_ge2 : ∀ x : Vertex 5, 2 ≤ weight x → zE x ∈ M := by
    intro x hx
    have hlt : weight (vertexComplement x) < 4 := initial_comp_of_weight_ge_two hx
    let w' : InitialVertex 4 := ⟨vertexComplement x, hlt⟩
    have hEq : zE x = bE w' := by
      simp [zE, bE, bLoc, w']
    rw [hEq]
    exact IntermediateField.subset_adjoin K (Set.range bE) ⟨w', rfl⟩
  have hzE_mem_w1 : ∀ x : Vertex 5, weight x = 1 → zE x ∈ M := by
    intro x hx
    obtain ⟨i, rfl⟩ := eq_insertNth_true_bot4V_of_weight_one hx
    let f : Vertex 4 → E := fun v ↦ zE (Fin.insertNth i true v)
    have hf_ne : ∀ v : Vertex 4, v ≠ bot4V → f v ∈ M := by
      intro v hv
      refine hzE_mem_ge2 _ ?_
      have hpos := weight_pos_of_ne_bot4V hv
      have hw : weight (Fin.insertNth i true v) = 1 + weight v := by
        simp [Cube.CountingCompletion.weight_insertNth]
      omega
    have hP₀M : MvPolynomial.aeval f P₀ ∈ M :=
      hmem_aeval f P₀ fun v hv ↦ hf_ne v (fun h ↦ hP₀_not (h ▸ hv))
    have hP₁M : MvPolynomial.aeval f (pderiv bot4V P) ∈ M :=
      hmem_aeval f (pderiv bot4V P) fun v hv ↦ hf_ne v (fun h ↦ hP₁_not (h ▸ hv))
    have hface := hfacesE i true
    conv_lhs at hface => rw [hP_bot_split]
    rw [map_add, map_mul, aeval_X] at hface
    have hne : MvPolynomial.aeval f (pderiv bot4V P) ≠ 0 := hdUpE_ne i
    have hsol : f bot4V = -(MvPolynomial.aeval f P₀) / MvPolynomial.aeval f (pderiv bot4V P) := by
      rw [eq_div_iff hne]
      linear_combination hface
    change f bot4V ∈ M
    rw [hsol]
    exact M.div_mem (M.neg_mem hP₀M) hP₁M
  have hzE_mem_w0 : ∀ x : Vertex 5, weight x = 0 → zE x ∈ M := by
    intro x hx
    rw [eq_bot5V_of_weight_zero hx]
    let f : Vertex 4 → E := fun v ↦ zE (Fin.insertNth (0 : Fin 5) false v)
    have hf_ne : ∀ v : Vertex 4, v ≠ bot4V → f v ∈ M := by
      intro v hv
      have hpos := weight_pos_of_ne_bot4V hv
      have hw : weight (Fin.insertNth (0 : Fin 5) false v) = weight v := by
        rw [Cube.CountingCompletion.weight_insertNth]
        simp
      by_cases h1 : weight v = 1
      · exact hzE_mem_w1 _ (by omega)
      · exact hzE_mem_ge2 _ (by omega)
    have hP₀M : MvPolynomial.aeval f P₀ ∈ M :=
      hmem_aeval f P₀ fun v hv ↦ hf_ne v (fun h ↦ hP₀_not (h ▸ hv))
    have hP₁M : MvPolynomial.aeval f (pderiv bot4V P) ∈ M :=
      hmem_aeval f (pderiv bot4V P) fun v hv ↦ hf_ne v (fun h ↦ hP₁_not (h ▸ hv))
    have hface := hfacesE 0 false
    conv_lhs at hface => rw [hP_bot_split]
    rw [map_add, map_mul, aeval_X] at hface
    have hne : MvPolynomial.aeval f (pderiv bot4V P) ≠ 0 := hdLowE_ne 0
    have hsol : f bot4V = -(MvPolynomial.aeval f P₀) / MvPolynomial.aeval f (pderiv bot4V P) := by
      rw [eq_div_iff hne]
      linear_combination hface
    change f bot4V ∈ M
    rw [hsol]
    exact M.div_mem (M.neg_mem hP₀M) hP₁M
  have hX_mem : ∀ w : InitialVertex 4, algebraMap 𝓡 E (X w) ∈ M := by
    intro w
    have heq : algebraMap 𝓡 E (X w) = zE w.val := by
      simp only [zE, zLoc, w.2, dite_true, hιLE_alg]
    rw [heq]
    by_cases h0 : weight w.val = 0
    · exact hzE_mem_w0 w.val h0
    · by_cases h1 : weight w.val = 1
      · exact hzE_mem_w1 w.val h1
      · exact hzE_mem_ge2 w.val (by omega)
  have hR0_mem : ∀ p : 𝓡, algebraMap 𝓡 E p ∈ M := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : algebraMap 𝓡 E (C c) = algebraMap K E c := by
        rw [IsScalarTower.algebraMap_apply K 𝓡 E]; rfl
      rw [this]
      exact M.algebraMap_mem c
    | add p q hp hq =>
      rw [map_add]; exact M.add_mem hp hq
    | mul_X p w ih =>
      rw [map_mul]; exact M.mul_mem ih (hX_mem w)
  have hMtop : M = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨p, ⟨q, hq⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors 𝓡) x
    dsimp only
    rw [IsFractionRing.mk'_eq_div]
    exact M.div_mem (hR0_mem p) (hR0_mem q)
  have hinj_bE : Function.Injective (MvPolynomial.aeval bE : 𝓡 →ₐ[K] E) :=
    aeval_injective_of_adjoin_eq_top bE hMtop
  intro i
  apply hinj_bE
  rw [map_zero]
  have h := congrArg ιLE (hcrossLoc i)
  rwa [hιLE_aeval, map_zero] at h

/-- Corner reversal preserves `QuadricCandidate` over every infinite field. -/
theorem quadricCandidate_complementPoly [Infinite K] {P : MvPolynomial (Cube.Vertex 4) K}
    (h : QuadricCandidate P) : QuadricCandidate (complementPoly P) where
  irreducible := irreducible_complementPoly h.irreducible
  fullSupport := fullSupport_complementPoly h.fullSupport
  multiAffine := isMultiAffine_complementPoly h.multiAffine
  degLeTwo := by rw [totalDegree_complementPoly]; exact h.degLeTwo
  consistent := consistent5_complementPoly h.irreducible h.fullSupport h.multiAffine h.consistent

end GenericFaceRegularity

end IntegrableSystems.BHCC.Quadric
