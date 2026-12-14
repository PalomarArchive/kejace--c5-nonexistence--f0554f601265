module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.N0SharedNV

/-!
# Theorem A⁺⁺ of lane L8y: `y₀` dead on `T₀` forces `P ≡ 0` on `T₀` (`TripleDeadY0Zero`)

Dossier `docs/conjectures/o1-level-inf-l8y.md`, §§2, 2d. Placement `F`: `a₀₂ = a₀₃ = a₀₄`
(`fCollapse5`). Upper `0` lies on `T₀ = {u₁ = u₂ = u₃}`, lower `1` on `Block3(0)`, lowers `2, 3, 4` on
`N₀`, lower `0` and upper `1` are free.

* `clearedCollapseUpper_eq_zero_of_dead_direction` (engine): a vertex `e` in lowers `m₀, r₁` only, in
  neither upper `m₀` nor upper `r₁`, alive at its slot of lower `m₀`; if the direction `[A : B]` at the
  profile of upper `m₀` does not depend on its slot of `Z_{r₁}`, and upper `r₁` has a nonzero cleared
  Wronskian at its slot of `Z_{m₀}`, then upper `m₀` is degenerate.
* Theorem A.1 (`f_upper0_degenerate`): if `y₀` is dead on `T₀`, upper `0` is degenerate on `F`
  (`e = {2,3,4}`, slot `y₀` of lowers `0` and `1`; upper `1` is dense).
* `hypTripleDeadY0Zero : HypTripleDeadY0Zero K` (Theorem A⁺⁺): the four-lower sweep of upper `0` on
  `T₀` (`rename_topAB_eq_zero_of_sweep4_collapse`) by `[5] ∖ {0, k}` at the slots `y₀` of lowers
  `k = 2, 3, 4` (alive on `N₀`, Theorem E) and, for lower `1`, by `{2,3,4}` at `y₀` if `y₀` is alive on
  `Block3(0)` and by `∅` at `b` otherwise (`b` is then alive, Theorem D.2). This replaces the dominance
  argument of Theorem A.2.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section TripleDeadY0Zero

variable {K : Type*} [Field K]

/-! ## 1. The dead-direction engine -/

/-- **Dead-direction rule.** -/
theorem clearedCollapseUpper_eq_zero_of_dead_direction [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    {m₀ r₁ : Fin 5} (hr : r₁ ≠ m₀) (e : InitialVertex 4)
    (he1 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₁ true u.1) < 4),
      φ ⟨Fin.insertNth r₁ true u.1, hw⟩ ≠ e)
    (he2 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth m₀ true u.1) < 4),
      φ ⟨Fin.insertNth m₀ true u.1, hw⟩ ≠ e)
    (hZe : ∀ k : Fin 5, k ≠ m₀ → k ≠ r₁ → ∀ u : NonTop4, φ (lowerInitSub k u) ≠ e)
    (sW : NonTop4) (hWiff : ∀ u : NonTop4, φ (lowerInitSub m₀ u) = e ↔ u = sW)
    (hdir : ∀ (a : InitialData 4 K) (x : K),
      eval (update (collapseUpperProf P φ a m₀) (upSlot m₀ r₁) x) (topBSub P) *
          eval (collapseUpperProf P φ a m₀) (topASub P) =
        eval (collapseUpperProf P φ a m₀) (topBSub P) *
          eval (update (collapseUpperProf P φ a m₀) (upSlot m₀ r₁) x) (topASub P))
    (hA : ∀ k : Fin 5, rename φ (lowerA4 (polyFn P) k) ≠ 0)
    (hWm : rename (φ ∘ lowerInitSub m₀) (wronskianSub P sW) ≠ 0)
    (hWr₁ : clearedUpperW P φ r₁ (upSlot r₁ m₀) ≠ 0) :
    clearedCollapseUpper P φ m₀ (topASub P) = 0 ∧
      clearedCollapseUpper P φ m₀ (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  set σ1 := upSlot r₁ m₀ with hσ1
  set τ := upSlot m₀ r₁ with hτ
  have key (R : MvPolynomial NonTop4 K) (hRdeg : ∀ v, R.degreeOf v ≤ 1)
      (hR : clearedCollapseUpper P φ m₀ R ≠ 0)
      (hRab : ∀ g : NonTop4 → K, eval g R ≠ 0 → eval g (topASub P) ≠ 0 ∨ eval g (topBSub P) ≠ 0) :
      False := by
    let Gp : MvPolynomial (InitialVertex 4) K :=
      (∏ k : Fin 5, rename φ (lowerA4 (polyFn P) k)) *
        rename (φ ∘ lowerInitSub m₀) (wronskianSub P sW) * clearedCollapseUpper P φ m₀ R *
        clearedUpperW P φ r₁ σ1
    have hGp : Gp ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA k) hWm) hR) hWr₁
    obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hGp
    have hsplit (b : InitialData 4 K) (hb : eval b Gp ≠ 0) :
        (∀ k : Fin 5, eval (b ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) ∧
        eval (b ∘ φ ∘ lowerInitSub m₀) (wronskianSub P sW) ≠ 0 ∧
        eval (collapseUpperProf P φ b m₀) R ≠ 0 ∧
        eval (collapseUpperProf P φ b r₁) (wronskianSub P σ1) ≠ 0 := by
      dsimp only [Gp] at hb
      rw [map_mul, map_mul, map_mul, map_prod] at hb
      have h123 := (mul_ne_zero_iff.mp hb).1
      have h12 := (mul_ne_zero_iff.mp h123).1
      have hlow (k : Fin 5) : eval (b ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := by
        have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h12).1) k (Finset.mem_univ k)
        rwa [eval_rename] at h1
      refine ⟨hlow, ?_, ?_, ?_⟩
      · have h1 := (mul_ne_zero_iff.mp h12).2
        rwa [eval_rename] at h1
      · have h1 := (mul_ne_zero_iff.mp h123).2
        rw [eval_clearedCollapseUpper_erase φ m₀ R hRdeg b (fun k _ ↦ hlow k)] at h1
        exact right_ne_zero_of_mul h1
      · have h1 := (mul_ne_zero_iff.mp hb).2
        rw [eval_clearedUpperW hMA φ r₁ σ1 b (fun k _ ↦ hlow k)] at h1
        exact right_ne_zero_of_mul h1
    obtain ⟨hlow, hWa, hRa, hW1a⟩ := hsplit a ha
    set T : Set K := {t : K | eval (update a e t) Gp = 0}ᶜ with hT
    have hTinf : T.Infinite := (finite_bad_line Gp a e ha).infinite_compl
    set p1 := collapseUpperProf P φ a r₁ with hp1
    set p2 := collapseUpperProf P φ a m₀ with hp2
    set α := eval p2 (topASub P)
    set β := eval p2 (topBSub P)
    have hZfun (t : K) : lowerZ P φ (update a e t) =
        update (update (lowerZ P φ a) r₁ (lowerZ P φ (update a e t) r₁)) m₀
          (lowerZ P φ (update a e t) m₀) := by
      funext k
      by_cases hk : k = m₀
      · subst hk; rw [update_self]
      · rw [update_of_ne hk]
        by_cases hk1 : k = r₁
        · subst hk1; rw [update_self]
        · rw [update_of_ne hk1]
          exact lowerZ_update_of_not_mem hMA φ a k e t (hZe k hk hk1)
    have hprof1 (t : K) : collapseUpperProf P φ (update a e t) r₁ =
        update p1 σ1 (lowerZ P φ (update a e t) m₀) := by
      rw [collapseUpperProf_eq_sweepProf, hZfun, sweepProf_update_data_of_not_up φ a r₁ _ e t he1,
        sweepProf_update φ a r₁ _ hr.symm, sweepProf_update_self, hp1,
        collapseUpperProf_eq_sweepProf, update_self]
    have hprof2 (t : K) : collapseUpperProf P φ (update a e t) m₀ =
        update p2 τ (lowerZ P φ (update a e t) r₁) := by
      rw [collapseUpperProf_eq_sweepProf, hZfun, sweepProf_update_data_of_not_up φ a m₀ _ e t he2,
        sweepProf_update_self, sweepProf_update φ a m₀ _ hr, hp2, collapseUpperProf_eq_sweepProf,
        update_of_ne hr, update_self]
    -- the relation at a good `t`
    have hstep (t : K) (ht : t ∈ T) :
        eval (update p1 σ1 (lowerZ P φ (update a e t) m₀)) (topASub P) * β -
          eval (update p1 σ1 (lowerZ P φ (update a e t) m₀)) (topBSub P) * α = 0 := by
      have htG : eval (update a e t) Gp ≠ 0 := ht
      obtain ⟨hlowt, -, hRt, -⟩ := hsplit _ htG
      have hc := cross_at h φ r₁ m₀ (update a e t) hlowt
      rw [hprof1, hprof2] at hc
      rw [hprof2] at hRt
      have hd := hdir a (lowerZ P φ (update a e t) r₁)
      rw [← hp2] at hd
      rcases hRab _ hRt with hA2 | hB2
      · refine mul_left_cancel₀ hA2 ?_
        linear_combination
          (-eval (update p1 σ1 (lowerZ P φ (update a e t) m₀)) (topASub P)) * hd + α * hc
      · refine mul_left_cancel₀ hB2 ?_
        linear_combination β * hc -
          eval (update p1 σ1 (lowerZ P φ (update a e t) m₀)) (topBSub P) * hd
    have fA := eval_update_of_degreeOf_le_one (hAdeg σ1) p1
    have fB := eval_update_of_degreeOf_le_one (hBdeg σ1) p1
    let Rp : Polynomial K :=
      (Polynomial.C (MvPolynomial.eval (update p1 σ1 0) (topASub P)) +
          Polynomial.C (MvPolynomial.eval p1 (pderiv σ1 (topASub P))) * Polynomial.X) *
        Polynomial.C β -
      (Polynomial.C (MvPolynomial.eval (update p1 σ1 0) (topBSub P)) +
          Polynomial.C (MvPolynomial.eval p1 (pderiv σ1 (topBSub P))) * Polynomial.X) *
        Polynomial.C α
    have hRp (Y : K) : Rp.eval Y =
        eval (update p1 σ1 Y) (topASub P) * β - eval (update p1 σ1 Y) (topBSub P) * α := by
      simp only [Rp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [fA Y, fB Y]; ring
    have hinj : Set.InjOn (fun t : K ↦ lowerZ P φ (update a e t) m₀) T := by
      intro t ht t' ht' heq
      exact lowerZ_update_inj hMA φ a m₀ e sW hWiff hWa ((hsplit _ ht).1 m₀) ((hsplit _ ht').1 m₀)
        heq
    have hR0 : Rp = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot Rp ((hTinf.image hinj).mono fun Y hY ↦ ?_)
      obtain ⟨t, ht, rfl⟩ := hY
      show Rp.eval _ = 0
      rw [hRp]; exact hstep t ht
    have hR1 := hRp 1
    have hRz := hRp 0
    rw [hR0, Polynomial.eval_zero] at hR1 hRz
    have gA := fA (p1 σ1)
    have gB := fB (p1 σ1)
    have gA1 := fA 1
    have gB1 := fB 1
    rw [update_eq_self] at gA gB
    set A0 := eval (update p1 σ1 0) (topASub P)
    set B0 := eval (update p1 σ1 0) (topBSub P)
    set A' := eval p1 (pderiv σ1 (topASub P))
    set B' := eval p1 (pderiv σ1 (topBSub P))
    have h0' : A0 * β - B0 * α = 0 := by linear_combination -hRz
    have h1' : A' * β - B' * α = 0 := by
      linear_combination -hR1 + hRz - β * gA1 + α * gB1
    apply hW1a
    rw [wronskianSub, map_sub, map_mul, map_mul]
    rcases hRab _ hRa with hA2 | hB2
    · refine mul_left_cancel₀ hA2 ?_
      linear_combination (α * A') * gB - (α * B') * gA - A' * h0' + A0 * h1'
    · refine mul_left_cancel₀ hB2 ?_
      linear_combination (β * A') * gB - (β * B') * gA + B0 * h1' - B' * h0'
  by_contra hnd
  have hnd' : clearedCollapseUpper P φ m₀ (topASub P) ≠ 0 ∨
      clearedCollapseUpper P φ m₀ (topBSub P) ≠ 0 := by
    by_contra hc; push Not at hc; exact hnd hc
  rcases hnd' with hX | hX
  · exact key _ hAdeg hX fun _ hg ↦ Or.inl hg
  · exact key _ hBdeg hX fun _ hg ↦ Or.inr hg


/-! ## 2. Placement `F` -/

/-- `Q₅` collapse `a₀₃, a₀₄ ↦ a₀₂` (placement `F`). -/
def fCollapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 3 (by decide) ∨ w = w2Init 0 4 (by decide) then w2Init 0 2 (by decide) else w

theorem f_lower1_fac : ∀ u : NonTop4,
    fCollapse5 (lowerInitSub 1 u) = collEmb fCollapse5 blk0 1 (blk0 u) := by decide

theorem collEmb_f1_injective : Injective (collEmb fCollapse5 blk0 1) := by decide

theorem f_lowerN0_fac : ∀ k : Fin 5, 2 ≤ k.val → ∀ u : NonTop4,
    fCollapse5 (lowerInitSub k u) = collEmb fCollapse5 n0c k (n0c u) := by decide

theorem collEmb_fN0_injective : ∀ k : Fin 5, 2 ≤ k.val →
    Injective (collEmb fCollapse5 n0c k) := by decide

theorem f_lower0_injective : Injective (fun u : NonTop4 ↦ fCollapse5 (lowerInitSub 0 u)) := by
  decide

theorem f_upper1_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4} ↦
      fCollapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1.1, u.2⟩) := by decide

theorem f_upper0_tripleCollapse : ∀ u : NonTop4, tripleCollapse u = u ∨
    ∃ (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth (0 : Fin 5) true (tripleCollapse u).1) < 4),
      fCollapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ =
        fCollapse5 ⟨Fin.insertNth 0 true (tripleCollapse u).1, hw'⟩ := by decide

theorem f_prof0_comp {P : MvPolynomial (Vertex 4) K} (a : InitialData 4 K) :
    collapseUpperProf P fCollapse5 a 0 ∘ tripleCollapse = collapseUpperProf P fCollapse5 a 0 := by
  funext u
  rcases f_upper0_tripleCollapse u with hu | ⟨hw, hw', he⟩
  · rw [comp_apply, hu]
  · rw [comp_apply]; unfold collapseUpperProf
    rw [dif_pos hw, dif_pos hw', he]

theorem f_lowerA_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) : rename fCollapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [rename_lowerA4_eq h.multiAffine]
  by_cases hk0 : k = 0
  · subst hk0
    exact lower_rename_ne_zero_of_inj f_lower0_injective
      (fun h0 ↦ n0c_topASub_ne_zero h (by rw [h0, map_zero]))
  by_cases hk1 : k = 1
  · subst hk1
    exact lower_rename_ne_zero_of_fac f_lower1_fac collEmb_f1_injective (blk0_topASub_ne_zero h)
  have hk2 : 2 ≤ k.val := fin5_two_le k hk0 hk1
  exact lower_rename_ne_zero_of_fac (f_lowerN0_fac k hk2) (collEmb_fN0_injective k hk2)
    (n0c_topASub_ne_zero h)

theorem f_lowerW_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (k : Fin 5) (s : NonTop4) (h1 : k = 1 → rename blk0 (wronskianSub P s) ≠ 0)
    (h2 : 2 ≤ k.val → rename n0c (wronskianSub P s) ≠ 0) :
    rename (fCollapse5 ∘ lowerInitSub k) (wronskianSub P s) ≠ 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    exact lower_rename_ne_zero_of_inj f_lower0_injective
      (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine s)
  by_cases hk1 : k = 1
  · subst hk1
    exact lower_rename_ne_zero_of_fac f_lower1_fac collEmb_f1_injective (h1 rfl)
  have hk2 : 2 ≤ k.val := fin5_two_le k hk0 hk1
  exact lower_rename_ne_zero_of_fac (f_lowerN0_fac k hk2) (collEmb_fN0_injective k hk2) (h2 hk2)

/-- Upper `1` under placement `F` has a nonzero cleared Wronskian at every slot. -/
theorem f_clearedUpperW1_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (u : NonTop4) : clearedUpperW P fCollapse5 1 u ≠ 0 := by
  refine clearedUpperW_ne_zero_of_slots h fCollapse5 1 u ![0, 2, 3, 4] (by decide) (by decide)
    (by decide)
    ![edgeY5 1 0 (by decide), edgeY5 1 2 (by decide), edgeY5 1 3 (by decide),
      edgeY5 1 4 (by decide)] f_upper1_inj (by decide) (by decide)
    ![w3Sub 0, w3Sub 1, w3Sub 1, w3Sub 1] (by decide) (fun _ ↦ f_lowerA_ne_zero h _) ?_
  intro j; fin_cases j
  · exact f_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide)) (fun hk ↦ absurd hk (by decide))
  · exact f_lowerW_ne_zero h 2 _ (fun hk ↦ absurd hk (by decide))
      (fun _ ↦ not_wronskianZeroOnPair_w02_w03 h)
  · exact f_lowerW_ne_zero h 3 _ (fun hk ↦ absurd hk (by decide))
      (fun _ ↦ not_wronskianZeroOnPair_w02_w03 h)
  · exact f_lowerW_ne_zero h 4 _ (fun hk ↦ absurd hk (by decide))
      (fun _ ↦ not_wronskianZeroOnPair_w02_w03 h)

theorem upSlot_zero_one : upSlot 0 1 = w3Sub 0 := by decide

/-- **Theorem A.1 (kernel-checked).** If `y₀` is dead on `T₀`, upper `0` is degenerate under
placement `F`. -/
theorem f_upper0_degenerate [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hy0 : TripleDead P (w3Sub 0)) :
    clearedCollapseUpper P fCollapse5 0 (topASub P) = 0 ∧
      clearedCollapseUpper P fCollapse5 0 (topBSub P) = 0 := by
  have hMA := h.multiAffine
  refine clearedCollapseUpper_eq_zero_of_dead_direction h fCollapse5 (m₀ := 0) (r₁ := 1)
    (by decide) (edgeY5 0 1 (by decide)) (by decide) (by decide) (by decide) (w3Sub 0)
    (by decide) ?_ (f_lowerA_ne_zero h)
    (f_lowerW_ne_zero h 0 _ (fun hk ↦ absurd hk (by decide)) (fun hk ↦ absurd hk (by decide)))
    (f_clearedUpperW1_ne_zero h _)
  intro a x
  have hcv : ∀ y, tripleCollapse y = w3Sub 0 ↔ y = w3Sub 0 := by decide
  set f := collapseUpperProf P fCollapse5 a 0 with hf
  have hfc : f ∘ tripleCollapse = f := f_prof0_comp a
  have hfu : update f (w3Sub 0) x ∘ tripleCollapse = update f (w3Sub 0) x := by
    funext y
    by_cases hy : y = w3Sub 0
    · subst hy; rw [comp_apply, (hcv _).mpr rfl]
    · rw [comp_apply, update_of_ne hy, update_of_ne (fun h' ↦ hy ((hcv y).mp h'))]
      exact congrFun hfc y
  have hi := collapse_indep_of_wronskian_zero hMA hcv hy0 f x
  rw [hfu, hfc] at hi
  rw [upSlot_zero_one]
  exact hi

/-- **Theorem A⁺⁺ (kernel-checked).** If `y₀` is dead on `T₀`, then `P ≡ 0` on `T₀`. -/
theorem hypTripleDeadY0Zero [Infinite K] : HypTripleDeadY0Zero K := by
  intro P h hy0
  have hdeg := f_upper0_degenerate h hy0
  have hN0 (s : Fin 5) (hs : 2 ≤ s.val) :
      rename (fCollapse5 ∘ lowerInitSub s) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    f_lowerW_ne_zero h s _ (fun hk ↦ by subst hk; exact absurd hs (by decide))
      (fun _ ↦ hypN0SharedNV P h)
  by_cases hwall : rename blk0 (wronskianSub P (w3Sub 0)) = 0
  · have hb : rename blk0 (wronskianSub P bSub) ≠ 0 := fun hb ↦ hypBlock3DeadY0B P h hwall hb
    exact rename_topAB_eq_zero_of_sweep4_collapse h fCollapse5 0 4 (by decide) ![1, 2, 3]
      (by decide) (by decide) (by decide) (by decide)
      ![emptyInit, edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)] (by decide)
      (edgeY5 0 4 (by decide)) tripleCollapse (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ![bSub, w3Sub 0, w3Sub 0] (by decide) (w3Sub 0) (by decide)
      (f_lowerA_ne_zero h)
      (by
        intro j; fin_cases j
        · exact f_lowerW_ne_zero h 1 _ (fun _ ↦ hb) (fun hk ↦ absurd hk (by decide))
        · exact hN0 2 (by decide)
        · exact hN0 3 (by decide))
      (hN0 4 (by decide)) hdeg
  · exact rename_topAB_eq_zero_of_sweep4_collapse h fCollapse5 0 4 (by decide) ![1, 2, 3]
      (by decide) (by decide) (by decide) (by decide)
      ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)] (by decide)
      (edgeY5 0 4 (by decide)) tripleCollapse (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide) (w3Sub 0) (by decide)
      (f_lowerA_ne_zero h)
      (by
        intro j; fin_cases j
        · exact f_lowerW_ne_zero h 1 _ (fun _ ↦ hwall) (fun hk ↦ absurd hk (by decide))
        · exact hN0 2 (by decide)
        · exact hN0 3 (by decide))
      (hN0 4 (by decide)) hdeg

end TripleDeadY0Zero

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
