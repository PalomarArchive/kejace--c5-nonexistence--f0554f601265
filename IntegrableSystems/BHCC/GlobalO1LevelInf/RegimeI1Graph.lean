module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1GraphPlacement

/-!
# Regime `I₁`: the graph rule (`RegimeI1Graph`, O1 lane L8w)

Kernel-checked proof of `HypRegimeI1GraphRule K` (statement in `RegimeI1Crux`; paper proof in
`docs/conjectures/o1-level-inf-l8t.md` §3.2, written out as Theorem B of draft 1 of the round
`o1-regime-i1-alpha-graph-rule-20261129`).

Setting: an `AllDegCandidate P` in Regime `I₁` with `y₀` alive on `T₀`; suppose `b` is alive too.
The data `d = gData P x` of the graph placement (module `RegimeI1GraphPlacement`) have lower `0`
on the graph locus `Π` (the profiles of upper `1` of `a'` with a free value `c₀`).

1. `alpha_topAB_eq_zero`: the `α`-step of lane L8u, as a standalone statement: `A = B = 0` at those
   profiles wherever `alphaGopen P` does not vanish at `a'`. So lower `0` of `d` is degenerate.
2. `gClr_lower_ne_zero` (uses `b` alive): every lower `j ≠ 0` of `d` is a generic point: no nonzero
   `Q` vanishes on it. Lower `1` consists of parameters; lower `j ≥ 2` has one entry `Z_j(a')`,
   moved by `a'_∅` at the alive slot `b` of lower `j` of `a'`.
3. `gClr_upper0_ne_zero`: the cleared Wronskian of upper `0` of `d` at the slot of `Z₄` does not
   vanish identically. Lowers `1, 2, 3` of `d` are swept by `c₀`, `a'_{013}`, `a'_{012}`. The last
   two are dead slots (`y₃`, `y₂`) of the lowers of `a'`, so they move one entry of `d` only.
4. `false_of_graphRule`: the pointwise `c₀` lemma (`wronskian_upperSubst_eq_zero_of_lowerAB_zero`,
   `j₀ = 0`, `i = 1`) gives `W_{y₀} = 0` at the profile of upper `1` of `d`, and that profile is
   dense (sweeps by `a'_{1jk}` at the alive slot `y₀` of the lowers of `a'`, and by `d_{0jk}`), so
   `W_{y₀}(P) ≡ 0`, against `wronskianSub_ne_zero`.

`hypRegimeI1GraphRule` assembles this; with `hypRegimeI1AlphaRule` (lane L8u),
`gapRegimeI1_of_crux : HypRegimeI1Crux K → GapRegimeI1 K`.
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

section RegimeI1Graph

variable {K : Type*} [Field K]

/-! ## 0. Facts on `T₀` -/

theorem rename_lowerA4_ne_zero_of_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hy0 : TripleAlive P (w3Sub 0)) {m : Fin 5} (hm : m ≠ 0) :
    rename diagCollapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
  have hAT : rename tripleCollapse (topASub P) ≠ 0 :=
    topASub_ne_zero_of_tripleAlive hMA (by decide) hy0
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
  rw [lowerA4_eq_rename_topASub hMA, rename_rename]
  exact rename_ne_zero_of_factor (diagCollapse5_lower_succ j) (tripleEmb_injective j) hAT

theorem rename_lowerW_ne_zero {P : MvPolynomial (Vertex 4) K} {m : Fin 5} (hm : m ≠ 0)
    {s : NonTop4} (hs : TripleAlive P s) :
    rename (diagCollapse5 ∘ lowerInitSub m) (wronskianSub P s) ≠ 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
  exact rename_ne_zero_of_factor (diagCollapse5_lower_succ j) (tripleEmb_injective j) hs

theorem eval_lowerW_eq_zero_of_dead {P : MvPolynomial (Vertex 4) K} {m : Fin 5} (hm : m ≠ 0)
    {s : NonTop4} (hs : TripleDead P s) (a : InitialData 4 K) :
    eval (a ∘ diagCollapse5 ∘ lowerInitSub m) (wronskianSub P s) = 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
  have h0 : rename (diagCollapse5 ∘ lowerInitSub (Fin.succ j)) (wronskianSub P s) = 0 := by
    rw [rename_comp_eq_rename_rename (diagCollapse5_lower_succ j),
      show rename tripleCollapse (wronskianSub P s) = 0 from hs, map_zero]
  have h1 := congrArg (MvPolynomial.eval a) h0
  rwa [eval_rename, map_zero] at h1

theorem aRen_ne_zero {Q : MvPolynomial (InitialVertex 4) K} (hQ : Q ≠ 0) : aRen Q ≠ 0 :=
  fun h0 ↦ hQ (rename_injective _ Sum.inl_injective (by rw [aRen] at h0; rw [h0, map_zero]))

theorem gDen_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hy0 : TripleAlive P (w3Sub 0)) : gDen P ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun m hm ↦ aRen_ne_zero (rename_lowerA4_ne_zero_of_y0 hMA hy0
    (by revert m; decide))

/-- A dead slot does not move a top of `a'`. -/
theorem lowerZ_update_of_dead [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (a : InitialData 4 K) {m : Fin 5} (hm : m ≠ 0) (e : InitialVertex 4)
    (t : K) {s : NonTop4} (hiff : ∀ u : NonTop4, diagCollapse5 (lowerInitSub m u) = e ↔ u = s)
    (hs : TripleDead P s) (hA : eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0)
    (hA' : eval (update a e t ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0) :
    lowerZ P diagCollapse5 (update a e t) m = lowerZ P diagCollapse5 a m :=
  lowerZ_update_of_wronskian_eq_zero hMA diagCollapse5 a m e t s hiff
    (eval_lowerW_eq_zero_of_dead hm hs a) hA hA'

/-! ## 1. The `α`-step (lane L8u), as a standalone statement -/

/-- The open set of the `α`-step. -/
def alphaGopen (P : MvPolynomial (Vertex 4) K) : MvPolynomial (InitialVertex 4) K :=
  clearedUpperW P diagCollapse5 0 bSub *
    (∏ j : Fin 4, rename diagCollapse5 (lowerA4 (polyFn P) j.succ)) *
    ∏ j : Fin 4, shiftE0 (rename diagCollapse5 (lowerA4 (polyFn P) j.succ))

theorem alphaGopen_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : TripleAlive P (w3Sub 0)) : alphaGopen P ≠ 0 := by
  classical
  have hMA := h.multiAffine
  have hlowA (m : Fin 5) (hm : m ≠ 0) := rename_lowerA4_ne_zero_of_y0 hMA hy0 hm
  have hGup : clearedUpperW P diagCollapse5 0 bSub ≠ 0 := by
    let P4 : MvPolynomial (InitialVertex 4) K :=
      (∏ j : Fin 4, rename diagCollapse5 (lowerA4 (polyFn P) j.succ)) *
        ∏ j : Fin 4, rename (diagCollapse5 ∘ lowerInitSub j.succ) (wronskianSub P (w3Sub 0))
    have hP4 : P4 ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlowA _ (Fin.succ_ne_zero j))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ rename_lowerW_ne_zero (Fin.succ_ne_zero j) hy0)
    obtain ⟨b, hb⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP4
    dsimp only [P4] at hb
    rw [map_mul, map_prod, map_prod] at hb
    have hb1 (j : Fin 4) : eval (b ∘ diagCollapse5) (lowerA4 (polyFn P) j.succ) ≠ 0 := by
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1) j (Finset.mem_univ j)
      rwa [eval_rename] at h1
    have hb2 (j : Fin 4) : eval (b ∘ diagCollapse5 ∘ lowerInitSub j.succ)
        (wronskianSub P (w3Sub 0)) ≠ 0 := by
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).2) j (Finset.mem_univ j)
      rwa [eval_rename] at h1
    exact clearedUpperW_ne_zero_of_sweep4 h diagCollapse5 0 bSub (fun j : Fin 4 ↦ j.succ)
      (Fin.succ_injective 4) (fun j ↦ Fin.succ_ne_zero j) (by decide)
      (fun j : Fin 4 ↦ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm) diagCollapse5_upper0_inj
      (by decide) (by decide) b hb1
      (fun j ↦ exists_nc_of_wronskian_at_slot hMA diagCollapse5 j.succ _ (w3Sub 0)
        (diagCollapse5_lower_y0_iff j) b (hb2 j))
  exact mul_ne_zero (mul_ne_zero hGup (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      hlowA _ (Fin.succ_ne_zero j)))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ shiftE0_ne_zero (hlowA _ (Fin.succ_ne_zero j)))

/-- **The `α`-step.** At every point of `alphaGopen`, `A` and `B` vanish at the profile of
upper `i ≠ 0` with the slot of `Z₀` set to any `c₀` (proof of lane L8u, `false_of_alphaData`). -/
theorem alpha_topAB_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) {i : Fin 5} (hi : i ≠ 0)
    (a : InitialData 4 K) (ha : eval a (alphaGopen P) ≠ 0) (c₀ : K) :
    eval (update (collapseUpperProf P diagCollapse5 a i) (upSlot i 0) c₀) (topASub P) = 0 ∧
      eval (update (collapseUpperProf P diagCollapse5 a i) (upSlot i 0) c₀) (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hdead (m : Fin 5) (hm : m ≠ 0) (a : InitialData 4 K) :
      eval (a ∘ diagCollapse5 ∘ lowerInitSub m) (wronskianSub P (w1Sub 0)) = 0 :=
    eval_lowerW_eq_zero_of_dead hm (tripleDead_u0_of_inRegimeI1 hMA hI1) a
  have hGopen : eval a (clearedUpperW P diagCollapse5 0 bSub) ≠ 0 ∧
      (∀ m : Fin 5, m ≠ 0 → eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0) ∧
      (∀ m : Fin 5, m ≠ 0 → eval (update a (w1Init 0) (a (w1Init 0) + 1) ∘ diagCollapse5)
        (lowerA4 (polyFn P) m) ≠ 0) := by
    unfold alphaGopen at ha
    rw [map_mul, map_mul, map_prod, map_prod] at ha
    refine ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2) j
        (Finset.mem_univ j)
      rwa [eval_rename] at h1
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).2) j (Finset.mem_univ j)
      rwa [eval_shiftE0, eval_rename] at h1
  obtain ⟨hGa, hlo, hlo'⟩ := hGopen
  set a' := update a (w1Init 0) (a (w1Init 0) + 1) with ha'
  have hZ : lowerZ P diagCollapse5 a' = lowerZ P diagCollapse5 a := by
    funext m
    by_cases hm : m = 0
    · subst hm; unfold lowerZ
      rw [(lower0_degenerate_of_inRegimeI1 hMA hI1 a').1,
        (lower0_degenerate_of_inRegimeI1 hMA hI1 a).1, div_zero, div_zero]
    · exact lowerZ_update_of_wronskian_eq_zero hMA diagCollapse5 a m (w1Init 0) _ (w1Sub 0)
        (diagCollapse5_lower_eq_e0_iff m hm) (hdead m hm a) (hlo m hm) (hlo' m hm)
  have hprof_i : collapseUpperProf P diagCollapse5 a' i = collapseUpperProf P diagCollapse5 a i := by
    rw [collapseUpperProf_eq_sweepProf, collapseUpperProf_eq_sweepProf, hZ]
    exact sweepProf_update_data_of_not_up diagCollapse5 a i _ (w1Init 0) _
      (diagCollapse5_upper_ne_e0 i hi)
  have hprof_0 : collapseUpperProf P diagCollapse5 a' 0 =
      update (collapseUpperProf P diagCollapse5 a 0) bSub (a (w1Init 0) + 1) := by
    rw [collapseUpperProf_eq_sweepProf, collapseUpperProf_eq_sweepProf, hZ]
    exact sweepProf_update_data_of_up diagCollapse5 a 0 _ (w1Init 0) _ bSub
      weight_insertNth_bSub diagCollapse5_upper0_eq_e0_iff
  set p := collapseUpperProf P diagCollapse5 a 0 with hp
  have hp_b : p bSub = a (w1Init 0) := by
    rw [hp]; unfold collapseUpperProf
    rw [dif_pos weight_insertNth_bSub,
      (diagCollapse5_upper0_eq_e0_iff bSub weight_insertNth_bSub).mpr rfl]
  have hlo0 (m : Fin 5) (hm : m ≠ 0) : eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0 :=
    hlo m hm
  have hWb : eval p (wronskianSub P bSub) ≠ 0 := by
    rw [eval_clearedUpperW hMA diagCollapse5 0 bSub a hlo0] at hGa
    exact right_ne_zero_of_mul hGa
  have hUA : eval (a ∘ diagCollapse5) (upperA4 (polyFn P) 0) =
      (∏ m ∈ Finset.univ.erase 0, eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) m)) *
        eval p (topASub P) :=
    eval_upperA4_of_lowerA4_ne_zero hMA (a ∘ diagCollapse5) 0 hlo0
  have hUB : eval (a ∘ diagCollapse5) (upperB4 (polyFn P) 0) =
      (∏ m ∈ Finset.univ.erase 0, eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) m)) *
        eval p (topBSub P) :=
    eval_upperB4_of_lowerA4_ne_zero hMA (a ∘ diagCollapse5) 0 hlo0
  have hUA' : eval (a' ∘ diagCollapse5) (upperA4 (polyFn P) 0) =
      (∏ m ∈ Finset.univ.erase 0, eval (a' ∘ diagCollapse5) (lowerA4 (polyFn P) m)) *
        eval (collapseUpperProf P diagCollapse5 a' 0) (topASub P) :=
    eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ diagCollapse5) 0 hlo'
  have hUB' : eval (a' ∘ diagCollapse5) (upperB4 (polyFn P) 0) =
      (∏ m ∈ Finset.univ.erase 0, eval (a' ∘ diagCollapse5) (lowerA4 (polyFn P) m)) *
        eval (collapseUpperProf P diagCollapse5 a' 0) (topBSub P) :=
    eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ diagCollapse5) 0 hlo'
  rw [hprof_0] at hUA' hUB'
  have hPr : (∏ m ∈ Finset.univ.erase 0, eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlo m (Finset.mem_erase.mp hm).1
  have hPr' : (∏ m ∈ Finset.univ.erase 0, eval (a' ∘ diagCollapse5) (lowerA4 (polyFn P) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlo' m (Finset.mem_erase.mp hm).1
  have eA' := eval_update_of_degreeOf_le_one (P := topASub P)
    (degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) bSub)
    p (a (w1Init 0) + 1)
  have eB' := eval_update_of_degreeOf_le_one (P := topBSub P)
    (degreeOf_restrictNonTop_le hMA bSub) p (a (w1Init 0) + 1)
  have eA := eval_update_of_degreeOf_le_one (P := topASub P)
    (degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) bSub)
    p (p bSub)
  have eB := eval_update_of_degreeOf_le_one (P := topBSub P)
    (degreeOf_restrictNonTop_le hMA bSub) p (p bSub)
  rw [update_eq_self, hp_b] at eA eB
  have hdet : eval (a ∘ diagCollapse5) (upperA4 (polyFn P) 0) *
        eval (a' ∘ diagCollapse5) (upperB4 (polyFn P) 0) -
      eval (a' ∘ diagCollapse5) (upperA4 (polyFn P) 0) *
        eval (a ∘ diagCollapse5) (upperB4 (polyFn P) 0) ≠ 0 := by
    have key : eval (a ∘ diagCollapse5) (upperA4 (polyFn P) 0) *
          eval (a' ∘ diagCollapse5) (upperB4 (polyFn P) 0) -
        eval (a' ∘ diagCollapse5) (upperA4 (polyFn P) 0) *
          eval (a ∘ diagCollapse5) (upperB4 (polyFn P) 0) =
        -((∏ m ∈ Finset.univ.erase 0, eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) m)) *
          (∏ m ∈ Finset.univ.erase 0, eval (a' ∘ diagCollapse5) (lowerA4 (polyFn P) m))) *
          eval p (wronskianSub P bSub) := by
      rw [hUA, hUB, hUA', hUB', wronskianSub, map_sub, map_mul, map_mul]
      linear_combination
        ((∏ m ∈ Finset.univ.erase 0, eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) m)) *
          (∏ m ∈ Finset.univ.erase 0, eval (a' ∘ diagCollapse5) (lowerA4 (polyFn P) m))) *
          (eval p (topASub P) * (eB' - eB) - eval p (topBSub P) * (eA' - eA))
    rw [key]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hPr hPr')) hWb
  exact topAB_eq_zero_of_c0_two_point h diagCollapse5 hi.symm a a'
    (lower0_degenerate_of_inRegimeI1 hMA hI1 a).1 (lower0_degenerate_of_inRegimeI1 hMA hI1 a).2
    (lower0_degenerate_of_inRegimeI1 hMA hI1 a').1 (lower0_degenerate_of_inRegimeI1 hMA hI1 a').2
    (fun j hj _ ↦ hlo j hj) (fun j hj _ ↦ hlo' j hj) hprof_i hdet c₀

/-- **Lower `0` of the graph placement is degenerate.** -/
theorem gData_lower0_degenerate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) (x : GPar → K)
    (hx : eval (aPart x) (alphaGopen P) ≠ 0) :
    eval (gData P x) (lowerA4 (polyFn P) 0) = 0 ∧ eval (gData P x) (lowerB4 (polyFn P) 0) = 0 := by
  rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
    eval_rename, eval_rename, gData_comp_lower0]
  exact alpha_topAB_eq_zero h hI1 (by decide) (aPart x) hx _

/-! ## 2. Two forms of the infinitely-many-values hypothesis -/

/-- Sweeping a top `Z_k(a')` by a vertex `e` of `a'` at an alive slot `s`. -/
theorem hinf_aSweep [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (M : MvPolynomial GPar K) (x : GPar → K) (hM : eval x M ≠ 0) (e : InitialVertex 4)
    (k : Fin 5) (s : NonTop4) (hiff : ∀ u : NonTop4, diagCollapse5 (lowerInitSub k u) = e ↔ u = s)
    (hA : eval (aPart x ∘ diagCollapse5) (lowerA4 (polyFn P) k) ≠ 0)
    (hW : eval (aPart x ∘ diagCollapse5 ∘ lowerInitSub k) (wronskianSub P s) ≠ 0)
    (f : (GPar → K) → K)
    (hf : ∀ t, f (update x (Sum.inl e) t) = lowerZ P diagCollapse5 (aPart (update x (Sum.inl e) t)) k) :
    {y | ∃ t, eval (update x (Sum.inl e) t) M ≠ 0 ∧ f (update x (Sum.inl e) t) = y}.Infinite := by
  refine infinite_image_of_slice M x hM (Sum.inl e) f (aPart x) e
    (rename diagCollapse5 (lowerA4 (polyFn P) k)) (rename diagCollapse5 (lowerB4 (polyFn P) k))
    (by rwa [eval_rename]) (fun t _ _ ↦ ?_) ?_
  · rw [hf, aPart_update_inl]; unfold lowerZ; rw [eval_rename, eval_rename]
  · obtain ⟨t₁, t₂, ht⟩ := exists_nc_of_wronskian_at_slot hMA diagCollapse5 k e s hiff (aPart x) hW
    exact ⟨t₁, t₂, by simpa only [eval_rename] using ht⟩

/-- Sweeping a top `Z_k(d)` by moving one entry `e` of `d`. -/
theorem hinf_dSweep [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (M : MvPolynomial GPar K) (x : GPar → K) (hM : eval x M ≠ 0) (p : GPar) (e : InitialVertex 4)
    (k : Fin 5) (s : NonTop4) (hiff : ∀ u : NonTop4, lowerInitSub k u = e ↔ u = s)
    (hA : eval (gData P x) (lowerA4 (polyFn P) k) ≠ 0)
    (hW : eval (gData P x ∘ lowerInitSub k) (wronskianSub P s) ≠ 0)
    (f : (GPar → K) → K)
    (hf : ∀ t, eval (update x p t) M ≠ 0 →
      f (update x p t) = lowerZ P id (update (gData P x) e t) k) :
    {y | ∃ t, eval (update x p t) M ≠ 0 ∧ f (update x p t) = y}.Infinite := by
  refine infinite_image_of_slice M x hM p f (gData P x) e
    (lowerA4 (polyFn P) k) (lowerB4 (polyFn P) k) hA (fun t ht _ ↦ ?_) ?_
  · rw [hf t ht]; rfl
  · exact exists_nc_of_wronskian_at_slot hMA id k e s hiff (gData P x) hW

/-! ## 3. The lowers of `d` are generic -/

theorem gKind_lower_y0 : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 →
    gKind (lowerInitSub j (w3Sub 0)) = Sum.inr j := by decide

theorem gKind_lower_pure : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → ∀ u : NonTop4, u ≠ w3Sub 0 →
    (gKind (lowerInitSub j u)).isLeft = true := by decide

theorem gKind_lower1_pure : ∀ u : NonTop4, (gKind (lowerInitSub 1 u)).isLeft = true := by decide

private theorem lowPi_inj_aux : ∀ j : Fin 5, ∀ u u' : NonTop4,
    ((gKind (lowerInitSub j u)).isLeft && (gKind (lowerInitSub j u')).isLeft &&
      decide (lowPi j u = lowPi j u')) = true → u = u' := by decide

theorem lowPi_inj (j : Fin 5) (u u' : NonTop4) (hu : (gKind (lowerInitSub j u)).isLeft = true)
    (hu' : (gKind (lowerInitSub j u')).isLeft = true) (h : lowPi j u = lowPi j u') : u = u' :=
  lowPi_inj_aux j u u' (by simp [hu, hu', h])

theorem mem_gS_of : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → j ∈ gS := by decide

theorem lowPi_ne_empty : ∀ j : Fin 5, ∀ u : NonTop4, lowPi j u ≠ Sum.inl emptyInit := by decide

theorem diagCollapse5_lower_empty_iff : ∀ j : Fin 5, j ≠ 0 → ∀ u : NonTop4,
    diagCollapse5 (lowerInitSub j u) = emptyInit ↔ u = bSub := by decide

/-- **Every lower `j ≠ 0` of `d` is generic** (uses `b` alive). -/
theorem gClr_lower_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hy0 : TripleAlive P (w3Sub 0)) (hb : TripleAlive P bSub)
    {j : Fin 5} (hj : j ≠ 0) {Q : MvPolynomial NonTop4 K} (hQ : Q ≠ 0) :
    gClr P (rename (lowerInitSub j) Q) ≠ 0 := by
  classical
  intro h0
  have hvan (x : GPar → K) (hD : eval x (gDen P) ≠ 0) : eval (gData P x ∘ lowerInitSub j) Q = 0 := by
    have h1 := eval_gData_eq_zero_of_gClr h0 hD
    rwa [eval_rename] at h1
  by_cases hj1 : j = 1
  · subst hj1
    refine hQ (eval_zero_of_paramSweep (n := 0) (fun x ↦ gData P x ∘ lowerInitSub 1) (gDen P)
      (gDen_ne_zero hMA hy0) Fin.elim0 (fun a ↦ a.elim0) ∅ (lowPi 1)
      (fun x u _ _ ↦ gData_lower_pure x (gKind_lower1_pure u))
      (fun u u' _ _ _ _ ↦ lowPi_inj 1 u u' (gKind_lower1_pure u) (gKind_lower1_pure u'))
      Fin.elim0 (fun m ↦ m.elim0) (fun i ↦ i.elim0) (fun _ _ m ↦ m.elim0) Q (by simp) hvan)
  · let W : MvPolynomial GPar K := aRen (rename (diagCollapse5 ∘ lowerInitSub j) (wronskianSub P bSub))
    have hW : W ≠ 0 := aRen_ne_zero (rename_lowerW_ne_zero hj hb)
    refine hQ (eval_zero_of_paramSweep (n := 1) (fun x ↦ gData P x ∘ lowerInitSub j)
      (gDen P * W) (mul_ne_zero (gDen_ne_zero hMA hy0) hW) (fun _ ↦ w3Sub 0)
      (fun a b _ ↦ Subsingleton.elim a b) ∅ (lowPi j)
      (fun x u hu _ ↦ gData_lower_pure x (gKind_lower_pure j hj hj1 u (hu 0).symm))
      (fun u u' hu _ hu' _ ↦ lowPi_inj j u u' (gKind_lower_pure j hj hj1 u (hu 0).symm)
        (gKind_lower_pure j hj hj1 u' (hu' 0).symm))
      (fun _ ↦ Sum.inl emptyInit) (fun _ u _ _ ↦ lowPi_ne_empty j u)
      (fun i m him ↦ absurd him (by omega)) (fun x hx m ↦ ?_) Q (by simp)
      (fun x hx ↦ hvan x (left_ne_zero_of_mul (by rwa [map_mul] at hx))))
    rw [map_mul] at hx
    have hD := left_ne_zero_of_mul hx
    have hWx := right_ne_zero_of_mul hx
    dsimp only [W] at hWx
    rw [eval_aRen, eval_rename] at hWx
    have hjS : j ∈ gS := mem_gS_of j hj hj1
    refine hinf_aSweep hMA _ x (by rw [map_mul]; exact hx) emptyInit j bSub
      (diagCollapse5_lower_empty_iff j hj) (by rw [← eval_gLowA]; exact gLowA_ne_zero_of_gDen hD hjS)
      hWx (fun x ↦ (gData P x ∘ lowerInitSub j) (w3Sub 0)) fun t ↦ ?_
    simp only [Function.comp_apply, gData, gKind_lower_y0 j hj hj1]


/-! ## 4. Upper profiles of `d` -/

theorem eval_mul_ne_zero {σ : Type*} {x : σ → K} {a b : MvPolynomial σ K}
    (h : eval x (a * b) ≠ 0) : eval x a ≠ 0 ∧ eval x b ≠ 0 := by
  rw [map_mul] at h; exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

theorem eval_prod_ne_zero {σ : Type*} {n : ℕ} {x : σ → K} {f : Fin n → MvPolynomial σ K}
    (h : eval x (∏ k, f k) ≠ 0) (k : Fin n) : eval x (f k) ≠ 0 := by
  rw [map_prod] at h; exact Finset.prod_ne_zero_iff.mp h k (Finset.mem_univ k)

/-- The sweep engine for the upper profiles of `d`. -/
theorem eval_zero_of_gUpSweep [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (r : Fin 5) {n : ℕ} (sl : Fin n → NonTop4) (hsl : Injective sl)
    (ign : Finset NonTop4) (v : Fin n → GPar)
    (hpure : ∀ u, (∀ m, sl m ≠ u) → u ∉ ign → upPure r u = true)
    (hπ : ∀ u u' : NonTop4,
      (upPure r u && upPure r u' && decide (upPi r u = upPi r u')) = true → u = u')
    (hv : ∀ m u, (∀ m', sl m' ≠ u) → u ∉ ign → upPi r u ≠ v m)
    (htri : ∀ i m : Fin n, i < m → upDepB r (sl i) (v m) = false)
    (M : MvPolynomial GPar K) (hM : M ≠ 0)
    (hinf : ∀ x, eval x M ≠ 0 → ∀ m,
      {y | ∃ t, eval (update x (v m) t) M ≠ 0 ∧ gUp P r (update x (v m) t) (sl m) = y}.Infinite)
    (F : MvPolynomial NonTop4 K)
    (hF : ∀ u ∈ ign, ∀ (g : NonTop4 → K) (c : K), eval (update g u c) F = eval g F)
    (hvan : ∀ x, eval x M ≠ 0 → eval (gUp P r x) F = 0) : F = 0 :=
  eval_zero_of_paramSweep (gUp P r) M hM sl hsl ign (upPi r)
    (fun x u h1 h2 ↦ gUp_pure x (hpure u h1 h2))
    (fun u u' h1 h2 h3 h4 h ↦ hπ u u' (by simp [hpure u h1 h2, hpure u' h3 h4, h])) v hv
    (fun i m him x t _ _ ↦ gUp_update_of_not_dep hMA x t (htri i m him)) hinf F hF hvan

theorem gUp_eq_lowerZ_a {P : MvPolynomial (Vertex 4) K} (x : GPar → K) {r : Fin 5} {u : NonTop4}
    (hw : Cube.weight (Fin.insertNth r true u.1) < 4) {k : Fin 5}
    (hk : gKind ⟨_, hw⟩ = Sum.inr k) : gUp P r x u = lowerZ P diagCollapse5 (aPart x) k := by
  unfold gUp collapseUpperProf
  rw [dif_pos hw]
  simp only [id_eq, gData, hk]

/-- A sweep of a top `Z_k(d)` by a free entry `e` of `d` outside lower `0`. -/
theorem hinf_freeSweep [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (M : MvPolynomial GPar K) (x : GPar → K) (hM : eval x M ≠ 0) (r : Fin 5) (e : InitialVertex 4)
    (k : Fin 5) (hkr : k ≠ r) (s : NonTop4) (hiff : ∀ u : NonTop4, lowerInitSub k u = e ↔ u = s)
    (hk : ∀ w, gKind w = Sum.inl (Sum.inr e) ↔ w = e)
    (hA : eval (gData P x) (lowerA4 (polyFn P) k) ≠ 0)
    (hW : eval (gData P x ∘ lowerInitSub k) (wronskianSub P s) ≠ 0) :
    {y | ∃ t, eval (update x (Sum.inr e) t) M ≠ 0 ∧
      gUp P r (update x (Sum.inr e) t) (upSlot r k) = y}.Infinite :=
  hinf_dSweep hMA M x hM _ e k s hiff hA hW (fun x' ↦ gUp P r x' (upSlot r k)) fun t _ ↦ by
    show collapseUpperProf P id _ r (upSlot r k) = _
    rw [collapseUpperProf_upSlot _ _ _ hkr,
      gData_update_single x t hk (fun m _ ↦ by rw [aPart_update_inr])]

/-! ## 5. Upper `0` of `d` is nondegenerate -/

/-- `a'_{013}`. -/
def gE013 : InitialVertex 4 := edgeY5 2 4 (by decide)
/-- `a'_{012}`. -/
def gE012 : InitialVertex 4 := edgeY5 3 4 (by decide)

theorem gKind_c0_iff : ∀ w, gKind w = Sum.inl (Sum.inr c0V) ↔ w = c0V := by decide
/-- `k` is the parameter `p` (a reducible test). -/
def kindIsParam (k : GPar ⊕ Fin 5) (p : GPar) : Bool :=
  match k with
  | Sum.inl q => gparEqB q p
  | Sum.inr _ => false

theorem gKind_iff_of_bool {p : GPar} {w₀ : InitialVertex 4}
    (h : ∀ w, kindIsParam (gKind w) p = decide (w = w₀)) : ∀ w, gKind w = Sum.inl p ↔ w = w₀ := by
  intro w
  have hw := h w
  unfold kindIsParam at hw
  rcases hk : gKind w with q | m
  · rw [hk] at hw
    simp only at hw
    rw [Sum.inl.injEq, ← gparEqB_iff, hw, decide_eq_true_iff]
  · rw [hk] at hw
    simp only [reduceCtorEq, false_iff]
    intro hw'; rw [hw'] at hw; simp at hw

theorem gKind_e013_iff : ∀ w, gKind w = Sum.inl (Sum.inl gE013) ↔ w = w2Init 1 3 (by decide) :=
  gKind_iff_of_bool (by decide)
theorem gKind_e012_iff : ∀ w, gKind w = Sum.inl (Sum.inl gE012) ↔ w = w2Init 1 2 (by decide) :=
  gKind_iff_of_bool (by decide)
theorem lower1_c0_iff : ∀ u, lowerInitSub 1 u = c0V ↔ u = w3Sub 0 := by decide
theorem lower2_13_iff : ∀ u, lowerInitSub 2 u = w2Init 1 3 (by decide) ↔ u = w2Sub 1 2 (by decide) := by
  decide
theorem lower3_12_iff : ∀ u, lowerInitSub 3 u = w2Init 1 2 (by decide) ↔ u = w2Sub 1 2 (by decide) := by
  decide
theorem dc_lower2_e013 : ∀ u, diagCollapse5 (lowerInitSub 2 u) = gE013 ↔ u = w3Sub 3 := by decide
theorem dc_lower4_e013 : ∀ u, diagCollapse5 (lowerInitSub 4 u) = gE013 ↔ u = w3Sub 2 := by decide
theorem dc_lower3_e013 : ∀ u, diagCollapse5 (lowerInitSub 3 u) ≠ gE013 := by decide
theorem dc_lower2_e012 : ∀ u, diagCollapse5 (lowerInitSub 2 u) ≠ gE012 := by decide
theorem dc_lower3_e012 : ∀ u, diagCollapse5 (lowerInitSub 3 u) = gE012 ↔ u = w3Sub 3 := by decide
theorem dc_lower4_e012 : ∀ u, diagCollapse5 (lowerInitSub 4 u) = gE012 ↔ u = w3Sub 3 := by decide

/-- The sweep slots of upper `0`. -/
def gSl2 : Fin 3 → NonTop4 := ![upSlot 0 1, upSlot 0 2, upSlot 0 3]
/-- The sweep parameters of upper `0`. -/
def gV2 : Fin 3 → GPar := ![Sum.inr c0V, Sum.inl gE013, Sum.inl gE012]

theorem gSl2_inj : Injective gSl2 := by decide
theorem gSl2_pure : ∀ u, (∀ m, gSl2 m ≠ u) → u ∉ ({upSlot 0 4} : Finset NonTop4) →
    upPure 0 u = true := by decide
theorem upPi0_inj : ∀ u u' : NonTop4,
    (upPure 0 u && upPure 0 u' && decide (upPi 0 u = upPi 0 u')) = true → u = u' := by decide
theorem gSl2_hv : ∀ m u, (∀ m', gSl2 m' ≠ u) → u ∉ ({upSlot 0 4} : Finset NonTop4) →
    upPi 0 u ≠ gV2 m := by decide
theorem gSl2_tri : ∀ i m : Fin 3, i < m → upDepB 0 (gSl2 i) (gV2 m) = false := by decide

theorem mem_gS_cases {m : Fin 5} (hm : m ∈ gS) : m = 2 ∨ m = 3 ∨ m = 4 := by
  revert m; decide

theorem gClr_lowerA4_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : TripleAlive P (w3Sub 0)) (hb : TripleAlive P bSub)
    {k : Fin 5} (hk : k ≠ 0) : gClr P (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [lowerA4_eq_rename_topASub h.multiAffine]
  exact gClr_lower_ne_zero h.multiAffine hy0 hb hk
    (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1

theorem gClr_lowerW_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : TripleAlive P (w3Sub 0)) (hb : TripleAlive P bSub)
    {k : Fin 5} (hk : k ≠ 0) (s : NonTop4) :
    gClr P (rename (lowerInitSub k) (wronskianSub P s)) ≠ 0 :=
  gClr_lower_ne_zero h.multiAffine hy0 hb hk
    (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine s)

theorem eval_gData_lowerW {P : MvPolynomial (Vertex 4) K} {x : GPar → K} {k : Fin 5} {s : NonTop4}
    (hD : eval x (gDen P) ≠ 0) (h : eval x (gClr P (rename (lowerInitSub k) (wronskianSub P s))) ≠ 0) :
    eval (gData P x ∘ lowerInitSub k) (wronskianSub P s) ≠ 0 := by
  have h1 := eval_gData_ne_zero_of_gClr hD h
  rwa [eval_rename] at h1

/-- The open set of the upper-`0` sweep. -/
def mUp0 (P : MvPolynomial (Vertex 4) K) : MvPolynomial GPar K :=
  gDen P * (∏ k : Fin 4, gClr P (lowerA4 (polyFn P) k.succ)) *
    gClr P (rename (lowerInitSub 1) (wronskianSub P (w3Sub 0))) *
    gClr P (rename (lowerInitSub 2) (wronskianSub P (w2Sub 1 2 (by decide)))) *
    gClr P (rename (lowerInitSub 3) (wronskianSub P (w2Sub 1 2 (by decide))))

/-- **Upper `0` of `d` is nondegenerate**: its cleared Wronskian at the slot of `Z₄` is not
identically zero (uses `b` alive, and `y₂`, `y₃` dead). -/
theorem gClr_upper0_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) (hy0 : TripleAlive P (w3Sub 0))
    (hb : TripleAlive P bSub) :
    gClr P (clearedUpperW P id 0 (upSlot 0 4)) ≠ 0 := by
  classical
  have hMA := h.multiAffine
  have dy2 : TripleDead P (w3Sub 2) := tripleDead_y2_of_alphaRule h hI1 hy0
  have dy3 : TripleDead P (w3Sub 3) :=
    tripleDead_iff_not_tripleAlive.mpr fun hne ↦ not_inRegimeI1_of_alive_y0_y3 h hy0 hne hI1
  have hM : mUp0 P ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (gDen_ne_zero hMA hy0)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ gClr_lowerA4_ne_zero h hy0 hb (Fin.succ_ne_zero k)))
      (gClr_lowerW_ne_zero h hy0 hb (by decide) _)) (gClr_lowerW_ne_zero h hy0 hb (by decide) _))
      (gClr_lowerW_ne_zero h hy0 hb (by decide) _)
  -- facts at a point of the open set
  have hfacts (x : GPar → K) (hx : eval x (mUp0 P) ≠ 0) :
      eval x (gDen P) ≠ 0 ∧ (∀ k : Fin 5, k ≠ 0 → eval (gData P x) (lowerA4 (polyFn P) k) ≠ 0) ∧
      eval (gData P x ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 ∧
      eval (gData P x ∘ lowerInitSub 2) (wronskianSub P (w2Sub 1 2 (by decide))) ≠ 0 ∧
      eval (gData P x ∘ lowerInitSub 3) (wronskianSub P (w2Sub 1 2 (by decide))) ≠ 0 := by
    obtain ⟨h1, h5⟩ := eval_mul_ne_zero hx
    obtain ⟨h1, h4⟩ := eval_mul_ne_zero h1
    obtain ⟨h1, h3⟩ := eval_mul_ne_zero h1
    obtain ⟨hD, h2⟩ := eval_mul_ne_zero h1
    refine ⟨hD, fun k hk ↦ ?_, eval_gData_lowerW hD h3, eval_gData_lowerW hD h4,
      eval_gData_lowerW hD h5⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk
    exact eval_gData_ne_zero_of_gClr hD (eval_prod_ne_zero h2 j)
  intro h0
  refine wronskianSub_ne_zero h.irreducible h.fullSupport hMA (upSlot 0 4)
    (eval_zero_of_gUpSweep hMA 0 gSl2 gSl2_inj {upSlot 0 4} gV2 gSl2_pure upPi0_inj gSl2_hv gSl2_tri
      (mUp0 P) hM (fun x hx m ↦ ?_) _ ?_ (fun x hx ↦ ?_))
  · obtain ⟨hD, hA, hW1, hW2, hW3⟩ := hfacts x hx
    have hD' (t : K) (e : InitialVertex 4) (ht : eval (update x (Sum.inl e) t) (mUp0 P) ≠ 0) (k : Fin 5)
        (hk : k ∈ gS) : eval (update (aPart x) e t ∘ diagCollapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      rw [← aPart_update_inl, ← eval_gLowA]; exact gLowA_ne_zero_of_gDen (hfacts _ ht).1 hk
    have hA0 (k : Fin 5) (hk : k ∈ gS) : eval (aPart x ∘ diagCollapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      rw [← eval_gLowA]; exact gLowA_ne_zero_of_gDen hD hk
    fin_cases m
    · exact hinf_freeSweep hMA _ x hx 0 c0V 1 (by decide) (w3Sub 0) lower1_c0_iff gKind_c0_iff
        (hA 1 (by decide)) hW1
    · show {y | ∃ t, eval (update x (Sum.inl gE013) t) (mUp0 P) ≠ 0 ∧
        gUp P 0 (update x (Sum.inl gE013) t) (upSlot 0 2) = y}.Infinite
      refine hinf_dSweep hMA _ x hx (Sum.inl gE013) (w2Init 1 3 (by decide)) 2 _ lower2_13_iff
        (hA 2 (by decide)) hW2 (fun x' ↦ gUp P 0 x' (upSlot 0 2)) fun t ht ↦ ?_
      show collapseUpperProf P id _ 0 (upSlot 0 2) = _
      rw [collapseUpperProf_upSlot _ _ _ (by decide), gData_update_single x t gKind_e013_iff]
      intro k hk
      rw [aPart_update_inl]
      rcases mem_gS_cases hk with rfl | rfl | rfl
      · exact lowerZ_update_of_dead hMA _ (by decide) _ t dc_lower2_e013 dy3 (hA0 2 hk)
          (hD' t _ ht 2 hk)
      · exact lowerZ_update_of_not_mem hMA _ _ 3 _ t dc_lower3_e013
      · exact lowerZ_update_of_dead hMA _ (by decide) _ t dc_lower4_e013 dy2 (hA0 4 hk)
          (hD' t _ ht 4 hk)
    · show {y | ∃ t, eval (update x (Sum.inl gE012) t) (mUp0 P) ≠ 0 ∧
        gUp P 0 (update x (Sum.inl gE012) t) (upSlot 0 3) = y}.Infinite
      refine hinf_dSweep hMA _ x hx (Sum.inl gE012) (w2Init 1 2 (by decide)) 3 _ lower3_12_iff
        (hA 3 (by decide)) hW3 (fun x' ↦ gUp P 0 x' (upSlot 0 3)) fun t ht ↦ ?_
      show collapseUpperProf P id _ 0 (upSlot 0 3) = _
      rw [collapseUpperProf_upSlot _ _ _ (by decide), gData_update_single x t gKind_e012_iff]
      intro k hk
      rw [aPart_update_inl]
      rcases mem_gS_cases hk with rfl | rfl | rfl
      · exact lowerZ_update_of_not_mem hMA _ _ 2 _ t dc_lower2_e012
      · exact lowerZ_update_of_dead hMA _ (by decide) _ t dc_lower3_e012 dy3 (hA0 3 hk)
          (hD' t _ ht 3 hk)
      · exact lowerZ_update_of_dead hMA _ (by decide) _ t dc_lower4_e012 dy3 (hA0 4 hk)
          (hD' t _ ht 4 hk)
  · intro u hu g c
    rw [Finset.mem_singleton.mp hu]; exact eval_update_wronskianSub_self hMA _ g c
  · obtain ⟨hD, hA, -, -, -⟩ := hfacts x hx
    have h1 := eval_gData_eq_zero_of_gClr h0 hD
    rw [eval_clearedUpperW hMA id 0 _ (gData P x) (fun m hm ↦ hA m hm)] at h1
    refine (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.mpr fun m hm ↦ hA m (Finset.mem_erase.mp hm).1


/-! ## 6. The profile of upper `1` of `d`, and the graph rule -/

/-- The lowers `2, 3, 4`. -/
def gK3 : Fin 3 → Fin 5 := ![2, 3, 4]

/-- The sweep slots of upper `1`: the three entries `Z_k(a')` of `d`, then `Z₂, Z₃, Z₄` of `d`. -/
def gSl1 : Fin 6 → NonTop4 :=
  ![w2Sub 2 3 (by decide), w2Sub 1 3 (by decide), w2Sub 1 2 (by decide), upSlot 1 2, upSlot 1 3,
    upSlot 1 4]
/-- The sweep parameters of upper `1`. -/
def gV1 : Fin 6 → GPar :=
  ![Sum.inl (edgeY5 0 2 (by decide)), Sum.inl (edgeY5 0 3 (by decide)),
    Sum.inl (edgeY5 0 4 (by decide)), Sum.inr (edgeY5 1 2 (by decide)),
    Sum.inr (edgeY5 1 3 (by decide)), Sum.inr (edgeY5 1 4 (by decide))]

theorem gSl1_inj : Injective gSl1 := by decide
theorem gSl1_pure : ∀ u, (∀ m, gSl1 m ≠ u) → u ∉ ({upSlot 1 0} : Finset NonTop4) →
    upPure 1 u = true := by decide
theorem upPi1_inj : ∀ u u' : NonTop4,
    (upPure 1 u && upPure 1 u' && decide (upPi 1 u = upPi 1 u')) = true → u = u' := by decide
theorem gSl1_hv : ∀ m u, (∀ m', gSl1 m' ≠ u) → u ∉ ({upSlot 1 0} : Finset NonTop4) →
    upPi 1 u ≠ gV1 m := by decide
theorem gSl1_tri : ∀ i m : Fin 6, i < m → upDepB 1 (gSl1 i) (gV1 m) = false := by decide

theorem dc_lower_y0_iff : ∀ m : Fin 3, ∀ u,
    diagCollapse5 (lowerInitSub (gK3 m) u) =
      ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)] m ↔
    u = w3Sub 0 := by decide
theorem lower_y1_iff : ∀ m : Fin 3, ∀ u,
    lowerInitSub (gK3 m) u =
      ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)] m ↔
    u = w3Sub 1 := by decide
theorem gKind_y1_iff (m : Fin 3) : ∀ w, gKind w = Sum.inl (Sum.inr
      (![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)] m)) ↔
    w = ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)] m := by
  apply gKind_iff_of_bool; revert m; decide

/-- The open set of the final sweep. -/
def mUp1 (P : MvPolynomial (Vertex 4) K) : MvPolynomial GPar K :=
  aRen (alphaGopen P) * gDen P * (∏ k : Fin 4, gClr P (lowerA4 (polyFn P) k.succ)) *
    gClr P (clearedUpperW P id 0 (upSlot 0 4)) *
    (∏ k : Fin 3, gClr P (rename (lowerInitSub (gK3 k)) (wronskianSub P (w3Sub 1)))) *
    ∏ k : Fin 3, aRen (rename (diagCollapse5 ∘ lowerInitSub (gK3 k)) (wronskianSub P (w3Sub 0)))

/-- **The graph rule, by contradiction**: `b` and `y₀` cannot both be alive on `T₀`. -/
theorem false_of_graphRule [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) (hy0 : TripleAlive P (w3Sub 0))
    (hb : TripleAlive P bSub) : False := by
  classical
  have hMA := h.multiAffine
  have hk3 : ∀ k : Fin 3, gK3 k ≠ 0 := by decide
  have hM : mUp1 P ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (aRen_ne_zero (alphaGopen_ne_zero h hy0)) (gDen_ne_zero hMA hy0))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ gClr_lowerA4_ne_zero h hy0 hb (Fin.succ_ne_zero k)))
      (gClr_upper0_ne_zero h hI1 hy0 hb))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ gClr_lowerW_ne_zero h hy0 hb (hk3 k) _))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ aRen_ne_zero (rename_lowerW_ne_zero (hk3 k) hy0))
  have hfacts (x : GPar → K) (hx : eval x (mUp1 P) ≠ 0) :
      eval (aPart x) (alphaGopen P) ≠ 0 ∧ eval x (gDen P) ≠ 0 ∧
      (∀ k : Fin 5, k ≠ 0 → eval (gData P x) (lowerA4 (polyFn P) k) ≠ 0) ∧
      eval (gData P x) (clearedUpperW P id 0 (upSlot 0 4)) ≠ 0 ∧
      (∀ k : Fin 3, eval (gData P x ∘ lowerInitSub (gK3 k)) (wronskianSub P (w3Sub 1)) ≠ 0) ∧
      (∀ k : Fin 3, eval (aPart x ∘ diagCollapse5 ∘ lowerInitSub (gK3 k))
        (wronskianSub P (w3Sub 0)) ≠ 0) := by
    obtain ⟨h1, h6⟩ := eval_mul_ne_zero hx
    obtain ⟨h1, h5⟩ := eval_mul_ne_zero h1
    obtain ⟨h1, h4⟩ := eval_mul_ne_zero h1
    obtain ⟨h1, h3⟩ := eval_mul_ne_zero h1
    obtain ⟨hα, hD⟩ := eval_mul_ne_zero h1
    refine ⟨by rwa [eval_aRen] at hα, hD, fun k hk ↦ ?_, eval_gData_ne_zero_of_gClr hD h4,
      fun k ↦ eval_gData_lowerW hD (eval_prod_ne_zero h5 k), fun k ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk
      exact eval_gData_ne_zero_of_gClr hD (eval_prod_ne_zero h3 j)
    · have h1 := eval_prod_ne_zero h6 k
      rwa [eval_aRen, eval_rename] at h1
  apply wronskianSub_ne_zero h.irreducible h.fullSupport hMA (upSlot 1 0)
  refine eval_zero_of_gUpSweep hMA 1 gSl1 gSl1_inj {upSlot 1 0} gV1 gSl1_pure upPi1_inj gSl1_hv gSl1_tri
    (mUp1 P) hM (fun x hx m ↦ ?_) _ ?_ (fun x hx ↦ ?_)
  · obtain ⟨-, hD, hA, -, hWd, hWa⟩ := hfacts x hx
    have hAa (k : Fin 5) (hk : k ∈ gS) :
        eval (aPart x ∘ diagCollapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      rw [← eval_gLowA]; exact gLowA_ne_zero_of_gDen hD hk
    fin_cases m
    · exact hinf_aSweep hMA _ x hx _ 2 (w3Sub 0) (dc_lower_y0_iff 0) (hAa 2 (by decide)) (hWa 0)
        (fun x' ↦ gUp P 1 x' (w2Sub 2 3 (by decide)))
        (fun t ↦ gUp_eq_lowerZ_a _ (by decide) (by decide))
    · exact hinf_aSweep hMA _ x hx _ 3 (w3Sub 0) (dc_lower_y0_iff 1) (hAa 3 (by decide)) (hWa 1)
        (fun x' ↦ gUp P 1 x' (w2Sub 1 3 (by decide)))
        (fun t ↦ gUp_eq_lowerZ_a _ (by decide) (by decide))
    · exact hinf_aSweep hMA _ x hx _ 4 (w3Sub 0) (dc_lower_y0_iff 2) (hAa 4 (by decide)) (hWa 2)
        (fun x' ↦ gUp P 1 x' (w2Sub 1 2 (by decide)))
        (fun t ↦ gUp_eq_lowerZ_a _ (by decide) (by decide))
    · exact hinf_freeSweep hMA _ x hx 1 _ 2 (by decide) (w3Sub 1) (lower_y1_iff 0) (gKind_y1_iff 0)
        (hA 2 (by decide)) (hWd 0)
    · exact hinf_freeSweep hMA _ x hx 1 _ 3 (by decide) (w3Sub 1) (lower_y1_iff 1) (gKind_y1_iff 1)
        (hA 3 (by decide)) (hWd 1)
    · exact hinf_freeSweep hMA _ x hx 1 _ 4 (by decide) (w3Sub 1) (lower_y1_iff 2) (gKind_y1_iff 2)
        (hA 4 (by decide)) (hWd 2)
  · intro u hu g c
    rw [Finset.mem_singleton.mp hu]; exact eval_update_wronskianSub_self hMA _ g c
  · obtain ⟨hα, hD, hA, hU, -, -⟩ := hfacts x hx
    obtain ⟨hA0, hB0⟩ := gData_lower0_degenerate h hI1 x hα
    have hPr : (∏ m ∈ Finset.univ.erase 0, eval (gData P x) (lowerA4 (polyFn P) m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ hA m (Finset.mem_erase.mp hm).1
    have hup0 : eval (gData P x) (upperA4 (polyFn P) 0) ≠ 0 ∨
        eval (gData P x) (upperB4 (polyFn P) 0) ≠ 0 := by
      by_contra hc
      push Not at hc
      have eA := eval_upperA4_of_lowerA4_ne_zero hMA (gData P x) 0 hA
      have eB := eval_upperB4_of_lowerA4_ne_zero hMA (gData P x) 0 hA
      have hAp : eval (collapseUpperProf P id (gData P x) 0) (topASub P) = 0 :=
        (mul_eq_zero.mp (hc.1 ▸ eA).symm).resolve_left hPr
      have hBp : eval (collapseUpperProf P id (gData P x) 0) (topBSub P) = 0 :=
        (mul_eq_zero.mp (hc.2 ▸ eB).symm).resolve_left hPr
      have hW := eval_wronskianSub_eq_zero_of_common_root hMA (upSlot 0 4)
        (collapseUpperProf P id (gData P x) 0) _ (by rwa [update_eq_self])
        (by rwa [update_eq_self])
      apply hU
      rw [eval_clearedUpperW hMA id 0 _ (gData P x) (fun m hm ↦ hA m hm)]
      change _ * MvPolynomial.eval (collapseUpperProf P id (gData P x) 0) _ = 0
      rw [hW, mul_zero]
    have key := wronskian_upperSubst_eq_zero_of_lowerAB_zero h (j₀ := 0) (i := 1) (by decide)
      (gData P x) hA0 hB0 (fun j hj _ ↦ hA j hj) hup0
    refine (eval_eq_of_indep_finset (wronskianSub P (upSlot 1 0)) {upSlot 1 0}
      (fun u hu g c ↦ by rw [Finset.mem_singleton.mp hu]; exact eval_update_wronskianSub_self hMA _ g c)
      (gUp P 1 x) _ fun u hu ↦ ?_).trans key
    unfold gUp collapseUpperProf
    split_ifs with hw hm
    · rfl
    · exact absurd (Finset.mem_singleton.mpr ((eq_upSlot_of_not_lt 1 u hw).1.trans (by rw [hm]))) hu
    · rfl

/-- **The graph rule** (`HypRegimeI1GraphRule`, kernel-checked). -/
theorem hypRegimeI1GraphRule [Infinite K] : HypRegimeI1GraphRule K :=
  fun _ h hI1 hy0 ↦ tripleDead_iff_not_tripleAlive.mpr fun hb ↦ false_of_graphRule h hI1 hy0 hb

/-- **Regime `I₁` from the crux alone.** -/
theorem gapRegimeI1_of_crux [Infinite K] (Hc : HypRegimeI1Crux K) : GapRegimeI1 K :=
  gapRegimeI1_of_graphRule_crux hypRegimeI1GraphRule Hc

end RegimeI1Graph

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
