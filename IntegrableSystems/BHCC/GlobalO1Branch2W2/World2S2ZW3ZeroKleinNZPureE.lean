/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroKleinNZCore

/-!
# Theorem B (`Klein ≢ 0` Exclusion): Pure-`e` Weighted Cross-Kill (`k_B ∈ {1, 2}` and pure-`e` `k_B = 3`)
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero.KleinNZ

open MvPolynomial Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep hiding lagW3Idx
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

noncomputable section

open scoped Classical

variable {K : Type*} [Field K]

/-- **3-Line Multiaffine Two-Hyperplane Kill:**
If multiaffine `Q : MvPolynomial (Fin 6) K` vanishes on two non-proportional hyperplanes
`α₁ X i + L₁ = 0` and `α₂ X i + L₂ = 0` that both involve `X i`, then `Q = 0`. -/
theorem eq_zero_of_vanish_two_hyperplanes [Infinite K]
    {Q L₁ L₂ : MvPolynomial (Fin 6) K} {i : Fin 6} {α₁ α₂ : K}
    (hQ_i : Q.degreeOf i ≤ 1) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hL₁_i : L₁.degreeOf i = 0) (hL₂_i : L₂.degreeOf i = 0)
    (hnonprop : C α₂ * L₁ ≠ C α₁ * L₂)
    (h1 : ∀ e : Fin 6 → K, α₁ * e i + eval e L₁ = 0 → eval e Q = 0)
    (h2 : ∀ e : Fin 6 → K, α₂ * e i + eval e L₂ = 0 → eval e Q = 0) :
    Q = 0 := by
  have hfac (L : MvPolynomial (Fin 6) K) (α : K) (hα : α ≠ 0) (hLi : L.degreeOf i = 0)
      (hv : ∀ e : Fin 6 → K, α * e i + eval e L = 0 → eval e Q = 0) :
      C α * Q = (C α * X i + L) * pderiv i Q := by
    refine MvPolynomial.funext fun e ↦ ?_
    let e0 : Fin 6 → K := update e i (-eval e L / α)
    have hL_eq : eval e0 L = eval e L := eval_eq_of_degreeOf_eq_zero_kw hLi e0 e (fun j hj ↦ by simp [e0, hj])
    have hev0 : eval e0 Q = 0 := hv e0 (by dsimp only [e0]; rw [update_self, hL_eq]; field_simp [hα]; ring)
    have hlin_e := eval_update_linear_kw hQ_i e (e i)
    rw [update_eq_self] at hlin_e
    have hlin_0 := eval_update_linear_kw hQ_i e (-eval e L / α)
    change eval e0 Q = _ at hlin_0
    rw [hev0] at hlin_0
    simp only [map_mul, map_add, eval_C, eval_X]
    have hsub : eval e Q = (e i - (-eval e L / α)) * eval e (pderiv i Q) := by linear_combination hlin_e - hlin_0
    rw [hsub]; field_simp [hα]; ring
  have heq1 := hfac L₁ α₁ hα₁ hL₁_i h1
  have heq2 := hfac L₂ α₂ hα₂ hL₂_i h2
  have hmul : (C α₂ * L₁ - C α₁ * L₂) * pderiv i Q = 0 := by
    linear_combination -(C α₂ * heq1 - C α₁ * heq2)
  have hpd0 : pderiv i Q = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hnonprop)
  rw [hpd0, mul_zero] at heq1
  exact (mul_eq_zero.mp heq1).resolve_left (by simp [hα₁])

/-- Helper: `eval (vec23 e y) P` depends only on `e` when `P` has no weight-3 variables in its support. -/
def w2PolyOfPureE (W : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 6) K :=
  eval₂ C (fun v ↦ if Cube.weight v = 2 then X (w2Idx4 v) else 0) W

theorem eval_w2PolyOfPureE {W : MvPolynomial (Vertex 4) K}
    (hW_e : ∀ d ∈ W.support, ∀ v ∈ d.support, Cube.weight v = 2) (e : Fin 6 → K) (y : Fin 4 → K) :
    eval (vec23 e y) W = eval e (w2PolyOfPureE W) := by
  unfold w2PolyOfPureE; rw [eval_eval₂_C_kw]
  conv_lhs => rw [W.as_sum, map_sum]
  conv_rhs => rw [W.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval_monomial, eval_monomial]; congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have h2 := hW_e d hd v hv
  simp [vec23, h2]

theorem isMultiAffine_w2PolyOfPureE {W : MvPolynomial (Vertex 4) K}
    (hW_ma : IsMultiAffine W) (k : Fin 6) : (w2PolyOfPureE W).degreeOf k ≤ 1 := by
  unfold w2PolyOfPureE
  conv_lhs => rw [W.as_sum, eval₂_sum]
  refine (degreeOf_sum_le k _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [eval₂_monomial]; refine (degreeOf_mul_le k _ _).trans ?_; rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le k _ _).trans ?_
  have hterm : ∀ v ∈ d.support,
      ((if Cube.weight v = 2 then X (w2Idx4 v) else (0 : MvPolynomial (Fin 6) K)) ^ d v).degreeOf k ≤
      if v = w2Vert4 k then d v else 0 := fun v _ ↦ by
    refine (degreeOf_pow_le k _ _).trans ?_
    by_cases h2 : Cube.weight v = 2
    · rw [ite_eq_left h2, degreeOf_X]
      by_cases hvk : v = w2Vert4 k
      · subst hvk; rw [w2Idx4_w2Vert4_kw]; simp
      · have hne : w2Idx4 v ≠ k := fun h ↦ hvk (by rw [← w2Vert4_w2Idx4_kw v h2, h])
        simp [hvk, Ne.symm hne]
    · simp [h2]
  refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_ite_eq']
  split_ifs with hv
  · exact (monomial_le_degreeOf (w2Vert4 k) hd).trans (hW_ma (w2Vert4 k))
  · exact Nat.zero_le _

theorem w2PolyOfPureE_ne_zero [Infinite K] {W : MvPolynomial (Vertex 4) K}
    (hW_e : ∀ d ∈ W.support, ∀ v ∈ d.support, Cube.weight v = 2) (hW_ne : W ≠ 0) :
    w2PolyOfPureE W ≠ 0 := by
  intro h0; apply hW_ne
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_zero]
  have hxeq : eval x W = eval (vec23 (fun k ↦ x (w2Vert4 k)) 0) W := by
    conv_lhs => rw [W.as_sum, map_sum]
    conv_rhs => rw [W.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have h2 := hW_e s hs v hv
    simp [vec23, h2, w2Vert4_w2Idx4_kw v h2]
  rw [hxeq, eval_w2PolyOfPureE hW_e, h0, map_zero]

/-- **10-Line Pure-`e` Domino Lemma:**
When `W_B` is pure `e` (`W_B ≠ 0`), if `∂_{y_{q₀}} W_R = 0` on `vec23` for even ONE `q₀ : Fin 4`,
then `∂_{y_q} W_R = 0` on `vec23` for ALL `q : Fin 4` (hence `W_R / W_B` is independent of `y`)! -/
theorem pure_e_domino_all_y [CharZero K]
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_e : ∀ d ∈ W_B.support, ∀ v ∈ d.support, Cube.weight v = 2)
    (hWB_ne : W_B ≠ 0) (hWR_ma : IsMultiAffine W_R)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R)
    {q₀ : Fin 4}
    (hq0 : ∀ e : Fin 6 → K, ∀ y : Fin 4 → K, eval (vec23 e y) (pderiv (lagW3 q₀) W_R) = 0) :
    ∀ (q : Fin 4) (e : Fin 6 → K) (y : Fin 4 → K), eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0 := by
  have hQB_ne : w2PolyOfPureE W_B ≠ 0 := w2PolyOfPureE_ne_zero hWB_e hWB_ne
  -- Core step: given `(ic, q)` with `j := ic.succAbove q` and `slot` such that `j.succAbove slot = ic`,
  -- if `∂_{y_slot} W_R = 0` on `vec23`, then `∂_{y_q} W_R = 0` on `vec23`!
  have hstep {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4) (q slot : Fin 4)
      (hslot : (ic.succAbove q).succAbove slot = ic)
      (hzero_slot : ∀ e : Fin 6 → K, ∀ y : Fin 4 → K, eval (vec23 e y) (pderiv (lagW3 slot) W_R) = 0) :
      ∀ e : Fin 6 → K, ∀ y : Fin 4 → K, eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0 := by
    set j := ic.succAbove q
    -- First show `faceW2 (starEtaC ic e t) j` does NOT depend on `t q`, and `ζ (j.succAbove r)` for `r ≠ slot` does NOT depend on `t q`!
    have hface_indep (e : Fin 6 → K) (t : Fin 4 → K) (v : K) :
        faceW2 (starEtaC ic e (update t q v)) j = faceW2 (starEtaC ic e t) j := by
      funext k; unfold faceW2 starEtaC
      have hnot : starIdxC ic (Fin.insertNth j true (w2Vert4 k)) ≠ some (Sum.inr q) := by
        intro heq
        have hst : Fin.insertNth j true (w2Vert4 k) = stVertC ic q := by
          have h3 : Cube.weight (Fin.insertNth j true (w2Vert4 k) : Vertex 5) = 3 := by
            rw [wt_ins_true_kw, wt_w2Vert4_kw]
          -- `starIdxC ic w = some (Sum.inr q)` iff `w = stVertC ic q`!
          have hiff : ∀ (ic' : Fin 5) (w : Vertex 5) (q' : Fin 4),
              starIdxC ic' w = some (Sum.inr q') → w = stVertC ic' q' := by decide
          exact hiff ic _ q heq
        have hj_true : (Fin.insertNth j true (w2Vert4 k) : Vertex 5) j = true := by simp
        have hst_false : stVertC ic q j = false := by
          rw [stVertC_eq_miss2Vert]; unfold miss2Vert; simp [j]
        rw [hst, hst_false] at hj_true; exact Bool.false_ne_true hj_true
      cases h : starIdxC ic (Fin.insertNth j true (w2Vert4 k)) with
      | none => rfl
      | some s' =>
        cases s' with
        | inl r => rfl
        | inr r =>
          have hrq : r ≠ q := fun h' ↦ hnot (by rw [h, h'])
          simp [update_of_ne hrq]
    have hWR_j_indep (e : Fin 6 → K) (t : Fin 4 → K) (v : K) :
        eval (vec23 (faceW2 (starEtaC ic e (update t q v)) j)
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (update t q v)
            (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s)) W_R =
        eval (vec23 (faceW2 (starEtaC ic e t) j)
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t
            (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s)) W_R := by
      rw [hface_indep]
      set y1 : Fin 4 → K := fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (update t q v)
        (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s
      set y2 : Fin 4 → K := fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t
        (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s
      have hy_eq : ∀ r : Fin 4, r ≠ slot → y1 r = y2 r := fun r hr ↦ by
        have hne_ic : j.succAbove r ≠ ic := fun h ↦ hr (Fin.succAbove_right_injective (h.trans hslot.symm))
        obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne_ic
        have hr'q : r' ≠ q := fun h ↦ by
          rw [h] at hr'; exact Fin.succAbove_ne j r hr'.symm
        dsimp only [y1, y2]; rw [← hr', (star_face_Z_evalC hic c₁ c₂ e (update t q v)).2 r',
          (star_face_Z_evalC hic c₁ c₂ e t).2 r', update_of_ne hr'q]
      have hvec : vec23 (faceW2 (starEtaC ic e t) j) y1 =
          update (vec23 (faceW2 (starEtaC ic e t) j) y2) (lagW3 slot) (y1 slot) := by
        funext w; unfold vec23
        by_cases hws : w = lagW3 slot
        · subst hws; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega),
            ite_eq_left (wt_lagW3_kw slot), lagW3Idx_lagW3_kw]
        · rw [update_of_ne hws]
          by_cases h2 : Cube.weight w = 2
          · simp [h2]
          · rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h3 : Cube.weight w = 3
            · rw [ite_eq_left h3, ite_eq_left h3]
              have hne : lagW3Idx w ≠ slot := fun h ↦ hws (by rw [← lagW3_lagW3Idx_kw w h3, h])
              exact hy_eq _ hne
            · simp [h3]
      rw [hvec, eval_update_linear_kw (hWR_ma (lagW3 slot))]
      have hlin2 := eval_update_linear_kw (hWR_ma (lagW3 slot)) (vec23 (faceW2 (starEtaC ic e t) j) y2) (y2 slot)
      have hself : update (vec23 (faceW2 (starEtaC ic e t) j) y2) (lagW3 slot) (y2 slot) =
          vec23 (faceW2 (starEtaC ic e t) j) y2 := by
        funext w; by_cases hws : w = lagW3 slot
        · subst hws; simp [vec23, wt_lagW3_kw, lagW3Idx_lagW3_kw]
        · rw [update_of_ne hws]
      rw [hself] at hlin2
      rw [hzero_slot, mul_zero] at hlin2 ⊢
      linear_combination -hlin2
    -- Differentiating `hcross ic j` in `t q` kills `QB(faceW2 j) * L_q(e) * ∂_{y_q} W_R(U_ic) = 0` for ALL `(e, t)`!
    have hprod_zero (e : Fin 6 → K) (t : Fin 4 → K) :
        eval (faceW2 (starEtaC ic e t) j) (w2PolyOfPureE W_B) *
          eval e (starLPolyC ic c₁ c₂ q) *
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
            (pderiv (lagW3 q) W_R) = 0 := by
      have h1 := hcross (starEtaC ic e (update t q 1)) (starEtaC_w3 ic e (update t q 1)) ic j
      have h0 := hcross (starEtaC ic e (update t q 0)) (starEtaC_w3 ic e (update t q 0)) ic j
      dsimp only at h1 h0
      rw [faceW2_starEtaC_self, eval_w2PolyOfPureE hWB_e, eval_w2PolyOfPureE hWB_e,
        hWR_j_indep, hface_indep] at h1 h0
      have hz_ic (v : K) : (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (update t q v)
          (miss2Vert (ic.succAbove r) ((ic.succAbove r).succAbove a))) / s) =
          update (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s) q
            ((eval e (starLPolyC ic c₁ c₂ q) * v + eval e (starCPolyC ic c₁ c₂ q)) / s) := by
        funext r; rw [(star_face_Z_evalC hic c₁ c₂ e (update t q v)).2 r]
        by_cases hrq : r = q
        · subst hrq; simp
        · simp [update_of_ne hrq]
      rw [hz_ic 1] at h1
      rw [hz_ic 0] at h0
      have hvec_u (v : K) :
          vec23 e (update (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s) q
            ((eval e (starLPolyC ic c₁ c₂ q) * v + eval e (starCPolyC ic c₁ c₂ q)) / s)) =
          update (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
            (lagW3 q) ((eval e (starLPolyC ic c₁ c₂ q) * v + eval e (starCPolyC ic c₁ c₂ q)) / s) := by
        funext w; unfold vec23
        by_cases hwq : w = lagW3 q
        · subst hwq; simp [wt_lagW3_kw, lagW3Idx_lagW3_kw]
        · rw [update_of_ne hwq]
          by_cases h2 : Cube.weight w = 2
          · simp [h2]
          · rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h3 : Cube.weight w = 3
            · rw [ite_eq_left h3, ite_eq_left h3]
              have hne : lagW3Idx w ≠ q := fun h ↦ hwq (by rw [← lagW3_lagW3Idx_kw w h3, h])
              rw [update_of_ne hne]
            · simp [h3]
      rw [hvec_u 1, eval_update_linear_kw (hWR_ma (lagW3 q))] at h1
      rw [hvec_u 0, eval_update_linear_kw (hWR_ma (lagW3 q))] at h0
      have hdiff : eval (faceW2 (starEtaC ic e t) j) (w2PolyOfPureE W_B) *
          ((eval e (starLPolyC ic c₁ c₂ q) / s) *
            eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
              (pderiv (lagW3 q) W_R)) = 0 := by
        have hsub : eval (faceW2 (starEtaC ic e t) j) (w2PolyOfPureE W_B) *
            (((eval e (starLPolyC ic c₁ c₂ q) * 1 + eval e (starCPolyC ic c₁ c₂ q)) / s -
              (eval e (starLPolyC ic c₁ c₂ q) * 0 + eval e (starCPolyC ic c₁ c₂ q)) / s) *
              eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
                (pderiv (lagW3 q) W_R)) = 0 := by linear_combination h0 - h1
        have hrat : (eval e (starLPolyC ic c₁ c₂ q) * 1 + eval e (starCPolyC ic c₁ c₂ q)) / s -
            (eval e (starLPolyC ic c₁ c₂ q) * 0 + eval e (starCPolyC ic c₁ c₂ q)) / s =
            eval e (starLPolyC ic c₁ c₂ q) / s := by ring
        rwa [hrat] at hsub
      have hmul : (eval (faceW2 (starEtaC ic e t) j) (w2PolyOfPureE W_B) * eval e (starLPolyC ic c₁ c₂ q) *
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
            (pderiv (lagW3 q) W_R)) / s = 0 := by
        linear_combination hdiff
      exact (div_eq_zero_iff.mp hmul).resolve_right hs
    -- Now cancel `QB(faceW2 j)` and `L_q(e)` in `MvPolynomial (Fin 10) K`!
    let P10_B : MvPolynomial (Fin 10) K :=
      eval₂ C (fun k : Fin 6 ↦
        match starIdxC ic (Fin.insertNth j true (w2Vert4 k)) with
        | some (Sum.inl r) => X (Fin.castAdd 4 r)
        | some (Sum.inr r) => X (Fin.natAdd 6 r)
        | none => 0) (w2PolyOfPureE W_B)
    let P10_L : MvPolynomial (Fin 10) K := rename (Fin.castAdd 4) (starLPolyC ic c₁ c₂ q)
    let P10_R : MvPolynomial (Fin 10) K :=
      eval₂ C (fun v : Vertex 4 ↦
        if Cube.weight v = 2 then X (Fin.castAdd 4 (w2Idx4 v))
        else if Cube.weight v = 3 then
          C (1 / s) * (rename (Fin.castAdd 4) (starLPolyC ic c₁ c₂ (lagW3Idx v)) * X (Fin.natAdd 6 (lagW3Idx v)) +
            rename (Fin.castAdd 4) (starCPolyC ic c₁ c₂ (lagW3Idx v)))
        else 0) (pderiv (lagW3 q) W_R)
    have hP10_B_ev (e : Fin 6 → K) (t : Fin 4 → K) :
        eval (Fin.append e t) P10_B = eval (faceW2 (starEtaC ic e t) j) (w2PolyOfPureE W_B) := by
      dsimp only [P10_B]; rw [eval_eval₂_C_kw]; congr 2; funext k; unfold faceW2 starEtaC
      cases starIdxC ic (Fin.insertNth j true (w2Vert4 k)) with
      | none => simp
      | some s' => cases s' with
        | inl r => simp [Fin.append_left]
        | inr r => simp [Fin.append_right]
    have hP10_R_ev (e : Fin 6 → K) (t : Fin 4 → K) :
        eval (Fin.append e t) P10_R =
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
            (pderiv (lagW3 q) W_R) := by
      dsimp only [P10_R]; rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
      by_cases h2 : Cube.weight v = 2
      · simp [h2, Fin.append_left]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · rw [ite_eq_left h3, ite_eq_left h3]
          simp only [map_mul, map_add, eval_C, eval_rename, eval_X, Fin.append_right]
          have hc' : Fin.append e t ∘ Fin.castAdd 4 = e := by funext k; simp [Fin.append_left]
          rw [hc']; ring
        · simp [h3]
    have hP10_B_ne : P10_B ≠ 0 := by
      intro h0; apply hQB_ne; refine MvPolynomial.funext fun e' ↦ ?_; rw [map_zero]
      -- `starIdxC ic (Fin.insertNth j true (w2Vert4 ·))` is injective on `Fin 6` (maps to 6 distinct indices in `Fin 6 ⊕ Fin 4`)!
      have hinj : Function.Injective (fun k : Fin 6 ↦ starIdxC ic (Fin.insertNth j true (w2Vert4 k))) := by
        intro a b hab
        have hfin : ∀ (ic' j' : Fin 5) (a' b' : Fin 6),
            starIdxC ic' (Fin.insertNth j' true (w2Vert4 a')) = starIdxC ic' (Fin.insertNth j' true (w2Vert4 b')) → a' = b' := by
          decide
        exact hfin ic j a b hab
      have hsome : ∀ k : Fin 6, (starIdxC ic (Fin.insertNth j true (w2Vert4 k))).isSome := fun k ↦ by
        have hfin : ∀ (ic' j' : Fin 5) (k' : Fin 6), (starIdxC ic' (Fin.insertNth j' true (w2Vert4 k'))).isSome := by decide
        exact hfin ic j k
      let e : Fin 6 → K := fun r ↦
        if h : ∃ k : Fin 6, starIdxC ic (Fin.insertNth j true (w2Vert4 k)) = some (Sum.inl r) then e' h.choose else 0
      let t : Fin 4 → K := fun r ↦
        if h : ∃ k : Fin 6, starIdxC ic (Fin.insertNth j true (w2Vert4 k)) = some (Sum.inr r) then e' h.choose else 0
      have hface_eq : faceW2 (starEtaC ic e t) j = e' := by
        funext k; unfold faceW2 starEtaC
        have hs' := hsome k
        cases h : starIdxC ic (Fin.insertNth j true (w2Vert4 k)) with
        | none => rw [h] at hs'; simp at hs'
        | some s' => cases s' with
          | inl r =>
            dsimp only [e]; have hex : ∃ k', starIdxC ic (Fin.insertNth j true (w2Vert4 k')) = some (Sum.inl r) := ⟨k, h⟩
            rw [dite_eq_left hex]; congr 1; exact hinj (hex.choose_spec.trans h.symm)
          | inr r =>
            dsimp only [t]; have hex : ∃ k', starIdxC ic (Fin.insertNth j true (w2Vert4 k')) = some (Sum.inr r) := ⟨k, h⟩
            rw [dite_eq_left hex]; congr 1; exact hinj (hex.choose_spec.trans h.symm)
      have hev := congrArg (eval (Fin.append e t)) h0
      rw [map_zero, hP10_B_ev, hface_eq] at hev; exact hev
    have hP10_L_ne : P10_L ≠ 0 := fun h0 ↦ starLPolyC_ne_zero hic hc q
      (MvPolynomial.rename_injective (Fin.castAdd 4) (Fin.castAdd_injective 6 4) (h0.trans (map_zero _).symm))
    have hP10_prod0 : P10_B * P10_L * P10_R = 0 := by
      refine MvPolynomial.funext fun w ↦ ?_; rw [map_zero, map_mul, map_mul]
      let e : Fin 6 → K := fun k ↦ w (Fin.castAdd 4 k)
      let t : Fin 4 → K := fun r ↦ w (Fin.natAdd 6 r)
      have hw : w = Fin.append e t := by
        funext i; refine Fin.addCases (m := 6) (n := 4) (fun k ↦ by simp [e, Fin.append_left]) (fun r ↦ by simp [t, Fin.append_right]) i
      rw [hw, hP10_B_ev, hP10_R_ev]
      have hL : eval (Fin.append e t) P10_L = eval e (starLPolyC ic c₁ c₂ q) := by
        dsimp only [P10_L]; rw [eval_rename]; congr 2; funext k; simp [Fin.append_left]
      rw [hL]; exact hprod_zero e t
    have hP10_R0 : P10_R = 0 := (mul_eq_zero.mp hP10_prod0).resolve_left (mul_ne_zero hP10_B_ne hP10_L_ne)
    -- Lift from `z = (L t + C)/s` to ALL `(e, y)` on `∏_r starLPolyC ic c₁ c₂ r ≠ 0`!
    let P10_y : MvPolynomial (Fin 10) K :=
      eval₂ C (fun v : Vertex 4 ↦
        if Cube.weight v = 2 then X (Fin.castAdd 4 (w2Idx4 v))
        else if Cube.weight v = 3 then X (Fin.natAdd 6 (lagW3Idx v)) else 0) (pderiv (lagW3 q) W_R)
    have hP10_y_ev (e : Fin 6 → K) (y : Fin 4 → K) :
        eval (Fin.append e y) P10_y = eval (vec23 e y) (pderiv (lagW3 q) W_R) := by
      dsimp only [P10_y]; rw [eval_eval₂_C_kw]; congr 2; funext v; unfold vec23
      by_cases h2 : Cube.weight v = 2
      · simp [h2, Fin.append_left]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · simp [h3, Fin.append_right]
        · simp [h3]
    have hP10_y0 : P10_y = 0 := by
      let openL : MvPolynomial (Fin 10) K := rename (Fin.castAdd 4) (∏ r : Fin 4, starLPolyC ic c₁ c₂ r)
      have hopenL_ne : openL ≠ 0 := fun h0 ↦ (Finset.prod_ne_zero_iff.mpr fun r _ ↦ starLPolyC_ne_zero hic hc r)
        (MvPolynomial.rename_injective (Fin.castAdd 4) (Fin.castAdd_injective 6 4) (h0.trans (map_zero _).symm))
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopenL_ne fun w hw ↦ ?_
      let e : Fin 6 → K := fun k ↦ w (Fin.castAdd 4 k)
      let y : Fin 4 → K := fun r ↦ w (Fin.natAdd 6 r)
      have hw_eq : w = Fin.append e y := by
        funext i; refine Fin.addCases (m := 6) (n := 4) (fun k ↦ by simp [e, Fin.append_left]) (fun r ↦ by simp [y, Fin.append_right]) i
      rw [hw_eq] at hw ⊢
      dsimp only [openL] at hw; rw [eval_rename] at hw
      have hc' : Fin.append e y ∘ Fin.castAdd 4 = e := by funext k; simp [Fin.append_left]
      rw [hc', map_prod] at hw
      have hL_ne (r : Fin 4) : eval e (starLPolyC ic c₁ c₂ r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hw r (Finset.mem_univ r)
      let ty : Fin 4 → K := fun r ↦ (s * y r - eval e (starCPolyC ic c₁ c₂ r)) / eval e (starLPolyC ic c₁ c₂ r)
      have hzy : (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * ty r + eval e (starCPolyC ic c₁ c₂ r)) / s) = y := by
        funext r; dsimp only [ty]; rw [mul_div_cancel₀ _ (hL_ne r)]; field_simp [hs]; ring
      have hev := congrArg (eval (Fin.append e ty)) hP10_R0
      rw [map_zero, hP10_R_ev, hzy] at hev; rwa [hP10_y_ev]
    intro e y
    have hev := congrArg (eval (Fin.append e y)) hP10_y0
    rwa [map_zero, hP10_y_ev] at hev
  -- Now fire the 4-way domino from `q₀ ∈ {0, 1, 2, 3}`!
  have hq0_cases : q₀ = 0 ∨ q₀ = 1 ∨ q₀ = 2 ∨ q₀ = 3 :=
    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q₀
  have hfrom0 (h0 : ∀ e y, eval (vec23 e y) (pderiv (lagW3 0) W_R) = 0) :
      ∀ q e y, eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0 := fun q ↦
    hstep (Or.inl rfl) q 0 (by fin_cases q <;> decide) h0
  have hfrom3 (h3 : ∀ e y, eval (vec23 e y) (pderiv (lagW3 3) W_R) = 0) :
      ∀ q e y, eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0 := fun q ↦
    hstep (Or.inr (Or.inr rfl)) q 3 (by fin_cases q <;> decide) h3
  rcases hq0_cases with rfl | rfl | rfl | rfl
  · exact hfrom0 hq0
  · exact hfrom0 (hstep (Or.inr (Or.inl rfl)) 0 1 (by decide) hq0)
  · exact hfrom3 (hstep (Or.inr (Or.inl rfl)) 3 2 (by decide) hq0)
  · exact hfrom3 hq0

set_option maxHeartbeats 1600000 in
/-- **Pure-`e` `W_B` Cross-Kill (`ratio_indep_y_of_pure_e`):**
For ANY nonzero multiaffine pure-`e` `W_B` (`∀ d ∈ W_B.support, ∀ v ∈ d.support, Cube.weight v = 2`)
and ANY multiaffine `W_R`, the cross identity forces `W_R / W_B` to be independent of `y`! -/
theorem ratio_indep_y_of_pure_e [CharZero K]
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hWB_e : ∀ d ∈ W_B.support, ∀ v ∈ d.support, Cube.weight v = 2)
    (hWB_ne : W_B ≠ 0)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R) :
    ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
  set QB := w2PolyOfPureE W_B
  have hQB_ma : ∀ k : Fin 6, QB.degreeOf k ≤ 1 := isMultiAffine_w2PolyOfPureE hWB_ma
  have hQB_ne : QB ≠ 0 := w2PolyOfPureE_ne_zero hWB_e hWB_ne
  -- Helper 1: Good center `ic ∈ {0, 2, 4}` where all 4 `q` satisfy (H1) closes immediately via `ratio_indep_y_of_good_center_w3_le1`!
  have hdone_of_good {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
      (hH1 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
        eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t
            (miss2Vert ((ic.succAbove q).succAbove r) (((ic.succAbove q).succAbove r).succAbove a))) / s)) W_B = 0)) :
      ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
        eval (vec23 e y) W_B * eval (vec23 e y') W_R = eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
    have hH2 : ¬ (∀ (e : Fin 6 → K) (u : K),
        eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * u + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B = 0) := by
      intro hall; apply hQB_ne; refine MvPolynomial.funext fun e ↦ ?_
      have h0 := hall e 0; rw [eval_w2PolyOfPureE hWB_e] at h0; simpa [QB] using h0
    exact ratio_indep_y_of_good_center_w3_le1 hic hc hs hWB_ma hWR_ma
      (fun a b hab x ↦ by
        have h0 : pderiv (lagW3 b) W_B = 0 := by
          ext d; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          by_cases hc0 : W_B.coeff (d + Finsupp.single (lagW3 b) 1) = 0
          · rw [hc0, zero_mul]
          · exfalso
            have h2 := hWB_e _ (mem_support_iff.mpr hc0) (lagW3 b) (Finsupp.mem_support_iff.mpr (by simp))
            rw [wt_lagW3_kw] at h2; omega
        rw [h0, map_zero, map_zero])
      hcross hH1 hH2
  -- Helper 2: If `∀ q e y, eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0`, then `W_R` is independent of `y`!
  have hdone_of_all_pderiv0 (hpd : ∀ (q : Fin 4) (e : Fin 6 → K) (y : Fin 4 → K),
      eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0) :
      ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
        eval (vec23 e y) W_B * eval (vec23 e y') W_R = eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
    intro e y y'
    rw [eval_w2PolyOfPureE hWB_e, eval_w2PolyOfPureE hWB_e]
    have hR_eq : eval (vec23 e y') W_R = eval (vec23 e y) W_R := by
      have hstep (q : Fin 4) (u : Fin 4 → K) (v : K) :
          eval (vec23 e (update u q v)) W_R = eval (vec23 e u) W_R := by
        have hvu : vec23 e (update u q v) = update (vec23 e u) (lagW3 q) v := by
          funext w; unfold vec23
          by_cases hw : w = lagW3 q
          · subst hw; simp [wt_lagW3_kw, lagW3Idx_lagW3_kw]
          · rw [update_of_ne hw]
            by_cases h2 : Cube.weight w = 2
            · simp [h2]
            · rw [ite_eq_right h2, ite_eq_right h2]
              by_cases h3 : Cube.weight w = 3
              · rw [ite_eq_left h3, ite_eq_left h3]
                have hne : lagW3Idx w ≠ q := fun h ↦ hw (by rw [← lagW3_lagW3Idx_kw w h3, h])
                rw [update_of_ne hne]
              · simp [h3]
        rw [hvu, eval_update_linear_kw (hWR_ma (lagW3 q))]
        have hself := eval_update_linear_kw (hWR_ma (lagW3 q)) (vec23 e u) (u q)
        have hu' : update (vec23 e u) (lagW3 q) (u q) = vec23 e u := by
          funext w; by_cases hw : w = lagW3 q
          · subst hw; simp [vec23, wt_lagW3_kw, lagW3Idx_lagW3_kw]
          · rw [update_of_ne hw]
        rw [hu'] at hself; rw [hpd q e u, mul_zero] at hself ⊢; linear_combination -hself
      have h0 := hstep 0 y (y' 0)
      have h1 := hstep 1 (update y 0 (y' 0)) (y' 1)
      have h2 := hstep 2 (update (update y 0 (y' 0)) 1 (y' 1)) (y' 2)
      have h3 := hstep 3 (update (update (update y 0 (y' 0)) 1 (y' 1)) 2 (y' 2)) (y' 3)
      have heq : update (update (update (update y 0 (y' 0)) 1 (y' 1)) 2 (y' 2)) 3 (y' 3) = y' := by
        funext i; fin_cases i <;> simp [update]
      rw [heq] at h3; exact h3.trans (h2.trans (h1.trans h0))
    rw [hR_eq]
  -- Helper 3: Failing (H1) at `(ic, q)` means `QB` vanishes on the hyperplane `Λ_{ic, q} = 0`!
  -- Package the 12 explicit hyperplane-vanishing consequences cleanly (non-dependent `match` avoids motive issues):
  let vanEq0 (q : Fin 4) (e' : Fin 6 → K) : Prop :=
    match q with
    | 0 => -(c₁ + c₂) * e' 3 + c₂ * e' 4 + c₁ * e' 5 = 0
    | 1 => c₂ * e' 3 - (c₁ + c₂) * e' 4 + c₁ * e' 5 = 0
    | 2 => c₁ * e' 3 - (c₁ + c₂) * e' 4 + c₂ * e' 5 = 0
    | 3 => c₁ * e' 3 + c₂ * e' 4 - (c₁ + c₂) * e' 5 = 0
  let vanEq2 (q : Fin 4) (e' : Fin 6 → K) : Prop :=
    match q with
    | 0 => -(c₁ + c₂) * e' 1 + c₂ * e' 2 + c₁ * e' 5 = 0
    | 1 => c₂ * e' 1 - (c₁ + c₂) * e' 2 + c₁ * e' 5 = 0
    | 2 => c₁ * e' 0 - (c₁ + c₂) * e' 2 + c₂ * e' 4 = 0
    | 3 => c₁ * e' 0 + c₂ * e' 2 - (c₁ + c₂) * e' 4 = 0
  let vanEq4 (q : Fin 4) (e' : Fin 6 → K) : Prop :=
    match q with
    | 0 => -(c₁ + c₂) * e' 0 + c₂ * e' 1 + c₁ * e' 3 = 0
    | 1 => c₂ * e' 0 - (c₁ + c₂) * e' 1 + c₁ * e' 3 = 0
    | 2 => c₁ * e' 0 - (c₁ + c₂) * e' 1 + c₂ * e' 3 = 0
    | 3 => c₁ * e' 0 + c₂ * e' 1 - (c₁ + c₂) * e' 3 = 0
  have hvan_ic0 (q : Fin 4)
      (hfail : ∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
        eval (vec23 (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q))
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 0 e t
            (miss2Vert (((0 : Fin 5).succAbove q).succAbove r) ((((0 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0) :
      ∀ e' : Fin 6 → K, vanEq0 q e' → eval e' QB = 0 := by
    intro e' heq
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
      (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
    rcases hq with rfl | rfl | rfl | rfl
    · have h := hfail ![e' 0, e' 1, e' 2, 0, 0, 0] ![0, e' 5, e' 4, e' 3] (by dsimp only [vanEq0] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 0 ![e' 0, e' 1, e' 2, 0, 0, 0] ![0, e' 5, e' 4, e' 3]) ((0 : Fin 5).succAbove 0) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic0.1
        change (match starIdxC 0 (Fin.insertNth 1 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![e' 0, 0, 0, e' 1, e' 2, 0] ![e' 5, 0, e' 4, e' 3] (by dsimp only [vanEq0] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 0 ![e' 0, 0, 0, e' 1, e' 2, 0] ![e' 5, 0, e' 4, e' 3]) ((0 : Fin 5).succAbove 1) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic0.2.1
        change (match starIdxC 0 (Fin.insertNth 2 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![0, e' 0, 0, e' 1, 0, e' 2] ![e' 5, e' 4, 0, e' 3] (by dsimp only [vanEq0] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 0 ![0, e' 0, 0, e' 1, 0, e' 2] ![e' 5, e' 4, 0, e' 3]) ((0 : Fin 5).succAbove 2) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic0.2.2.1
        change (match starIdxC 0 (Fin.insertNth 3 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![0, 0, e' 0, 0, e' 1, e' 2] ![e' 5, e' 4, e' 3, 0] (by dsimp only [vanEq0] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 0 ![0, 0, e' 0, 0, e' 1, e' 2] ![e' 5, e' 4, e' 3, 0]) ((0 : Fin 5).succAbove 3) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic0.2.2.2
        change (match starIdxC 0 (Fin.insertNth 4 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
  have hvan_ic2 (q : Fin 4)
      (hfail : ∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
        eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q))
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
            (miss2Vert (((2 : Fin 5).succAbove q).succAbove r) ((((2 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0) :
      ∀ e' : Fin 6 → K, vanEq2 q e' → eval e' QB = 0 := by
    intro e' heq
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
      (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
    rcases hq with rfl | rfl | rfl | rfl
    · have h := hfail ![e' 0, e' 3, e' 4, 0, 0, 0] ![0, e' 5, e' 2, e' 1] (by dsimp only [vanEq2] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 2 ![e' 0, e' 3, e' 4, 0, 0, 0] ![0, e' 5, e' 2, e' 1]) ((2 : Fin 5).succAbove 0) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.1
        change (match starIdxC 2 (Fin.insertNth 0 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![e' 0, 0, 0, e' 3, e' 4, 0] ![e' 5, 0, e' 2, e' 1] (by dsimp only [vanEq2] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 2 ![e' 0, 0, 0, e' 3, e' 4, 0] ![e' 5, 0, e' 2, e' 1]) ((2 : Fin 5).succAbove 1) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.2.1
        change (match starIdxC 2 (Fin.insertNth 1 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![0, e' 1, 0, e' 3, 0, e' 5] ![e' 4, e' 2, 0, e' 0] (by dsimp only [vanEq2] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 2 ![0, e' 1, 0, e' 3, 0, e' 5] ![e' 4, e' 2, 0, e' 0]) ((2 : Fin 5).succAbove 2) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.2.2.1
        change (match starIdxC 2 (Fin.insertNth 3 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![0, 0, e' 1, 0, e' 3, e' 5] ![e' 4, e' 2, e' 0, 0] (by dsimp only [vanEq2] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 2 ![0, 0, e' 1, 0, e' 3, e' 5] ![e' 4, e' 2, e' 0, 0]) ((2 : Fin 5).succAbove 3) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic2.2.2.2
        change (match starIdxC 2 (Fin.insertNth 4 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
  have hvan_ic4 (q : Fin 4)
      (hfail : ∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
        eval (vec23 (faceW2 (starEtaC 4 e t) ((4 : Fin 5).succAbove q))
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 4 e t
            (miss2Vert (((4 : Fin 5).succAbove q).succAbove r) ((((4 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0) :
      ∀ e' : Fin 6 → K, vanEq4 q e' → eval e' QB = 0 := by
    intro e' heq
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
      (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
    rcases hq with rfl | rfl | rfl | rfl
    · have h := hfail ![e' 2, e' 4, e' 5, 0, 0, 0] ![0, e' 3, e' 1, e' 0] (by dsimp only [vanEq4] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 4 ![e' 2, e' 4, e' 5, 0, 0, 0] ![0, e' 3, e' 1, e' 0]) ((4 : Fin 5).succAbove 0) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic4.1
        change (match starIdxC 4 (Fin.insertNth 0 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![e' 2, 0, 0, e' 4, e' 5, 0] ![e' 3, 0, e' 1, e' 0] (by dsimp only [vanEq4] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 4 ![e' 2, 0, 0, e' 4, e' 5, 0] ![e' 3, 0, e' 1, e' 0]) ((4 : Fin 5).succAbove 1) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic4.2.1
        change (match starIdxC 4 (Fin.insertNth 1 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![0, e' 2, 0, e' 4, 0, e' 5] ![e' 3, e' 1, 0, e' 0] (by dsimp only [vanEq4] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 4 ![0, e' 2, 0, e' 4, 0, e' 5] ![e' 3, e' 1, 0, e' 0]) ((4 : Fin 5).succAbove 2) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic4.2.2.1
        change (match starIdxC 4 (Fin.insertNth 2 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
    · have h := hfail ![0, 0, e' 2, 0, e' 4, e' 5] ![e' 3, e' 1, e' 0, 0] (by dsimp only [vanEq4] at heq; simp [nullPlane]; linear_combination heq)
      rw [eval_w2PolyOfPureE hWB_e] at h
      have hf : faceW2 (starEtaC 4 ![0, 0, e' 2, 0, e' 4, e' 5] ![e' 3, e' 1, e' 0, 0]) ((4 : Fin 5).succAbove 3) = e' := by
        funext k; unfold faceW2 starEtaC
        have htab := congrArg (fun f : Fin 6 → _ ↦ f k) starIdxC_faceW2_ic4.2.2.2
        change (match starIdxC 4 (Fin.insertNth 3 true (w2Vert4 k)) with | some (Sum.inl r) => _ | some (Sum.inr r) => _ | none => 0) = e' k
        rw [htab]; fin_cases k <;> rfl
      rwa [hf] at h
  -- Helper 4: Given a single `(ic = 2, q)` satisfying (H1) in the degenerate cases `c₂ = 0` (`q ∈ {0, 1}`)
  -- or `c₁ + c₂ = 0` (`q ∈ {1, 2}`), kill `∂_{y_q} W_R = 0` on `vec23`, then fire `pure_e_domino_all_y`!
  have hkill_pderiv_ic2_two_eq (q r₁ r₂ r₃ : Fin 4)
      (hdistinct : r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ q ≠ r₁ ∧ q ≠ r₂ ∧ q ≠ r₃)
      (hnull_eq : ∀ t : Fin 4 → K, t r₁ = t r₂ → nullPlane c₁ c₂ q t)
      (hH1q : ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
        eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q))
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
            (miss2Vert (((2 : Fin 5).succAbove q).succAbove r) ((((2 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0))
      (hkill_BCD : ∀ (B C D : MvPolynomial (Fin 6) K),
        (∀ k : Fin 6, B.degreeOf k ≤ 1) → (∀ k : Fin 6, C.degreeOf k ≤ 1) → (∀ k : Fin 6, D.degreeOf k ≤ 1) →
        starLPolyC 2 c₁ c₂ r₁ * B + starLPolyC 2 c₁ c₂ r₂ * C = 0 →
        starCPolyC 2 c₁ c₂ r₁ * B + starCPolyC 2 c₁ c₂ r₂ * C + MvPolynomial.C s * D = 0 →
        B = 0 ∧ C = 0 ∧ D = 0) :
      ∀ (e : Fin 6 → K) (y : Fin 4 → K), eval (vec23 e y) (pderiv (lagW3 q) W_R) = 0 := by
    have hWB_pd0 : pderiv (lagW3 q) W_B = 0 := by
      ext d; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hc0 : W_B.coeff (d + Finsupp.single (lagW3 q) 1) = 0
      · rw [hc0, zero_mul]
      · exfalso
        have h2 := hWB_e _ (mem_support_iff.mpr hc0) (lagW3 q) (Finsupp.mem_support_iff.mpr (by simp))
        rw [wt_lagW3_kw] at h2; omega
    set Pq := pderiv (lagW3 q) W_R
    have hPq_ma : IsMultiAffine Pq := fun v ↦ (pderiv_degreeOf_le_bt (lagW3 q) v W_R).trans (hWR_ma v)
    have hPq_q0 : Pq.degreeOf (lagW3 q) = 0 := degreeOf_pderiv_self_eq_zero_bt (hWR_ma (lagW3 q))
    -- Fix `y₃ : K` and slice `Pq` at `y r₃ = y₃, y r₁ = 0, y r₂ = 0` (and its `r₁, r₂` derivatives) into `Fin 6` polynomials `A, B, C, D`!
    have hfixed_y3 (y₃ : K) :
        ∀ (e : Fin 6 → K) (y : Fin 4 → K), y r₃ = y₃ → eval (vec23 e y) Pq = 0 := by
      let sub0 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
        if Cube.weight v = 2 then X (w2Idx4 v)
        else if v = lagW3 r₃ then MvPolynomial.C y₃ else 0
      let A : MvPolynomial (Fin 6) K := eval₂ MvPolynomial.C sub0 (pderiv (lagW3 r₁) (pderiv (lagW3 r₂) Pq))
      let B : MvPolynomial (Fin 6) K := eval₂ MvPolynomial.C sub0 (pderiv (lagW3 r₁) Pq)
      let C' : MvPolynomial (Fin 6) K := eval₂ MvPolynomial.C sub0 (pderiv (lagW3 r₂) Pq)
      let D : MvPolynomial (Fin 6) K := eval₂ MvPolynomial.C sub0 Pq
      have hsub0_ma (F : MvPolynomial (Vertex 4) K) (hF : IsMultiAffine F) (k : Fin 6) :
          (eval₂ MvPolynomial.C sub0 F).degreeOf k ≤ 1 := by
        conv_lhs => rw [F.as_sum, eval₂_sum]
        refine (degreeOf_sum_le k _ _).trans (Finset.sup_le fun d hd ↦ ?_)
        rw [eval₂_monomial]; refine (degreeOf_mul_le k _ _).trans ?_; rw [degreeOf_C, zero_add]
        refine (degreeOf_prod_le k _ _).trans ?_
        have hterm : ∀ v ∈ d.support, ((sub0 v) ^ d v).degreeOf k ≤ if v = w2Vert4 k then d v else 0 := fun v _ ↦ by
          refine (degreeOf_pow_le k _ _).trans ?_; dsimp only [sub0]
          by_cases h2 : Cube.weight v = 2
          · rw [ite_eq_left h2, degreeOf_X]
            by_cases hvk : v = w2Vert4 k
            · subst hvk; rw [w2Idx4_w2Vert4_kw]; simp
            · have hne : w2Idx4 v ≠ k := fun h ↦ hvk (by rw [← w2Vert4_w2Idx4_kw v h2, h])
              simp [hvk, Ne.symm hne]
          · rw [ite_eq_right h2]
            split_ifs <;> simp [degreeOf_C, degreeOf_zero]
        refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_ite_eq']
        split_ifs with hv
        · exact (monomial_le_degreeOf (w2Vert4 k) hd).trans (hF (w2Vert4 k))
        · exact Nat.zero_le _
      have hdecomp (e : Fin 6 → K) (y : Fin 4 → K) (hy3 : y r₃ = y₃) :
          eval (vec23 e y) Pq =
            eval e A * y r₁ * y r₂ + eval e B * y r₁ + eval e C' * y r₂ + eval e D := by
        -- Expand linearly in `lagW3 r₁`, then in `lagW3 r₂`!
        let v0 : Vertex 4 → K := fun v ↦ eval e (sub0 v)
        have hsub_ev (F : MvPolynomial (Vertex 4) K) : eval e (eval₂ MvPolynomial.C sub0 F) = eval v0 F :=
          eval_eval₂_C_kw sub0 e F
        have hvec_eq : eval (vec23 e y) Pq = eval (update (update v0 (lagW3 r₁) (y r₁)) (lagW3 r₂) (y r₂)) Pq := by
          have hv_eq : ∀ w : Vertex 4, w ≠ lagW3 q →
              vec23 e y w = update (update v0 (lagW3 r₁) (y r₁)) (lagW3 r₂) (y r₂) w := fun w hwq ↦ by
            by_cases hwr2 : w = lagW3 r₂
            · subst hwr2; simp [vec23, wt_lagW3_kw, lagW3Idx_lagW3_kw]
            · rw [update_of_ne hwr2]
              by_cases hwr1 : w = lagW3 r₁
              · subst hwr1; simp [vec23, wt_lagW3_kw, lagW3Idx_lagW3_kw]
              · rw [update_of_ne hwr1]; unfold vec23 v0 sub0
                by_cases h2 : Cube.weight w = 2
                · simp [h2]
                · rw [ite_eq_right h2, ite_eq_right h2]
                  by_cases h3 : Cube.weight w = 3
                  · rw [ite_eq_left h3]
                    have hwr3 : w = lagW3 r₃ := by
                      have hall : ∀ (a b c d x : Fin 4), a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
                          x = a ∨ x = b ∨ x = c ∨ x = d := by decide
                      rcases hall r₁ r₂ r₃ q (lagW3Idx w) hdistinct.1 hdistinct.2.1 hdistinct.2.2.1
                          hdistinct.2.2.2.1 hdistinct.2.2.2.2.1 hdistinct.2.2.2.2.2 with h | h | h | h
                      · exact absurd (by rw [← lagW3_lagW3Idx_kw w h3, h]) hwr1
                      · exact absurd (by rw [← lagW3_lagW3Idx_kw w h3, h]) hwr2
                      · rw [← lagW3_lagW3Idx_kw w h3, h]
                      · exact absurd (by rw [← lagW3_lagW3Idx_kw w h3, h]) hwq
                    subst hwr3; simp [lagW3Idx_lagW3_kw, hy3]
                  · have hne3 : w ≠ lagW3 r₃ := fun h ↦ h3 (by rw [h, wt_lagW3_kw])
                    simp [h3, hne3]
          exact eval_eq_of_degreeOf_eq_zero_kw hPq_q0 _ _ hv_eq
        have hstep2 : eval (update (update v0 (lagW3 r₁) (y r₁)) (lagW3 r₂) (y r₂)) Pq =
            eval (update v0 (lagW3 r₁) (y r₁)) Pq +
            y r₂ * eval (update v0 (lagW3 r₁) (y r₁)) (pderiv (lagW3 r₂) Pq) := by
          have h := eval_update_linear_kw (hPq_ma (lagW3 r₂)) (update v0 (lagW3 r₁) (y r₁)) (y r₂)
          have hne12 : lagW3 r₁ ≠ lagW3 r₂ := fun h ↦ hdistinct.1 (by have := congrArg lagW3Idx h; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this)
          have hcomm : update (update v0 (lagW3 r₁) (y r₁)) (lagW3 r₂) 0 = update v0 (lagW3 r₁) (y r₁) := by
            funext w; by_cases hw : w = lagW3 r₂
            · subst hw; rw [update_self, update_of_ne hne12.symm]
              simp [v0, sub0, show Cube.weight (lagW3 r₂) ≠ 2 by rw [wt_lagW3_kw]; omega,
                show lagW3 r₂ ≠ lagW3 r₃ from fun h ↦ hdistinct.2.2.1 (by have := congrArg lagW3Idx h; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this)]
            · rw [update_of_ne hw]
          rw [hcomm, add_comm] at h; exact h
        have hzero_r1 : update v0 (lagW3 r₁) 0 = v0 := by
          funext w; by_cases hw : w = lagW3 r₁
          · subst hw; simp [v0, sub0, show Cube.weight (lagW3 r₁) ≠ 2 by rw [wt_lagW3_kw]; omega,
              show lagW3 r₁ ≠ lagW3 r₃ from fun h ↦ hdistinct.2.1 (by have := congrArg lagW3Idx h; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this)]
          · rw [update_of_ne hw]
        have hstep1a := eval_update_linear_kw (hPq_ma (lagW3 r₁)) v0 (y r₁)
        rw [hzero_r1] at hstep1a
        have hstep1b := eval_update_linear_kw ((pderiv_degreeOf_le_bt (lagW3 r₂) (lagW3 r₁) Pq).trans (hPq_ma (lagW3 r₁))) v0 (y r₁)
        rw [hzero_r1] at hstep1b
        rw [hvec_eq, hstep2, hstep1a, hstep1b]
        dsimp only [A, B, C', D]; rw [hsub_ev, hsub_ev, hsub_ev, hsub_ev]; ring
      have hopen_ne : QB * starLPolyC 2 c₁ c₂ r₁ * starLPolyC 2 c₁ c₂ r₂ * starLPolyC 2 c₁ c₂ r₃ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hQB_ne (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc r₁))
          (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc r₂))
          (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc r₃)
      have hpoint (e : Fin 6 → K) (he : eval e (QB * starLPolyC 2 c₁ c₂ r₁ * starLPolyC 2 c₁ c₂ r₂ * starLPolyC 2 c₁ c₂ r₃) ≠ 0) :
          eval e A = 0 ∧
          eval e (starLPolyC 2 c₁ c₂ r₁ * B + starLPolyC 2 c₁ c₂ r₂ * C') = 0 ∧
          eval e (starCPolyC 2 c₁ c₂ r₁ * B + starCPolyC 2 c₁ c₂ r₂ * C' + MvPolynomial.C s * D) = 0 := by
        simp only [map_mul] at he
        have hQe := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul he))
        have hLr1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul he))
        have hLr2 := right_ne_zero_of_mul (left_ne_zero_of_mul he)
        have hLr3 := right_ne_zero_of_mul he
        let t_of (u : K) : Fin 4 → K := fun r ↦
          if r = r₁ ∨ r = r₂ then u
          else if r = r₃ then (s * y₃ - eval e (starCPolyC 2 c₁ c₂ r₃)) / eval e (starLPolyC 2 c₁ c₂ r₃)
          else 0
        have hnull_u (u : K) : nullPlane c₁ c₂ q (t_of u) :=
          hnull_eq (t_of u) (by simp [t_of])
        have hz_r1 (u : K) : (eval e (starLPolyC 2 c₁ c₂ r₁) * t_of u r₁ + eval e (starCPolyC 2 c₁ c₂ r₁)) / s =
            (eval e (starLPolyC 2 c₁ c₂ r₁) * u + eval e (starCPolyC 2 c₁ c₂ r₁)) / s := by simp [t_of]
        have hz_r2 (u : K) : (eval e (starLPolyC 2 c₁ c₂ r₂) * t_of u r₂ + eval e (starCPolyC 2 c₁ c₂ r₂)) / s =
            (eval e (starLPolyC 2 c₁ c₂ r₂) * u + eval e (starCPolyC 2 c₁ c₂ r₂)) / s := by simp [t_of]
        have hz_r3 (u : K) : (eval e (starLPolyC 2 c₁ c₂ r₃) * t_of u r₃ + eval e (starCPolyC 2 c₁ c₂ r₃)) / s = y₃ := by
          dsimp only [t_of]; rw [ite_eq_right (by push Not; exact ⟨hdistinct.2.1.symm, hdistinct.2.2.1.symm⟩), ite_eq_left rfl,
            mul_div_cancel₀ _ hLr3]; field_simp [hs]; ring
        set l1 := eval e (starLPolyC 2 c₁ c₂ r₁)
        set l2 := eval e (starLPolyC 2 c₁ c₂ r₂)
        set k1 := eval e (starCPolyC 2 c₁ c₂ r₁)
        set k2 := eval e (starCPolyC 2 c₁ c₂ r₂)
        let p : Polynomial K :=
          Polynomial.C (l1 * l2 * eval e A / s ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C ((l1 * k2 + l2 * k1) * eval e A / s ^ 2 + (l1 * eval e B + l2 * eval e C') / s) * Polynomial.X +
          Polynomial.C (k1 * k2 * eval e A / s ^ 2 + (k1 * eval e B + k2 * eval e C') / s + eval e D)
        have hp0 : p = 0 := Polynomial.funext fun u ↦ by
          have hwr := nullPlane_wronskian_of_cross (Or.inr (Or.inl rfl)) hc hs hWB_ma hWR_ma hcross q
            (by push Not at hH1q; exact hH1q) e (t_of u) (hnull_u u)
          dsimp only at hwr
          rw [hWB_pd0, map_zero, zero_mul, eval_w2PolyOfPureE hWB_e] at hwr
          have hval := (mul_eq_zero.mp hwr.symm).resolve_left hQe
          rw [hdecomp e _ (hz_r3 u)] at hval
          change eval e A * ((l1 * t_of u r₁ + k1) / s) * ((l2 * t_of u r₂ + k2) / s) +
              eval e B * ((l1 * t_of u r₁ + k1) / s) + eval e C' * ((l2 * t_of u r₂ + k2) / s) + eval e D = 0 at hval
          rw [hz_r1 u, hz_r2 u] at hval
          simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
          field_simp [hs] at hval ⊢; linear_combination hval
        have hc2 := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp0
        have hc1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) hp0
        have hc0 := congrArg (fun f : Polynomial K ↦ f.coeff 0) hp0
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C, Polynomial.coeff_zero, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
          OfNat.one_ne_ofNat, zero_add, add_zero] at hc2 hc1 hc0
        have hA0 : eval e A = 0 :=
          (mul_eq_zero.mp ((div_eq_zero_iff.mp hc2).resolve_right (pow_ne_zero 2 hs))).resolve_left (mul_ne_zero hLr1 hLr2)
        rw [hA0, mul_zero, zero_div, zero_add] at hc1 hc0
        have h1 : eval e (starLPolyC 2 c₁ c₂ r₁ * B + starLPolyC 2 c₁ c₂ r₂ * C') = 0 := by
          simp only [map_add, map_mul]; exact (div_eq_zero_iff.mp hc1).resolve_right hs
        have h0 : eval e (starCPolyC 2 c₁ c₂ r₁ * B + starCPolyC 2 c₁ c₂ r₂ * C' + MvPolynomial.C s * D) = 0 := by
          simp only [map_add, map_mul, eval_C]
          field_simp [hs] at hc0; linear_combination hc0
        exact ⟨hA0, h1, h0⟩
      have hA0 : A = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen_ne fun e he ↦ (hpoint e he).1
      have hBC : starLPolyC 2 c₁ c₂ r₁ * B + starLPolyC 2 c₁ c₂ r₂ * C' = 0 :=
        CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen_ne fun e he ↦ (hpoint e he).2.1
      have hBCD : starCPolyC 2 c₁ c₂ r₁ * B + starCPolyC 2 c₁ c₂ r₂ * C' + MvPolynomial.C s * D = 0 :=
        CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen_ne fun e he ↦ (hpoint e he).2.2
      have hB_ma : ∀ k : Fin 6, B.degreeOf k ≤ 1 := hsub0_ma _ (fun v ↦ (pderiv_degreeOf_le_bt (lagW3 r₁) v Pq).trans (hPq_ma v))
      have hC_ma : ∀ k : Fin 6, C'.degreeOf k ≤ 1 := hsub0_ma _ (fun v ↦ (pderiv_degreeOf_le_bt (lagW3 r₂) v Pq).trans (hPq_ma v))
      have hD_ma : ∀ k : Fin 6, D.degreeOf k ≤ 1 := hsub0_ma _ hPq_ma
      obtain ⟨hB0, hC0, hD0⟩ := hkill_BCD B C' D hB_ma hC_ma hD_ma hBC hBCD
      intro e y hy3
      rw [hdecomp e y hy3, hA0, hB0, hC0, hD0]; simp
    intro e y
    exact hfixed_y3 (y r₃) e y rfl
  -- Now dispatch the 4 cases of `(c₁, c₂)`!
  by_cases hc1 : c₁ = 0
  · -- Case 1: `c₁ = 0, c₂ ≠ 0`: one of `ic ∈ {0, 2, 4}` satisfies (H1) for all 4 `q`!
    have hc2 : c₂ ≠ 0 := hc.resolve_left (fun h ↦ h hc1)
    by_cases h0 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
        eval (vec23 (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q))
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 0 e t
            (miss2Vert (((0 : Fin 5).succAbove q).succAbove r) ((((0 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0)
    · exact hdone_of_good (Or.inl rfl) h0
    · by_cases h4 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
          eval (vec23 (faceW2 (starEtaC 4 e t) ((4 : Fin 5).succAbove q))
            (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 4 e t
              (miss2Vert (((4 : Fin 5).succAbove q).succAbove r) ((((4 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0)
      · exact hdone_of_good (Or.inr (Or.inr rfl)) h4
      · refine hdone_of_good (Or.inr (Or.inl rfl)) fun q2 hfail2 ↦ ?_
        push Not at h0 h4
        obtain ⟨q0, hfail0⟩ := h0
        obtain ⟨q4, hfail4⟩ := h4
        have hv0 := hvan_ic0 q0 hfail0
        have hv2 := hvan_ic2 q2 hfail2
        have hv4 := hvan_ic4 q4 hfail4
        apply hQB_ne
        have hq2c : q2 = 0 ∨ q2 = 1 ∨ q2 = 2 ∨ q2 = 3 :=
          (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q2
        have hq0c : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 ∨ q0 = 3 :=
          (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q0
        have hq4c : q4 = 0 ∨ q4 = 1 ∨ q4 = 2 ∨ q4 = 3 :=
          (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q4
        rcases hq2c with rfl | rfl | rfl | rfl
        · -- `q2 = 0`: `e_1 - e_2 = 0` vs `ic = 4` (`e_1 - e_0 = 0` or `e_1 - e_3 = 0`) at `i = 1`!
          have hv2' : ∀ e' : Fin 6 → K, (1 : K) * e' 1 + eval e' (-X 2) = 0 → eval e' QB = 0 := fun e' he ↦
            hv2 e' (by dsimp only [vanEq2]; rw [hc1]; simp at he; linear_combination -c₂ * he)
          rcases hq4c with rfl | rfl | rfl | rfl
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 0) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 0) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination c₂ * he))
        · -- `q2 = 1`: `e_1 - e_2 = 0` vs `ic = 4` at `i = 1`!
          have hv2' : ∀ e' : Fin 6 → K, (1 : K) * e' 1 + eval e' (-X 2) = 0 → eval e' QB = 0 := fun e' he ↦
            hv2 e' (by dsimp only [vanEq2]; rw [hc1]; simp at he; linear_combination c₂ * he)
          rcases hq4c with rfl | rfl | rfl | rfl
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 0) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 0) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 1) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv4 e' (by dsimp only [vanEq4]; rw [hc1]; simp at he; linear_combination c₂ * he))
        · -- `q2 = 2`: `e_4 - e_2 = 0` vs `ic = 0` (`e_4 - e_3 = 0` or `e_4 - e_5 = 0`) at `i = 4`!
          have hv2' : ∀ e' : Fin 6 → K, (1 : K) * e' 4 + eval e' (-X 2) = 0 → eval e' QB = 0 := fun e' he ↦
            hv2 e' (by dsimp only [vanEq2]; rw [hc1]; simp at he; linear_combination c₂ * he)
          rcases hq0c with rfl | rfl | rfl | rfl
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 5) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 5) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination c₂ * he))
        · -- `q2 = 3`: `e_4 - e_2 = 0` vs `ic = 0` at `i = 4`!
          have hv2' : ∀ e' : Fin 6 → K, (1 : K) * e' 4 + eval e' (-X 2) = 0 → eval e' QB = 0 := fun e' he ↦
            hv2 e' (by dsimp only [vanEq2]; rw [hc1]; simp at he; linear_combination -c₂ * he)
          rcases hq0c with rfl | rfl | rfl | rfl
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 3) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 5) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination -c₂ * he))
          · exact eq_zero_of_vanish_two_hyperplanes (L₂ := -X 5) (hQB_ma 4) one_ne_zero one_ne_zero (by simp [degreeOf_X]) (by simp [degreeOf_X])
              (fun h ↦ by have := congrArg (eval ![0, 0, 1, 0, 0, 0]) h; simp at this)
              hv2' (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc1]; simp at he; linear_combination c₂ * he))
  · by_cases hc2 : c₂ = 0
    · -- Case 2: `c₂ = 0, c₁ ≠ 0`: on `ic = 2`, EITHER `q = 0` OR `q = 1` satisfies (H1)!
      have h01 : (¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ 0 t →
            eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove 0))
              (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
                (miss2Vert (((2 : Fin 5).succAbove 0).succAbove r) ((((2 : Fin 5).succAbove 0).succAbove r).succAbove a))) / s)) W_B = 0)) ∨
          (¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ 1 t →
            eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove 1))
              (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
                (miss2Vert (((2 : Fin 5).succAbove 1).succAbove r) ((((2 : Fin 5).succAbove 1).succAbove r).succAbove a))) / s)) W_B = 0)) := by
        by_contra hboth; push Not at hboth
        have hv0 := hvan_ic2 0 hboth.1
        have hv1 := hvan_ic2 1 hboth.2
        exact hQB_ne (eq_zero_of_vanish_two_hyperplanes (L₁ := -X 1) (L₂ := -X 2) (hQB_ma 5) one_ne_zero one_ne_zero
          (by simp [degreeOf_X]) (by simp [degreeOf_X])
          (fun h ↦ by have := congrArg (eval ![0, 1, 0, 0, 0, 0]) h; simp at this)
          (fun e' he ↦ hv0 e' (by dsimp only [vanEq2]; rw [hc2]; simp at he; linear_combination c₁ * he))
          (fun e' he ↦ hv1 e' (by dsimp only [vanEq2]; rw [hc2]; simp at he; linear_combination c₁ * he)))
      rcases h01 with hH1_0 | hH1_1
      · refine hdone_of_all_pderiv0 (pure_e_domino_all_y hc hs hWB_e hWB_ne hWR_ma hcross
          (hkill_pderiv_ic2_two_eq 0 1 3 2 (by decide) (fun t ht ↦ by simp [nullPlane, hc2, ht]) hH1_0 ?_))
        intro B C' D hB_ma hC_ma hD_ma hLC hCC
        -- `L_1 C_3 - L_3 C_1 = L_1 * L_3 * (X 1 - X 3)`, and `L_3 * (X 1 - X 3)` has `deg_1 = 2`, while `D` has `deg_1 ≤ 1`!
        have hid : starLPolyC 2 c₁ c₂ 1 * starCPolyC 2 c₁ c₂ 3 - starLPolyC 2 c₁ c₂ 3 * starCPolyC 2 c₁ c₂ 1 =
            starLPolyC 2 c₁ c₂ 1 * (starLPolyC 2 c₁ c₂ 3 * (X 1 - X 3)) := by
          unfold starLPolyC starCPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2, add_zero, zero_mul, sub_zero, map_zero]; ring
        have hmul0 : starLPolyC 2 c₁ c₂ 1 * (starLPolyC 2 c₁ c₂ 3 * (X 1 - X 3) * C' + MvPolynomial.C s * D) = 0 := by
          have h1 : starLPolyC 2 c₁ c₂ 1 * (starCPolyC 2 c₁ c₂ 1 * B + starCPolyC 2 c₁ c₂ 3 * C' + MvPolynomial.C s * D) -
              starCPolyC 2 c₁ c₂ 1 * (starLPolyC 2 c₁ c₂ 1 * B + starLPolyC 2 c₁ c₂ 3 * C') = 0 := by
            rw [hCC, hLC]; ring
          linear_combination h1 - C' * hid
        have hrel : (starLPolyC 2 c₁ c₂ 3 * (X 1 - X 3)) * C' = MvPolynomial.C (-s) * D := by
          have h0 := (mul_eq_zero.mp hmul0).resolve_left (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc 1)
          rw [map_neg]; linear_combination h0
        have hP2 : (starLPolyC 2 c₁ c₂ 3 * (X 1 - X 3)).degreeOf 1 = 2 := by
          refine degreeOf_lin_mul_eq_two hc1 one_ne_zero ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2, add_zero, zero_mul, sub_zero, map_zero]
            exact (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_mul_le 1 _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X]; simp))
              ((degreeOf_mul_le 1 _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X]; simp)))
          · exact (degreeOf_sub_le 1 _ _).trans (max_le (by simp) (by simp [degreeOf_X]))
          · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, hc2, pderiv_X]
          · simp [pderiv_X]
        have hC0 : C' = 0 := eq_zero_of_deg2_mul_eq_deg0_mul_le1 hrel hP2 (by simp) (hD_ma 1)
        have hB0 : B = 0 := by
          rw [hC0, mul_zero, add_zero] at hLC
          exact (mul_eq_zero.mp hLC).resolve_left (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc 1)
        have hD0 : D = 0 := by
          rw [hB0, hC0, mul_zero, mul_zero, add_zero, zero_add] at hCC
          exact (mul_eq_zero.mp hCC).resolve_left (by simp [hs])
        exact ⟨hB0, hC0, hD0⟩
      · refine hdone_of_all_pderiv0 (pure_e_domino_all_y hc hs hWB_e hWB_ne hWR_ma hcross
          (hkill_pderiv_ic2_two_eq 1 0 2 3 (by decide) (fun t ht ↦ by simp [nullPlane, hc2, ht]) hH1_1 ?_))
        intro B C' D hB_ma hC_ma hD_ma hLC hCC
        -- `L_2 C_0 - L_0 C_2 = L_2 * L_0 * (X 4 - X 3)`, and `L_0 * (X 4 - X 3)` has `deg_4 = 2`, while `D` has `deg_4 ≤ 1`!
        have hid : starLPolyC 2 c₁ c₂ 2 * starCPolyC 2 c₁ c₂ 0 - starLPolyC 2 c₁ c₂ 0 * starCPolyC 2 c₁ c₂ 2 =
            starLPolyC 2 c₁ c₂ 2 * (starLPolyC 2 c₁ c₂ 0 * (X 4 - X 3)) := by
          unfold starLPolyC starCPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2, add_zero, zero_mul, sub_zero, map_zero]; ring
        have hmul0 : starLPolyC 2 c₁ c₂ 2 * (starLPolyC 2 c₁ c₂ 0 * (X 4 - X 3) * B + MvPolynomial.C s * D) = 0 := by
          have h1 : starLPolyC 2 c₁ c₂ 2 * (starCPolyC 2 c₁ c₂ 0 * B + starCPolyC 2 c₁ c₂ 2 * C' + MvPolynomial.C s * D) -
              starCPolyC 2 c₁ c₂ 2 * (starLPolyC 2 c₁ c₂ 0 * B + starLPolyC 2 c₁ c₂ 2 * C') = 0 := by
            rw [hCC, hLC]; ring
          linear_combination h1 - B * hid
        have hrel : (starLPolyC 2 c₁ c₂ 0 * (X 4 - X 3)) * B = MvPolynomial.C (-s) * D := by
          have h0 := (mul_eq_zero.mp hmul0).resolve_left (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc 2)
          rw [map_neg]; linear_combination h0
        have hP2 : (starLPolyC 2 c₁ c₂ 0 * (X 4 - X 3)).degreeOf 4 = 2 := by
          refine degreeOf_lin_mul_eq_two hc1 one_ne_zero ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2, add_zero, zero_mul, sub_zero, map_zero]
            exact (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_mul_le 4 _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X]; simp))
              ((degreeOf_mul_le 4 _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X]; simp)))
          · exact (degreeOf_sub_le 4 _ _).trans (max_le (by simp) (by simp [degreeOf_X]))
          · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, hc2, pderiv_X]
          · simp [pderiv_X]
        have hB0 : B = 0 := eq_zero_of_deg2_mul_eq_deg0_mul_le1 hrel hP2 (by simp) (hD_ma 4)
        have hC0 : C' = 0 := by
          rw [hB0, mul_zero, zero_add] at hLC
          exact (mul_eq_zero.mp hLC).resolve_left (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc 2)
        have hD0 : D = 0 := by
          rw [hB0, hC0, mul_zero, mul_zero, add_zero, zero_add] at hCC
          exact (mul_eq_zero.mp hCC).resolve_left (by simp [hs])
        exact ⟨hB0, hC0, hD0⟩
    · by_cases hc12 : c₁ + c₂ = 0
      · -- Case 3: `c₁ + c₂ = 0, c₁ ≠ 0`: EITHER `ic = 0` satisfies (H1) for all 4 `q`, OR `ic = 2` satisfies (H1) at `q = 1` or `q = 2`!
        have hc2_eq : c₂ = -c₁ := by linear_combination hc12
        by_cases h0 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
            eval (vec23 (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q))
              (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 0 e t
                (miss2Vert (((0 : Fin 5).succAbove q).succAbove r) ((((0 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0)
        · exact hdone_of_good (Or.inl rfl) h0
        · have h12 : (¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ 1 t →
                eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove 1))
                  (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
                    (miss2Vert (((2 : Fin 5).succAbove 1).succAbove r) ((((2 : Fin 5).succAbove 1).succAbove r).succAbove a))) / s)) W_B = 0)) ∨
              (¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ 2 t →
                eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove 2))
                  (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
                    (miss2Vert (((2 : Fin 5).succAbove 2).succAbove r) ((((2 : Fin 5).succAbove 2).succAbove r).succAbove a))) / s)) W_B = 0)) := by
            by_contra hboth; push Not at hboth h0
            obtain ⟨q0, hfail0⟩ := h0
            have hv0 := hvan_ic0 q0 hfail0
            have hv1 := hvan_ic2 1 hboth.1
            have hv2 := hvan_ic2 2 hboth.2
            apply hQB_ne
            have hq0c : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 ∨ q0 = 3 :=
              (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q0
            rcases hq0c with rfl | rfl | rfl | rfl
            · exact eq_zero_of_vanish_two_hyperplanes (L₁ := -X 1) (L₂ := -X 4) (hQB_ma 5) one_ne_zero one_ne_zero
                (by simp [degreeOf_X]) (by simp [degreeOf_X])
                (fun h ↦ by have := congrArg (eval ![0, 1, 0, 0, 0, 0]) h; simp at this)
                (fun e' he ↦ hv1 e' (by dsimp only [vanEq2]; rw [hc2_eq]; simp at he; linear_combination c₁ * he))
                (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc2_eq]; simp at he; linear_combination c₁ * he))
            · exact eq_zero_of_vanish_two_hyperplanes (L₁ := -X 1) (L₂ := -X 3) (hQB_ma 5) one_ne_zero one_ne_zero
                (by simp [degreeOf_X]) (by simp [degreeOf_X])
                (fun h ↦ by have := congrArg (eval ![0, 1, 0, 0, 0, 0]) h; simp at this)
                (fun e' he ↦ hv1 e' (by dsimp only [vanEq2]; rw [hc2_eq]; simp at he; linear_combination c₁ * he))
                (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc2_eq]; simp at he; linear_combination c₁ * he))
            · exact eq_zero_of_vanish_two_hyperplanes (L₁ := -X 1) (L₂ := -X 3) (hQB_ma 5) one_ne_zero one_ne_zero
                (by simp [degreeOf_X]) (by simp [degreeOf_X])
                (fun h ↦ by have := congrArg (eval ![0, 1, 0, 0, 0, 0]) h; simp at this)
                (fun e' he ↦ hv1 e' (by dsimp only [vanEq2]; rw [hc2_eq]; simp at he; linear_combination c₁ * he))
                (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc2_eq]; simp at he; linear_combination -c₁ * he))
            · exact eq_zero_of_vanish_two_hyperplanes (L₁ := -X 0) (L₂ := -X 3) (hQB_ma 4) one_ne_zero one_ne_zero
                (by simp [degreeOf_X]) (by simp [degreeOf_X])
                (fun h ↦ by have := congrArg (eval ![1, 0, 0, 0, 0, 0]) h; simp at this)
                (fun e' he ↦ hv2 e' (by dsimp only [vanEq2]; rw [hc2_eq]; simp at he; linear_combination -c₁ * he))
                (fun e' he ↦ hv0 e' (by dsimp only [vanEq0]; rw [hc2_eq]; simp at he; linear_combination -c₁ * he))
          -- Helper for both `q = 1` and `q = 2` (`r₁ = 0, r₂ = 3`): our 10-line `pderiv 3` kill!
          have hkill_03 : ∀ (B C' D : MvPolynomial (Fin 6) K),
              (∀ k : Fin 6, B.degreeOf k ≤ 1) → (∀ k : Fin 6, C'.degreeOf k ≤ 1) → (∀ k : Fin 6, D.degreeOf k ≤ 1) →
              starLPolyC 2 c₁ c₂ 0 * B + starLPolyC 2 c₁ c₂ 3 * C' = 0 →
              starCPolyC 2 c₁ c₂ 0 * B + starCPolyC 2 c₁ c₂ 3 * C' + MvPolynomial.C s * D = 0 →
              B = 0 ∧ C' = 0 ∧ D = 0 := by
            intro B C' D hB_ma hC_ma hD_ma hLC hCC
            have hid : starLPolyC 2 c₁ c₂ 0 * starCPolyC 2 c₁ c₂ 3 - starLPolyC 2 c₁ c₂ 3 * starCPolyC 2 c₁ c₂ 0 =
                starLPolyC 2 c₁ c₂ 0 * (starLPolyC 2 c₁ c₂ 3 * (X 4 - X 1)) := by
              unfold starLPolyC starCPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2_eq, add_neg_cancel, map_zero, map_neg]; ring
            have hmul0 : starLPolyC 2 c₁ c₂ 0 * (starLPolyC 2 c₁ c₂ 3 * (X 4 - X 1) * C' + MvPolynomial.C s * D) = 0 := by
              have h1 : starLPolyC 2 c₁ c₂ 0 * (starCPolyC 2 c₁ c₂ 0 * B + starCPolyC 2 c₁ c₂ 3 * C' + MvPolynomial.C s * D) -
                  starCPolyC 2 c₁ c₂ 0 * (starLPolyC 2 c₁ c₂ 0 * B + starLPolyC 2 c₁ c₂ 3 * C') = 0 := by
                rw [hCC, hLC]; ring
              linear_combination h1 - C' * hid
            have hrel : MvPolynomial.C c₁ * (X 3 - X 0) * (X 4 - X 1) * C' + MvPolynomial.C s * D = 0 := by
              have h0 := (mul_eq_zero.mp hmul0).resolve_left (starLPolyC_ne_zero (Or.inr (Or.inl rfl)) hc 0)
              have hL3 : starLPolyC 2 c₁ c₂ 3 = MvPolynomial.C c₁ * (X 3 - X 0) := by
                unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2_eq, add_neg_cancel, map_zero, map_neg]; ring
              rw [hL3] at h0; linear_combination h0
            -- Take `pderiv 3 (pderiv 3 _)` of `hrel`: since `D.degreeOf 3 ≤ 1` and `C'.degreeOf 3 ≤ 1`,
            -- we get `2 * c₁ * (X 4 - X 1) * pderiv 3 C' = 0` ⇒ `pderiv 3 C' = 0`!
            have hpd2_zero (P : MvPolynomial (Fin 6) K) (hP : P.degreeOf 3 ≤ 1) : pderiv 3 (pderiv 3 P) = 0 := by
              have hd0 := degreeOf_pderiv_self_eq_zero_bt hP
              ext m; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
              have h0 : (pderiv 3 P).coeff (m + Finsupp.single 3 1) = 0 := by
                by_contra hne
                have := monomial_le_degreeOf 3 (mem_support_iff.mpr hne)
                rw [hd0, Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
              rw [h0, zero_mul]
            have hpd_rel := congrArg (fun P ↦ pderiv 3 (pderiv 3 P)) hrel
            simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X, Pi.single_apply,
              show (0 : Fin 6) ≠ 3 by decide, show (1 : Fin 6) ≠ 3 by decide, show (4 : Fin 6) ≠ 3 by decide,
              ↓reduceIte, map_sub, mul_zero, zero_add, add_zero, sub_zero, mul_one,
              hpd2_zero C' (hC_ma 3), hpd2_zero D (hD_ma 3)] at hpd_rel
            have hpdC_mul : (MvPolynomial.C (2 * c₁) * (X 4 - X 1)) * pderiv 3 C' = 0 := by
              simp only [map_mul, map_ofNat]; linear_combination hpd_rel
            have hfac_ne : (MvPolynomial.C (2 * c₁) * (X 4 - X 1) : MvPolynomial (Fin 6) K) ≠ 0 := fun h0 ↦ by
              have := congrArg (eval ![0, 0, 0, 0, 1, 0]) h0
              simp at this; exact hc1 this
            have hpdC0 : pderiv 3 C' = 0 := (mul_eq_zero.mp hpdC_mul).resolve_left hfac_ne
            -- Rewrite `hLC` as `C c₁ * ((X 3 - X 5) * B + (X 3 - X 0) * C') = 0`!
            have hLC' : (X 3 - X 5) * B + (X 3 - X 0) * C' = 0 := by
              have hL0 : starLPolyC 2 c₁ c₂ 0 = MvPolynomial.C c₁ * (X 3 - X 5) := by
                unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2_eq, add_neg_cancel, map_zero, map_neg]; ring
              have hL3 : starLPolyC 2 c₁ c₂ 3 = MvPolynomial.C c₁ * (X 3 - X 0) := by
                unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, hc2_eq, add_neg_cancel, map_zero, map_neg]; ring
              rw [hL0, hL3] at hLC
              exact (mul_eq_zero.mp (by linear_combination hLC : MvPolynomial.C c₁ * ((X 3 - X 5) * B + (X 3 - X 0) * C') = 0)).resolve_left (by simp [hc1])
            -- `pderiv 3 (pderiv 3 hLC')` kills `pderiv 3 B = 0`!
            have hpd_LC2 := congrArg (fun P ↦ pderiv 3 (pderiv 3 P)) hLC'
            simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
              show (0 : Fin 6) ≠ 3 by decide, show (5 : Fin 6) ≠ 3 by decide, ↓reduceIte, map_sub,
              mul_zero, zero_add, add_zero, sub_zero, mul_one,
              hpdC0, hpd2_zero B (hB_ma 3)] at hpd_LC2
            have hpdB0 : pderiv 3 B = 0 := by
              have h2 : MvPolynomial.C (2 : K) * pderiv 3 B = 0 := by simp only [map_ofNat]; linear_combination hpd_LC2
              exact (mul_eq_zero.mp h2).resolve_left (by simp)
            -- `pderiv 3 hLC'` gives `B + C' = 0`!
            have hpd_LC1 := congrArg (pderiv 3) hLC'
            simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply,
              show (0 : Fin 6) ≠ 3 by decide, show (5 : Fin 6) ≠ 3 by decide, ↓reduceIte, map_sub,
              mul_zero, zero_add, sub_zero, mul_one, hpdB0, hpdC0] at hpd_LC1
            have hB_eq : B = -C' := by linear_combination hpd_LC1
            rw [hB_eq] at hLC'
            have hC_mul : (X 5 - X 0) * C' = 0 := by linear_combination hLC'
            have h50_ne : (X 5 - X 0 : MvPolynomial (Fin 6) K) ≠ 0 := fun h0 ↦ by
              have := congrArg (eval ![0, 0, 0, 0, 0, 1]) h0; simp at this
            have hC0 : C' = 0 := (mul_eq_zero.mp hC_mul).resolve_left h50_ne
            have hB0 : B = 0 := by rw [hB_eq, hC0, neg_zero]
            have hD0 : D = 0 := by
              rw [hB0, hC0, mul_zero, mul_zero, add_zero, zero_add] at hCC
              exact (mul_eq_zero.mp hCC).resolve_left (by simp [hs])
            exact ⟨hB0, hC0, hD0⟩
          rcases h12 with hH1_1 | hH1_2
          · exact hdone_of_all_pderiv0 (pure_e_domino_all_y hc hs hWB_e hWB_ne hWR_ma hcross
              (hkill_pderiv_ic2_two_eq 1 0 3 2 (by decide) (fun t ht ↦ by simp [nullPlane, hc2_eq, ht]) hH1_1 hkill_03))
          · exact hdone_of_all_pderiv0 (pure_e_domino_all_y hc hs hWB_e hWB_ne hWR_ma hcross
              (hkill_pderiv_ic2_two_eq 2 0 3 1 (by decide) (fun t ht ↦ by simp [nullPlane, hc2_eq, ht]) hH1_2 hkill_03))
      · -- Case 4: Nondegenerate (`c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ + c₂ ≠ 0`): ONE of `ic ∈ {0, 4}` satisfies (H1) for all 4 `q`!
        by_cases h0 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
            eval (vec23 (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q))
              (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 0 e t
                (miss2Vert (((0 : Fin 5).succAbove q).succAbove r) ((((0 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B = 0)
        · exact hdone_of_good (Or.inl rfl) h0
        · refine hdone_of_good (Or.inr (Or.inr rfl)) fun q4 hfail4 ↦ ?_
          push Not at h0
          obtain ⟨q0, hfail0⟩ := h0
          have hv0 := hvan_ic0 q0 hfail0
          have hv4 := hvan_ic4 q4 hfail4
          -- Extract `α₀ * e' 3 + eval e' L₀ = 0` (`L₀` in `{4, 5}`, `α₀ ≠ 0`) and `α₄ * e' 3 + eval e' L₄ = 0` (`L₄` in `{0, 1}`, `α₄ ≠ 0`)!
          let α₀ : K := match q0 with | 0 => -(c₁ + c₂) | 1 => c₂ | 2 => c₁ | 3 => c₁
          let L₀ : MvPolynomial (Fin 6) K := match q0 with
            | 0 => MvPolynomial.C c₂ * X 4 + MvPolynomial.C c₁ * X 5
            | 1 => MvPolynomial.C (-(c₁ + c₂)) * X 4 + MvPolynomial.C c₁ * X 5
            | 2 => MvPolynomial.C (-(c₁ + c₂)) * X 4 + MvPolynomial.C c₂ * X 5
            | 3 => MvPolynomial.C c₂ * X 4 + MvPolynomial.C (-(c₁ + c₂)) * X 5
          let α₄ : K := match q4 with | 0 => c₁ | 1 => c₁ | 2 => c₂ | 3 => -(c₁ + c₂)
          let L₄ : MvPolynomial (Fin 6) K := match q4 with
            | 0 => MvPolynomial.C (-(c₁ + c₂)) * X 0 + MvPolynomial.C c₂ * X 1
            | 1 => MvPolynomial.C c₂ * X 0 + MvPolynomial.C (-(c₁ + c₂)) * X 1
            | 2 => MvPolynomial.C c₁ * X 0 + MvPolynomial.C (-(c₁ + c₂)) * X 1
            | 3 => MvPolynomial.C c₁ * X 0 + MvPolynomial.C c₂ * X 1
          have hα0_ne : α₀ ≠ 0 := by fin_cases q0 <;> (dsimp only [α₀]; first | exact hc1 | exact hc2 | exact neg_ne_zero.mpr hc12)
          have hα4_ne : α₄ ≠ 0 := by fin_cases q4 <;> (dsimp only [α₄]; first | exact hc1 | exact hc2 | exact neg_ne_zero.mpr hc12)
          have hL0_deg3 : L₀.degreeOf 3 = 0 := by
            apply Nat.eq_zero_of_le_zero
            fin_cases q0 <;> (dsimp only [L₀]; refine (degreeOf_add_le 3 _ _).trans (max_le ?_ ?_) <;>
              (refine (degreeOf_mul_le 3 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp))
          have hL4_deg3 : L₄.degreeOf 3 = 0 := by
            apply Nat.eq_zero_of_le_zero
            fin_cases q4 <;> (dsimp only [L₄]; refine (degreeOf_add_le 3 _ _).trans (max_le ?_ ?_) <;>
              (refine (degreeOf_mul_le 3 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp))
          have hnonprop : MvPolynomial.C α₄ * L₀ ≠ MvPolynomial.C α₀ * L₄ := by
            intro heq
            have hev := congrArg (eval ![0, 0, 0, 0, 1, 0]) heq
            have hcoeff4_ne : eval ![0, 0, 0, 0, 1, 0] L₀ ≠ 0 := by
              have h4 : (![0, 0, 0, 0, 1, 0] : Fin 6 → K) 4 = 1 := rfl
              have h5 : (![0, 0, 0, 0, 1, 0] : Fin 6 → K) 5 = 0 := rfl
              fin_cases q0
              · dsimp only [L₀]; simp only [map_add, map_mul, eval_C, eval_X, h4, h5, mul_one, mul_zero, add_zero]; exact hc2
              · dsimp only [L₀]; simp only [map_add, map_mul, eval_C, eval_X, h4, h5, mul_one, mul_zero, add_zero]; exact neg_ne_zero.mpr hc12
              · dsimp only [L₀]; simp only [map_add, map_mul, eval_C, eval_X, h4, h5, mul_one, mul_zero, add_zero]; exact neg_ne_zero.mpr hc12
              · dsimp only [L₀]; simp only [map_add, map_mul, eval_C, eval_X, h4, h5, mul_one, mul_zero, add_zero]; exact hc2
            have hL4_0 : eval ![0, 0, 0, 0, 1, 0] L₄ = 0 := by
              fin_cases q4 <;> (dsimp only [L₄]; simp)
            simp only [map_mul, eval_C, hL4_0, mul_zero] at hev
            exact mul_ne_zero hα4_ne hcoeff4_ne hev
          exact hQB_ne (eq_zero_of_vanish_two_hyperplanes (hQB_ma 3) hα0_ne hα4_ne hL0_deg3 hL4_deg3 hnonprop
            (fun e' he ↦ hv0 e' (by fin_cases q0 <;> (dsimp only [α₀, L₀, vanEq0] at he ⊢; simp at he; linear_combination he)))
            (fun e' he ↦ hv4 e' (by fin_cases q4 <;> (dsimp only [α₄, L₄, vanEq4] at he ⊢; simp at he; linear_combination he))))


end

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero.KleinNZ
