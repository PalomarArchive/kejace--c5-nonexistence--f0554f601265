module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.Branch3BTripleNV

/-!
# Regime `I₁` from one weight-2 slot on the triple locus (`RegimeI1TripleWeak`, lane L8s)

This module does **not** prove that Regime `I₁` is empty. It weakens the hypothesis under which
`Branch3BTripleNV.not_inRegimeI1_of_tripleNV` excludes Regime `I₁`.

The proof of `not_inRegimeI1_of_tripleNV` (collapse `diagCollapse5`, lower `0` on `D`, lowers `1, …, 4`
on `T₀ = {u₁ = u₂ = u₃}`) uses the triple locus only through two sweeps of lowers `2, 3, 4`: one with
variables hidden from upper `0`, one with variables hidden from upper `1`. The weight-2 vertices
`{3,4}, {2,4}, {2,3}` of `Q₅` are hidden from both uppers, each lies in exactly one of the lowers
`2, 3, 4`, and each is the local slot `w₂₃` of that lower. So one fact on `T₀` suffices:

* `not_inRegimeI1_of_w23`: `AllDegCandidate P` and `W_{w₂₃}(P) ≢ 0` on `T₀` give `¬ InRegimeI1 P`.
* `not_inRegimeI1_of_tripleNVWeak`: the same from `TripleNVWeak P`, which is `W_{w₂₃}(P) ≢ 0` on `T₀`
  **or** `TripleNV P`.
* `HypRegimeI1TripleWeak K` (**open**): every `AllDegCandidate` in Regime `I₁` satisfies `TripleNVWeak`.
  `gapRegimeI1_of_hypRegimeI1TripleWeak : HypRegimeI1TripleWeak K → GapRegimeI1 K`, and
  `hypRegimeI1TripleWeak_of_hypTripleNV : HypTripleNV K → HypRegimeI1TripleWeak K`.

The general statement is the private `not_inRegimeI1_of_sweeps` (any slot and sweep variables with the
four placement facts). Its proof is the proof of `not_inRegimeI1_of_tripleNV` with the sweep data as
parameters.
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

section RegimeI1TripleWeak

variable {K : Type*} [Field K]

/-- The local weight-2 slot `w₂₃ = {2,3}`. -/
def w23Sub : NonTop4 := w2Sub 2 3 (by decide)

/-- Sweep variables `{3,4}, {2,4}, {2,3}` of `Q₅`: hidden from uppers `0` and `1`, one in each of the
lowers `2, 3, 4`. -/
def vW23 (i : Fin 3) : InitialVertex 4 :=
  ![w2Init 3 4 (by decide), w2Init 2 4 (by decide), w2Init 2 3 (by decide)] i

theorem vW23_injective : Injective vW23 := by decide

theorem diagCollapse5_upper0_ne_vW23 (i : Fin 3) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) :
    diagCollapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ vW23 i := by
  revert i u hw; decide

theorem diagCollapse5_upper1_ne_vW23 (i : Fin 3) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) :
    diagCollapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ ≠ vW23 i := by
  revert i u hw; decide

theorem diagCollapse5_lower_ne_vW23 (i j : Fin 3) (hij : i < j) (u : NonTop4) :
    diagCollapse5 (lowerInitSub (k3T i) u) ≠ vW23 j := by
  revert i j hij u; decide

theorem diagCollapse5_lower_eq_vW23_iff (i : Fin 3) (u : NonTop4) :
    diagCollapse5 (lowerInitSub (k3T i) u) = vW23 i ↔ u = w23Sub := by
  revert i u; decide

theorem tripleCollapse_eq_w23Sub_iff (w : NonTop4) : tripleCollapse w = w23Sub ↔ w = w23Sub := by
  revert w; decide

/-- Regime `I₁` is excluded by any two sweeps of lowers `2, 3, 4` (hidden from upper `0`, resp. upper `1`)
whose slots are alive on `T₀`. Proof: that of `not_inRegimeI1_of_tripleNV`, with the sweep data as parameters. -/
private theorem not_inRegimeI1_of_sweeps [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAT : rename tripleCollapse (topASub P) ≠ 0)
    (s0 s1 : NonTop4) (v0 v1 : Fin 3 → InitialVertex 4)
    (hv0_inj : Injective v0)
    (hv0_up : ∀ (i : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
      diagCollapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ v0 i)
    (hv0_tri : ∀ (i j : Fin 3), i < j → ∀ u : NonTop4, diagCollapse5 (lowerInitSub (k3T i) u) ≠ v0 j)
    (hv0_slot : ∀ (i : Fin 3) (u : NonTop4), diagCollapse5 (lowerInitSub (k3T i) u) = v0 i ↔ u = s0)
    (hv1_inj : Injective v1)
    (hv1_up : ∀ (i : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
      diagCollapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ ≠ v1 i)
    (hv1_tri : ∀ (i j : Fin 3), i < j → ∀ u : NonTop4, diagCollapse5 (lowerInitSub (k3T i) u) ≠ v1 j)
    (hv1_slot : ∀ (i : Fin 3) (u : NonTop4), diagCollapse5 (lowerInitSub (k3T i) u) = v1 i ↔ u = s1)
    (hW0 : rename tripleCollapse (wronskianSub P s0) ≠ 0)
    (hW1 : rename tripleCollapse (wronskianSub P s1) ≠ 0) : ¬ InRegimeI1 P := by
  intro hI1
  classical
  have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) u
  have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le h.multiAffine u
  have hlowA (j : Fin 4) : rename diagCollapse5 (lowerA4 (polyFn P) (Fin.succ j)) ≠ 0 := by
    rw [lowerA4_eq_rename_topASub h.multiAffine, rename_rename]
    exact rename_ne_zero_of_factor (diagCollapse5_lower_succ j) (tripleEmb_injective j) hAT
  have hlowA' (m : Fin 5) (hm : m ≠ 0) : rename diagCollapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
    exact hlowA j
  have hWlow (i : Fin 3) (s : NonTop4) (hs : rename tripleCollapse (wronskianSub P s) ≠ 0) :
      rename (diagCollapse5 ∘ lowerInitSub (k3T i)) (wronskianSub P s) ≠ 0 :=
    rename_ne_zero_of_factor (diagCollapse5_lower_succ _) (tripleEmb_injective _) hs
  -- Upper `0` is nondegenerate (sweep of lowers `2, 3, 4` through `edgeY5 0 k`, skipping lower `1`).
  have hup0 : clearedCollapseUpper P diagCollapse5 0 (topASub P) ≠ 0 ∨
      clearedCollapseUpper P diagCollapse5 0 (topBSub P) ≠ 0 := by
    let P3 : MvPolynomial (InitialVertex 4) K :=
      (∏ j : Fin 4, rename diagCollapse5 (lowerA4 (polyFn P) (Fin.succ j))) *
      ∏ i : Fin 3, rename (diagCollapse5 ∘ lowerInitSub (k3T i)) (wronskianSub P s0)
    have hP3 : P3 ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlowA j)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hWlow i _ hW0)
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP3
    dsimp only [P3] at ha₀; rw [map_mul, map_prod, map_prod] at ha₀
    have ha₀_low (m : Fin 5) (hm : m ≠ 0) : eval (a₀ ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1) j (Finset.mem_univ j)
      rwa [eval_rename] at h1
    have ha₀_W (i : Fin 3) : eval (a₀ ∘ diagCollapse5 ∘ lowerInitSub (k3T i))
        (wronskianSub P s0) ≠ 0 := by
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) i (Finset.mem_univ i)
      rwa [eval_rename] at h1
    exact exists_upper_AB_ne_zero_of_sweep3_erase h diagCollapse5 0 1 (by decide) k3T
      k3T_injective k3T_ne_zero k3T_ne_one v0 hv0_inj diagCollapse5_upper0_inj
      hv0_up hv0_tri a₀ ha₀_low
      (fun i ↦ exists_nc_of_wronskian_at_slot h.multiAffine diagCollapse5 (k3T i) (v0 i) s0
        (hv0_slot i) a₀ (ha₀_W i))
  let G0 : MvPolynomial (InitialVertex 4) K :=
    if clearedCollapseUpper P diagCollapse5 0 (topASub P) ≠ 0 then
      clearedCollapseUpper P diagCollapse5 0 (topASub P)
    else clearedCollapseUpper P diagCollapse5 0 (topBSub P)
  have hG0_ne : G0 ≠ 0 := by
    dsimp only [G0]; split_ifs with h1
    · exact h1
    · exact hup0.resolve_left h1
  let Gopen : MvPolynomial (InitialVertex 4) K := G0 * rename diagCollapse5 (lowerA4 (polyFn P) 1)
  have hGopen_ne : Gopen ≠ 0 := mul_ne_zero hG0_ne (hlowA 0)
  let PT : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ j : Fin 4, rename diagCollapse5 (lowerA4 (polyFn P) (Fin.succ j))) *
    ∏ i : Fin 3, rename (diagCollapse5 ∘ lowerInitSub (k3T i)) (wronskianSub P s1)
  have hPT_ne : PT ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlowA j))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hWlow i _ hW1)
  obtain ⟨a₁, ha₁⟩ := CubeType.exists_eval_ne_zero_iff.mpr hPT_ne
  dsimp only [PT] at ha₁; rw [map_mul, map_mul, map_prod, map_prod] at ha₁
  have ha₁_G : eval a₁ Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).1).1
  have ha₁_low (m : Fin 5) (_hm1 : m ≠ 1) (hm0 : m ≠ 0) :
      eval (a₁ ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm0
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).1).2) j
      (Finset.mem_univ j)
    rwa [eval_rename] at h1
  have ha₁_W (i : Fin 3) : eval (a₁ ∘ diagCollapse5 ∘ lowerInitSub (k3T i))
      (wronskianSub P s1) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).2) i (Finset.mem_univ i)
    rwa [eval_rename] at h1
  have hA0' (y : NonTop4 → K) : eval (fun v : NonTop4 ↦ y (diagCollapse v)) (topASub P) = 0 :=
    (eval_topAB_diagCollapse_eq_zero_of_inRegimeI1 h.multiAffine hI1 y).1
  have hB0' (y : NonTop4 → K) : eval (fun v : NonTop4 ↦ y (diagCollapse v)) (topBSub P) = 0 :=
    (eval_topAB_diagCollapse_eq_zero_of_inRegimeI1 h.multiAffine hI1 y).2
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have hW_all : wronskianSub P ⟨lagW3 (dIdx 1 0), lagW3_ne_top4V _⟩ = 0 := by
    refine eval_zero_of_triangular_sweep_skip1 h.multiAffine diagCollapse5 1 0 h01 k3T k3T_injective
      k3T_ne_one k3T_ne_zero v1 hv1_inj diagCollapse5_upper1_inj hv1_up
      hv1_tri Gopen a₁ ha₁_G ha₁_low
      (fun i ↦ exists_nc_of_wronskian_at_slot h.multiAffine diagCollapse5 (k3T i) (v1 i) s1
        (hv1_slot i) a₁ (ha₁_W i))
      (wronskianSub P ⟨lagW3 (dIdx 1 0), lagW3_ne_top4V _⟩)
      (eval_update_wronskianSub_self h.multiAffine _) fun a haG hlow_a ↦ ?_
    dsimp only [Gopen] at haG; rw [map_mul, eval_rename] at haG
    have hG0_a : eval a G0 ≠ 0 := (mul_ne_zero_iff.mp haG).1
    have hlow_1 : eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) 1) ≠ 0 := (mul_ne_zero_iff.mp haG).2
    have hlow_ne0 (m : Fin 5) (hm0 : m ≠ 0) : eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      by_cases hm1 : m = 1
      · subst hm1; exact hlow_1
      · exact hlow_a m hm1 hm0
    have hup0_a : eval (a ∘ diagCollapse5) (upperA4 (polyFn P) 0) ≠ 0 ∨
        eval (a ∘ diagCollapse5) (upperB4 (polyFn P) 0) ≠ 0 := by
      have hprod_ne : (∏ m ∈ Finset.univ.erase (0 : Fin 5),
          eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlow_ne0 m (Finset.mem_erase.mp hm).1
      dsimp only [G0] at hG0_a; split_ifs at hG0_a with h1
      · rw [eval_clearedCollapseUpper_erase diagCollapse5 0 _ hAdeg a hlow_ne0] at hG0_a
        left
        rw [eval_upperA4_of_lowerA4_ne_zero h.multiAffine (a ∘ diagCollapse5) 0
          (fun m hm ↦ hlow_ne0 m hm)]
        exact mul_ne_zero hprod_ne (right_ne_zero_of_mul hG0_a)
      · rw [eval_clearedCollapseUpper_erase diagCollapse5 0 _ hBdeg a hlow_ne0] at hG0_a
        right
        rw [eval_upperB4_of_lowerA4_ne_zero h.multiAffine (a ∘ diagCollapse5) 0
          (fun m hm ↦ hlow_ne0 m hm)]
        exact mul_ne_zero hprod_ne (right_ne_zero_of_mul hG0_a)
    have hW_ind := wronskian_upperSubst_eq_zero_of_collapse h diagCollapse hA0' hB0' h01
      (a ∘ diagCollapse5)
      ⟨a ∘ diagEmb, fun u ↦ by
        have hlt := lower4_of_ne_top (0 : Fin 5) u.2
        simp only [lower4, ext0, hlt, ↓reduceDIte, Function.comp_apply]
        exact congrArg a (congrFun diagCollapse5_lower0 u)⟩
      (fun j hj0 hj1 ↦ hlow_a j hj1 hj0) hup0_a
    rw [← eval_update_wronskianSub_self h.multiAffine ⟨lagW3 (dIdx 1 0), lagW3_ne_top4V _⟩
      (collapseUpperProf P diagCollapse5 a 1) 0]
    refine (congrArg (fun g ↦ MvPolynomial.eval g _) ?_).trans hW_ind
    funext u
    by_cases hu : u = ⟨lagW3 (dIdx 1 0), lagW3_ne_top4V _⟩
    · subst hu; rw [update_self]
      have hnotlt : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (lagW3 (dIdx 1 0))) < 4 := by
        have := weight_insertNth_true' 1 (lagW3 (dIdx 1 0))
        have := weight_lagW3 (dIdx 1 0); omega
      have hmiss : missCoord (Fin.insertNth (1 : Fin 5) true (lagW3 (dIdx 1 0))) = 0 := by
        rw [missCoord_insertNth_true_wt3' 1 _ (weight_lagW3 _), lagW3Idx_lagW3]
        exact succAbove_dIdx_b3 1 0 h01
      rw [dite_eq_right hnotlt, ite_eq_left hmiss]
    · rw [update_of_ne hu]; dsimp only [collapseUpperProf]
      split_ifs with hw hmiss
      · rfl
      · exfalso
        have hw3 : Cube.weight u.1 = 3 := by
          have := weight_insertNth_true' 1 u.1; have := Cube.CountingCompletion.weight_le u.1
          have h4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
          omega
        have hm := missCoord_insertNth_true_wt3' 1 u.1 hw3
        have hsr : (1 : Fin 5).succAbove (dIdx 1 0) = 0 := succAbove_dIdx_b3 1 0 h01
        have hidx := Fin.succAbove_right_injective ((hm.symm.trans hmiss).trans hsr.symm)
        exact hu (Subtype.ext (by rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
      · rfl
  exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _ hW_all

/-- **Regime `I₁` from one weight-2 slot.** An `AllDegCandidate P` with `W_{w₂₃}(P) ≢ 0` on `T₀` is not
in Regime `I₁`. -/
theorem not_inRegimeI1_of_w23 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hW : rename tripleCollapse (wronskianSub P w23Sub) ≠ 0) :
    ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweeps h
    (fun h0 ↦ hW (rename_wronskianSub_eq_zero_of_topA h.multiAffine tripleCollapse_eq_w23Sub_iff h0))
    w23Sub w23Sub vW23 vW23 vW23_injective diagCollapse5_upper0_ne_vW23 diagCollapse5_lower_ne_vW23
    diagCollapse5_lower_eq_vW23_iff vW23_injective diagCollapse5_upper1_ne_vW23
    diagCollapse5_lower_ne_vW23 diagCollapse5_lower_eq_vW23_iff hW hW

/-- Weak triple-locus condition: `W_{w₂₃}(P) ≢ 0` on `T₀`, or `TripleNV P`. -/
def TripleNVWeak (P : MvPolynomial (Vertex 4) K) : Prop :=
  rename tripleCollapse (wronskianSub P w23Sub) ≠ 0 ∨ TripleNV P

theorem tripleNVWeak_of_tripleNV {P : MvPolynomial (Vertex 4) K} (hT : TripleNV P) :
    TripleNVWeak P := Or.inr hT

/-- An `AllDegCandidate P` with `TripleNVWeak P` is not in Regime `I₁`. -/
theorem not_inRegimeI1_of_tripleNVWeak [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hT : TripleNVWeak P) : ¬ InRegimeI1 P :=
  hT.elim (not_inRegimeI1_of_w23 h) (not_inRegimeI1_of_tripleNV h)

/-- **Open statement.** Every `AllDegCandidate` in Regime `I₁` satisfies `TripleNVWeak`. -/
def HypRegimeI1TripleWeak (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → InRegimeI1 P → TripleNVWeak P

/-- `HypRegimeI1TripleWeak K` excludes Regime `I₁`. -/
theorem gapRegimeI1_of_hypRegimeI1TripleWeak [Infinite K] (H : HypRegimeI1TripleWeak K) :
    GapRegimeI1 K :=
  fun P h hI1 ↦ not_inRegimeI1_of_tripleNVWeak h (H P h hI1) hI1

/-- `HypTripleNV K` implies `HypRegimeI1TripleWeak K`. -/
theorem hypRegimeI1TripleWeak_of_hypTripleNV (H : HypTripleNV K) : HypRegimeI1TripleWeak K :=
  fun P h _ ↦ Or.inr (H P h)

end RegimeI1TripleWeak

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
