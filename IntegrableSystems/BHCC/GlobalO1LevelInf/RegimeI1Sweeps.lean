module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1TripleWeak
public import IntegrableSystems.BHCC.GlobalO1LevelInf.TripleNVCrux

/-!
# Regime `I₁`: every sweep of the `c₀` template, and the exact residual (`RegimeI1Sweeps`, lane L8t)

This module does **not** prove that Regime `I₁` is empty. It runs the `c₀` template of
`Branch3BTripleNV.not_inRegimeI1_of_tripleNV` through every upper face `i = 1, …, 4` and every
triangular sweep, and states what is left.

Placement: `diagCollapse5` (`e₂, e₃, e₄ ↦ e₁`), lower `0` on `D`, lowers `1, …, 4` on
`T₀ = {u₁ = u₂ = u₃}`. A slot `s` is *alive* on `T₀` if `W_s(P)` does not vanish on `T₀`
(`TripleAlive P s`), and *dead* otherwise (`TripleDead P s`).

* `not_inRegimeI1_of_sweepData`: Regime `I₁` is excluded by a sweep of three lowers hidden from
  upper `0` (upper `0` is then nondegenerate) and a sweep of the three lowers `≠ 0, i` hidden from
  upper `i`, for any `i ≠ 0`. The sweep variables need not be private: only triangularity is used.
* Fourteen instances `not_inRegimeI1_of_…`, one for each minimal set of alive slots for which such
  sweeps exist (enumerated by `scripts/research/o1-regime-i1-sweeps/enum.py`). Among them
  `not_inRegimeI1_of_w12` (through upper `4`) and `not_inRegimeI1_of_w23` (through upper `1`).
* `regimeI1ResidualDead_of_inRegimeI1`: an `AllDegCandidate` in Regime `I₁` has one of three dead
  patterns on `T₀` (`RegimeI1ResidualDead`): the alive slots among the eleven free slots other
  than `u₀` lie in `{w₁₃, y₀, y₂}`, or in `{b, w₀₁, w₀₂, w₀₃, y₀}`, or in
  `{b, w₀₁, w₀₂, w₀₃, y₁, y₂, y₃}`.
* `HypRegimeI1Residual K` (**open**): no `AllDegCandidate` in Regime `I₁` has such a dead pattern.
  `gapRegimeI1_iff_hypRegimeI1Residual : GapRegimeI1 K ↔ HypRegimeI1Residual K`.
* `tripleDead_u0_of_inRegimeI1`: in Regime `I₁` the slot `u₀` is dead on `T₀`.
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

section RegimeI1Sweeps

variable {K : Type*} [Field K]

/-- The slot `s` is alive on `T₀`: `W_s(P)` does not vanish on `T₀`. -/
def TripleAlive (P : MvPolynomial (Vertex 4) K) (s : NonTop4) : Prop :=
  rename tripleCollapse (wronskianSub P s) ≠ 0

/-- The slot `s` is dead on `T₀`: `W_s(P)` vanishes on `T₀`. -/
def TripleDead (P : MvPolynomial (Vertex 4) K) (s : NonTop4) : Prop :=
  rename tripleCollapse (wronskianSub P s) = 0

theorem tripleDead_iff_not_tripleAlive {P : MvPolynomial (Vertex 4) K} {s : NonTop4} :
    TripleDead P s ↔ ¬ TripleAlive P s := not_not.symm

/-- The local slot `b = ∅`. -/
def bSub : NonTop4 := ⟨fun _ ↦ false, by decide⟩

/-- The `Q₅` vertex `∅`. -/
def emptyInit : InitialVertex 4 := ⟨fun _ ↦ false, by decide⟩

/-- An alive free slot on `T₀` shows that `topASub P` does not vanish on `T₀`. -/
theorem topASub_ne_zero_of_tripleAlive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {s : NonTop4} (hs : ∀ w, tripleCollapse w = s ↔ w = s)
    (hW : TripleAlive P s) : rename tripleCollapse (topASub P) ≠ 0 :=
  fun h0 ↦ hW (rename_wronskianSub_eq_zero_of_topA hMA hs h0)

/-- `diagCollapse5` is injective on the initial part of every upper face. -/
theorem diagCollapse5_upper_inj (i : Fin 5) :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth i true u.1) < 4} ↦
      diagCollapse5 ⟨Fin.insertNth i true u.1.1, u.2⟩) := by
  revert i; decide

/-- **Regime `I₁` from sweep data.** Lower `0` lies on `D`, lowers `1, …, 4` on `T₀`.
Upper `0` is nondegenerate by the sweep `(k0, v0, s0)` of three lowers (hidden from upper `0`,
skipping lower `kskip`). The `c₀` lemma gives `W = 0` at the profile of upper `i`, and the sweep
`(k1, v1, s1)` of the three lowers `≠ 0, i` (hidden from upper `i`) makes that profile dense. -/
theorem not_inRegimeI1_of_sweepData [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAT : rename tripleCollapse (topASub P) ≠ 0)
    (kskip : Fin 5) (hskip : kskip ≠ 0)
    (k0 : Fin 3 → Fin 5) (hk0_inj : Injective k0) (hk0_ne : ∀ j, k0 j ≠ 0)
    (hk0_skip : ∀ j, k0 j ≠ kskip)
    (s0 : Fin 3 → NonTop4) (v0 : Fin 3 → InitialVertex 4) (hv0_inj : Injective v0)
    (hv0_up : ∀ (j : Fin 3) (u : NonTop4)
      (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
      diagCollapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ v0 j)
    (hv0_tri : ∀ (a b : Fin 3), a < b → ∀ u : NonTop4,
      diagCollapse5 (lowerInitSub (k0 a) u) ≠ v0 b)
    (hv0_slot : ∀ (j : Fin 3) (u : NonTop4),
      diagCollapse5 (lowerInitSub (k0 j) u) = v0 j ↔ u = s0 j)
    (hW0 : ∀ j, TripleAlive P (s0 j))
    (i : Fin 5) (hi : (0 : Fin 5) ≠ i)
    (hφi : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth i true u.1) < 4} ↦
      diagCollapse5 ⟨Fin.insertNth i true u.1.1, u.2⟩))
    (k1 : Fin 3 → Fin 5) (hk1_inj : Injective k1) (hk1_ne_i : ∀ j, k1 j ≠ i)
    (hk1_ne : ∀ j, k1 j ≠ 0)
    (s1 : Fin 3 → NonTop4) (v1 : Fin 3 → InitialVertex 4) (hv1_inj : Injective v1)
    (hv1_up : ∀ (j : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth i true u.1) < 4),
      diagCollapse5 ⟨Fin.insertNth i true u.1, hw⟩ ≠ v1 j)
    (hv1_tri : ∀ (a b : Fin 3), a < b → ∀ u : NonTop4,
      diagCollapse5 (lowerInitSub (k1 a) u) ≠ v1 b)
    (hv1_slot : ∀ (j : Fin 3) (u : NonTop4),
      diagCollapse5 (lowerInitSub (k1 j) u) = v1 j ↔ u = s1 j)
    (hW1 : ∀ j, TripleAlive P (s1 j)) : ¬ InRegimeI1 P := by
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
  have hWlow (m : Fin 5) (hm : m ≠ 0) (s : NonTop4) (hs : TripleAlive P s) :
      rename (diagCollapse5 ∘ lowerInitSub m) (wronskianSub P s) ≠ 0 := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
    exact rename_ne_zero_of_factor (diagCollapse5_lower_succ j) (tripleEmb_injective j) hs
  -- Upper `0` is nondegenerate.
  have hup0 : clearedCollapseUpper P diagCollapse5 0 (topASub P) ≠ 0 ∨
      clearedCollapseUpper P diagCollapse5 0 (topBSub P) ≠ 0 := by
    let P3 : MvPolynomial (InitialVertex 4) K :=
      (∏ j : Fin 4, rename diagCollapse5 (lowerA4 (polyFn P) (Fin.succ j))) *
      ∏ j : Fin 3, rename (diagCollapse5 ∘ lowerInitSub (k0 j)) (wronskianSub P (s0 j))
    have hP3 : P3 ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlowA j)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hWlow _ (hk0_ne j) _ (hW0 j))
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP3
    dsimp only [P3] at ha₀; rw [map_mul, map_prod, map_prod] at ha₀
    have ha₀_low (m : Fin 5) (hm : m ≠ 0) : eval (a₀ ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1) j (Finset.mem_univ j)
      rwa [eval_rename] at h1
    have ha₀_W (j : Fin 3) : eval (a₀ ∘ diagCollapse5 ∘ lowerInitSub (k0 j))
        (wronskianSub P (s0 j)) ≠ 0 := by
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) j (Finset.mem_univ j)
      rwa [eval_rename] at h1
    exact exists_upper_AB_ne_zero_of_sweep3_erase h diagCollapse5 0 kskip hskip k0
      hk0_inj hk0_ne hk0_skip v0 hv0_inj diagCollapse5_upper0_inj
      hv0_up hv0_tri a₀ ha₀_low
      (fun j ↦ exists_nc_of_wronskian_at_slot h.multiAffine diagCollapse5 (k0 j) (v0 j) (s0 j)
        (hv0_slot j) a₀ (ha₀_W j))
  let G0 : MvPolynomial (InitialVertex 4) K :=
    if clearedCollapseUpper P diagCollapse5 0 (topASub P) ≠ 0 then
      clearedCollapseUpper P diagCollapse5 0 (topASub P)
    else clearedCollapseUpper P diagCollapse5 0 (topBSub P)
  have hG0_ne : G0 ≠ 0 := by
    dsimp only [G0]; split_ifs with h1
    · exact h1
    · exact hup0.resolve_left h1
  let Gopen : MvPolynomial (InitialVertex 4) K := G0 * rename diagCollapse5 (lowerA4 (polyFn P) i)
  have hGopen_ne : Gopen ≠ 0 := mul_ne_zero hG0_ne (hlowA' i hi.symm)
  let PT : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ j : Fin 4, rename diagCollapse5 (lowerA4 (polyFn P) (Fin.succ j))) *
    ∏ j : Fin 3, rename (diagCollapse5 ∘ lowerInitSub (k1 j)) (wronskianSub P (s1 j))
  have hPT_ne : PT ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlowA j))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hWlow _ (hk1_ne j) _ (hW1 j))
  obtain ⟨a₁, ha₁⟩ := CubeType.exists_eval_ne_zero_iff.mpr hPT_ne
  dsimp only [PT] at ha₁; rw [map_mul, map_mul, map_prod, map_prod] at ha₁
  have ha₁_G : eval a₁ Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).1).1
  have ha₁_low (m : Fin 5) (_hmi : m ≠ i) (hm0 : m ≠ 0) :
      eval (a₁ ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm0
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).1).2) j
      (Finset.mem_univ j)
    rwa [eval_rename] at h1
  have ha₁_W (j : Fin 3) : eval (a₁ ∘ diagCollapse5 ∘ lowerInitSub (k1 j))
      (wronskianSub P (s1 j)) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).2) j (Finset.mem_univ j)
    rwa [eval_rename] at h1
  have hA0' (y : NonTop4 → K) : eval (fun v : NonTop4 ↦ y (diagCollapse v)) (topASub P) = 0 :=
    (eval_topAB_diagCollapse_eq_zero_of_inRegimeI1 h.multiAffine hI1 y).1
  have hB0' (y : NonTop4 → K) : eval (fun v : NonTop4 ↦ y (diagCollapse v)) (topBSub P) = 0 :=
    (eval_topAB_diagCollapse_eq_zero_of_inRegimeI1 h.multiAffine hI1 y).2
  have hW_all : wronskianSub P ⟨lagW3 (dIdx i 0), lagW3_ne_top4V _⟩ = 0 := by
    refine eval_zero_of_triangular_sweep_skip1 h.multiAffine diagCollapse5 i 0 hi k1 hk1_inj
      hk1_ne_i hk1_ne v1 hv1_inj hφi hv1_up
      hv1_tri Gopen a₁ ha₁_G ha₁_low
      (fun j ↦ exists_nc_of_wronskian_at_slot h.multiAffine diagCollapse5 (k1 j) (v1 j) (s1 j)
        (hv1_slot j) a₁ (ha₁_W j))
      (wronskianSub P ⟨lagW3 (dIdx i 0), lagW3_ne_top4V _⟩)
      (eval_update_wronskianSub_self h.multiAffine _) fun a haG hlow_a ↦ ?_
    dsimp only [Gopen] at haG; rw [map_mul, eval_rename] at haG
    have hG0_a : eval a G0 ≠ 0 := (mul_ne_zero_iff.mp haG).1
    have hlow_i : eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) i) ≠ 0 := (mul_ne_zero_iff.mp haG).2
    have hlow_ne0 (m : Fin 5) (hm0 : m ≠ 0) : eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      by_cases hmi : m = i
      · subst hmi; exact hlow_i
      · exact hlow_a m hmi hm0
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
    have hW_ind := wronskian_upperSubst_eq_zero_of_collapse h diagCollapse hA0' hB0' hi
      (a ∘ diagCollapse5)
      ⟨a ∘ diagEmb, fun u ↦ by
        have hlt := lower4_of_ne_top (0 : Fin 5) u.2
        simp only [lower4, ext0, hlt, ↓reduceDIte, Function.comp_apply]
        exact congrArg a (congrFun diagCollapse5_lower0 u)⟩
      (fun j hj0 hji ↦ hlow_a j hji hj0) hup0_a
    rw [← eval_update_wronskianSub_self h.multiAffine ⟨lagW3 (dIdx i 0), lagW3_ne_top4V _⟩
      (collapseUpperProf P diagCollapse5 a i) 0]
    refine (congrArg (fun g ↦ MvPolynomial.eval g _) ?_).trans hW_ind
    funext u
    by_cases hu : u = ⟨lagW3 (dIdx i 0), lagW3_ne_top4V _⟩
    · subst hu; rw [update_self]
      have hnotlt : ¬ Cube.weight (Fin.insertNth i true (lagW3 (dIdx i 0))) < 4 := by
        have := weight_insertNth_true' i (lagW3 (dIdx i 0))
        have := weight_lagW3 (dIdx i 0); omega
      have hmiss : missCoord (Fin.insertNth i true (lagW3 (dIdx i 0))) = 0 := by
        rw [missCoord_insertNth_true_wt3' i _ (weight_lagW3 _), lagW3Idx_lagW3]
        exact succAbove_dIdx_b3 i 0 hi
      rw [dite_eq_right hnotlt, ite_eq_left hmiss]
    · rw [update_of_ne hu]; dsimp only [collapseUpperProf]
      split_ifs with hw hmiss
      · rfl
      · exfalso
        have hw3 : Cube.weight u.1 = 3 := by
          have := weight_insertNth_true' i u.1; have := Cube.CountingCompletion.weight_le u.1
          have h4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
          omega
        have hm := missCoord_insertNth_true_wt3' i u.1 hw3
        have hsr : i.succAbove (dIdx i 0) = 0 := succAbove_dIdx_b3 i 0 hi
        have hidx := Fin.succAbove_right_injective ((hm.symm.trans hmiss).trans hsr.symm)
        exact hu (Subtype.ext (by rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
      · rfl
  exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _ hW_all

/-! ## Instances: the minimal sets of alive slots -/

/-- Regime `I₁` is excluded if `w12` is alive on `T₀` (upper `0` skips lower `4`; `c₀` step through upper `4`). -/
theorem not_inRegimeI1_of_alive_w12 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hw12 : TripleAlive P (w2Sub 1 2 (by decide))) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hw12)
    4 (by decide) ![1, 2, 3] (by decide) (by decide) (by decide)
    ![w2Sub 1 2 (by decide), w2Sub 1 2 (by decide), w2Sub 1 2 (by decide)]
    ![w2Init 2 3 (by decide), w2Init 1 3 (by decide), w2Init 1 2 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw12, hw12, hw12])
    4 (by decide) (by decide) ![1, 2, 3] (by decide) (by decide) (by decide)
    ![w2Sub 1 2 (by decide), w2Sub 1 2 (by decide), w2Sub 1 2 (by decide)]
    ![w2Init 2 3 (by decide), w2Init 1 3 (by decide), w2Init 1 2 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw12, hw12, hw12])

/-- Regime `I₁` is excluded if `w23` is alive on `T₀` (upper `0` skips lower `1`; `c₀` step through upper `1`). -/
theorem not_inRegimeI1_of_alive_w23 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hw23 : TripleAlive P (w2Sub 2 3 (by decide))) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hw23)
    1 (by decide) ![2, 3, 4] (by decide) (by decide) (by decide)
    ![w2Sub 2 3 (by decide), w2Sub 2 3 (by decide), w2Sub 2 3 (by decide)]
    ![w2Init 3 4 (by decide), w2Init 2 4 (by decide), w2Init 2 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw23, hw23, hw23])
    1 (by decide) (by decide) ![2, 3, 4] (by decide) (by decide) (by decide)
    ![w2Sub 2 3 (by decide), w2Sub 2 3 (by decide), w2Sub 2 3 (by decide)]
    ![w2Init 3 4 (by decide), w2Init 2 4 (by decide), w2Init 2 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw23, hw23, hw23])

/-- Regime `I₁` is excluded if `b`, `w13` are alive on `T₀` (upper `0` skips lower `2`; `c₀` step through upper `2`). -/
theorem not_inRegimeI1_of_alive_b_w13 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hb : TripleAlive P (bSub)) (hw13 : TripleAlive P (w2Sub 1 3 (by decide))) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hb)
    2 (by decide) ![1, 3, 4] (by decide) (by decide) (by decide)
    ![bSub, w2Sub 1 3 (by decide), w2Sub 1 3 (by decide)]
    ![emptyInit, w2Init 1 4 (by decide), w2Init 1 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hb, hw13, hw13])
    2 (by decide) (by decide) ![1, 3, 4] (by decide) (by decide) (by decide)
    ![bSub, w2Sub 1 3 (by decide), w2Sub 1 3 (by decide)]
    ![emptyInit, w2Init 1 4 (by decide), w2Init 1 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hb, hw13, hw13])

/-- Regime `I₁` is excluded if `w01`, `w13` are alive on `T₀` (upper `0` skips lower `2`; `c₀` step through upper `3`). -/
theorem not_inRegimeI1_of_alive_w01_w13 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hw01 : TripleAlive P (w2Sub 0 1 (by decide))) (hw13 : TripleAlive P (w2Sub 1 3 (by decide))) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hw01)
    2 (by decide) ![1, 3, 4] (by decide) (by decide) (by decide)
    ![w2Sub 1 3 (by decide), w2Sub 1 3 (by decide), w2Sub 1 3 (by decide)]
    ![w2Init 2 4 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw13, hw13, hw13])
    3 (by decide) (by decide) ![1, 4, 2] (by decide) (by decide) (by decide)
    ![w2Sub 0 1 (by decide), w2Sub 0 1 (by decide), w2Sub 1 3 (by decide)]
    ![w2Init 0 2 (by decide), w2Init 0 1 (by decide), w2Init 1 4 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw01, hw01, hw13])

/-- Regime `I₁` is excluded if `w02`, `w13` are alive on `T₀` (upper `0` skips lower `2`; `c₀` step through upper `2`). -/
theorem not_inRegimeI1_of_alive_w02_w13 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hw02 : TripleAlive P (w2Sub 0 2 (by decide))) (hw13 : TripleAlive P (w2Sub 1 3 (by decide))) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hw02)
    2 (by decide) ![1, 3, 4] (by decide) (by decide) (by decide)
    ![w2Sub 1 3 (by decide), w2Sub 1 3 (by decide), w2Sub 1 3 (by decide)]
    ![w2Init 2 4 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw13, hw13, hw13])
    2 (by decide) (by decide) ![1, 3, 4] (by decide) (by decide) (by decide)
    ![w2Sub 0 2 (by decide), w2Sub 1 3 (by decide), w2Sub 1 3 (by decide)]
    ![w2Init 0 3 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw02, hw13, hw13])

/-- Regime `I₁` is excluded if `w03`, `w13` are alive on `T₀` (upper `0` skips lower `2`; `c₀` step through upper `2`). -/
theorem not_inRegimeI1_of_alive_w03_w13 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hw03 : TripleAlive P (w2Sub 0 3 (by decide))) (hw13 : TripleAlive P (w2Sub 1 3 (by decide))) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hw03)
    2 (by decide) ![1, 3, 4] (by decide) (by decide) (by decide)
    ![w2Sub 1 3 (by decide), w2Sub 1 3 (by decide), w2Sub 1 3 (by decide)]
    ![w2Init 2 4 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw13, hw13, hw13])
    2 (by decide) (by decide) ![1, 3, 4] (by decide) (by decide) (by decide)
    ![w2Sub 0 3 (by decide), w2Sub 1 3 (by decide), w2Sub 1 3 (by decide)]
    ![w2Init 0 4 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw03, hw13, hw13])

/-- Regime `I₁` is excluded if `w13`, `y1` are alive on `T₀` (upper `0` skips lower `2`; `c₀` step through upper `1`). -/
theorem not_inRegimeI1_of_alive_w13_y1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hw13 : TripleAlive P (w2Sub 1 3 (by decide))) (hy1 : TripleAlive P (w3Sub 1)) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hw13)
    2 (by decide) ![1, 3, 4] (by decide) (by decide) (by decide)
    ![w2Sub 1 3 (by decide), w2Sub 1 3 (by decide), w2Sub 1 3 (by decide)]
    ![w2Init 2 4 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw13, hw13, hw13])
    1 (by decide) (by decide) ![2, 3, 4] (by decide) (by decide) (by decide)
    ![w3Sub 1, w3Sub 1, w3Sub 1]
    ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hy1, hy1, hy1])

/-- Regime `I₁` is excluded if `w13`, `y3` are alive on `T₀` (upper `0` skips lower `2`; `c₀` step through upper `3`). -/
theorem not_inRegimeI1_of_alive_w13_y3 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hw13 : TripleAlive P (w2Sub 1 3 (by decide))) (hy3 : TripleAlive P (w3Sub 3)) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hw13)
    2 (by decide) ![1, 3, 4] (by decide) (by decide) (by decide)
    ![w2Sub 1 3 (by decide), w2Sub 1 3 (by decide), w2Sub 1 3 (by decide)]
    ![w2Init 2 4 (by decide), w2Init 1 4 (by decide), w2Init 1 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw13, hw13, hw13])
    3 (by decide) (by decide) ![1, 2, 4] (by decide) (by decide) (by decide)
    ![w2Sub 1 3 (by decide), w2Sub 1 3 (by decide), w3Sub 3]
    ![w2Init 2 4 (by decide), w2Init 1 4 (by decide), edgeY5 3 4 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw13, hw13, hy3])

/-- Regime `I₁` is excluded if `y0`, `y1` are alive on `T₀` (upper `0` skips lower `4`; `c₀` step through upper `1`). -/
theorem not_inRegimeI1_of_alive_y0_y1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : TripleAlive P (w3Sub 0)) (hy1 : TripleAlive P (w3Sub 1)) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hy0)
    4 (by decide) ![1, 2, 3] (by decide) (by decide) (by decide)
    ![w3Sub 0, w3Sub 0, w3Sub 0]
    ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hy0, hy0, hy0])
    1 (by decide) (by decide) ![2, 3, 4] (by decide) (by decide) (by decide)
    ![w3Sub 1, w3Sub 1, w3Sub 1]
    ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hy1, hy1, hy1])

/-- Regime `I₁` is excluded if `y0`, `y3` are alive on `T₀` (upper `0` skips lower `4`; `c₀` step through upper `4`). -/
theorem not_inRegimeI1_of_alive_y0_y3 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0 : TripleAlive P (w3Sub 0)) (hy3 : TripleAlive P (w3Sub 3)) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hy0)
    4 (by decide) ![1, 2, 3] (by decide) (by decide) (by decide)
    ![w3Sub 0, w3Sub 0, w3Sub 0]
    ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hy0, hy0, hy0])
    4 (by decide) (by decide) ![1, 2, 3] (by decide) (by decide) (by decide)
    ![w3Sub 3, w3Sub 3, w3Sub 3]
    ![edgeY5 1 4 (by decide), edgeY5 2 4 (by decide), edgeY5 3 4 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hy3, hy3, hy3])

/-- Regime `I₁` is excluded if `b`, `y0`, `y2` are alive on `T₀` (upper `0` skips lower `4`; `c₀` step through upper `2`). -/
theorem not_inRegimeI1_of_alive_b_y0_y2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hb : TripleAlive P (bSub)) (hy0 : TripleAlive P (w3Sub 0)) (hy2 : TripleAlive P (w3Sub 2)) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hb)
    4 (by decide) ![1, 2, 3] (by decide) (by decide) (by decide)
    ![bSub, w3Sub 0, w3Sub 0]
    ![emptyInit, edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hb, hy0, hy0])
    2 (by decide) (by decide) ![1, 3, 4] (by decide) (by decide) (by decide)
    ![bSub, w3Sub 2, w3Sub 2]
    ![emptyInit, edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hb, hy2, hy2])

/-- Regime `I₁` is excluded if `w01`, `y0`, `y2` are alive on `T₀` (upper `0` skips lower `4`; `c₀` step through upper `3`). -/
theorem not_inRegimeI1_of_alive_w01_y0_y2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hw01 : TripleAlive P (w2Sub 0 1 (by decide))) (hy0 : TripleAlive P (w3Sub 0)) (hy2 : TripleAlive P (w3Sub 2)) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hw01)
    4 (by decide) ![1, 2, 3] (by decide) (by decide) (by decide)
    ![w3Sub 0, w3Sub 0, w3Sub 0]
    ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hy0, hy0, hy0])
    3 (by decide) (by decide) ![1, 4, 2] (by decide) (by decide) (by decide)
    ![w2Sub 0 1 (by decide), w2Sub 0 1 (by decide), w3Sub 2]
    ![w2Init 0 2 (by decide), w2Init 0 1 (by decide), edgeY5 2 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw01, hw01, hy2])

/-- Regime `I₁` is excluded if `w02`, `y0`, `y2` are alive on `T₀` (upper `0` skips lower `4`; `c₀` step through upper `2`). -/
theorem not_inRegimeI1_of_alive_w02_y0_y2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hw02 : TripleAlive P (w2Sub 0 2 (by decide))) (hy0 : TripleAlive P (w3Sub 0)) (hy2 : TripleAlive P (w3Sub 2)) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hw02)
    4 (by decide) ![1, 2, 3] (by decide) (by decide) (by decide)
    ![w3Sub 0, w3Sub 0, w3Sub 0]
    ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hy0, hy0, hy0])
    2 (by decide) (by decide) ![1, 3, 4] (by decide) (by decide) (by decide)
    ![w2Sub 0 2 (by decide), w3Sub 2, w3Sub 2]
    ![w2Init 0 3 (by decide), edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw02, hy2, hy2])

/-- Regime `I₁` is excluded if `w03`, `y0`, `y2` are alive on `T₀` (upper `0` skips lower `4`; `c₀` step through upper `2`). -/
theorem not_inRegimeI1_of_alive_w03_y0_y2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hw03 : TripleAlive P (w2Sub 0 3 (by decide))) (hy0 : TripleAlive P (w3Sub 0)) (hy2 : TripleAlive P (w3Sub 2)) : ¬ InRegimeI1 P :=
  not_inRegimeI1_of_sweepData h (topASub_ne_zero_of_tripleAlive h.multiAffine (by decide) hw03)
    4 (by decide) ![1, 2, 3] (by decide) (by decide) (by decide)
    ![w3Sub 0, w3Sub 0, w3Sub 0]
    ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hy0, hy0, hy0])
    2 (by decide) (by decide) ![1, 3, 4] (by decide) (by decide) (by decide)
    ![w2Sub 0 3 (by decide), w3Sub 2, w3Sub 2]
    ![w2Init 0 4 (by decide), edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)]
    (by decide) (by decide) (by decide) (by decide)
    (by intro j; fin_cases j; exacts [hw03, hy2, hy2])

/-! ## The residual -/

private theorem tripleCollapse_diagCollapse_cases (v : NonTop4) :
    (v = w1Sub 0 ∧ diagCollapse v = w1Sub 0) ∨
    (v ≠ w1Sub 0 ∧ tripleCollapse v = w1Sub 1 ∧ diagCollapse v = w1Sub 0) ∨
    (v ≠ w1Sub 0 ∧ tripleCollapse v = v ∧ diagCollapse v = v) := by
  revert v; decide

/-- In Regime `I₁` the slot `u₀` is dead on `T₀`: `P|_{T₀} = (u₀ - t) · R` with `R` free of `u₀`. -/
theorem tripleDead_u0_of_inRegimeI1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P) : TripleDead P (w1Sub 0) := by
  have hAdeg : (topASub P).degreeOf (w1Sub 0) ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) _
  have hBdeg : (topBSub P).degreeOf (w1Sub 0) ≤ 1 := degreeOf_restrictNonTop_le hMA _
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_
  rw [eval_rename]
  set g : NonTop4 → K := f ∘ tripleCollapse with hg
  -- At `u₀ = t` the point lies on `D`.
  have hD : update g (w1Sub 0) (f (w1Sub 1)) =
      fun v : NonTop4 ↦ (update f (w1Sub 0) (f (w1Sub 1))) (diagCollapse v) := by
    funext v
    rcases tripleCollapse_diagCollapse_cases v with ⟨rfl, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [update_self, h2, update_self]
    · rw [update_of_ne h1, h3, update_self, hg, Function.comp_apply, h2]
    · rw [update_of_ne h1, h3, update_of_ne h1, hg, Function.comp_apply, h2]
  obtain ⟨hAD, hBD⟩ := eval_topAB_diagCollapse_eq_zero_of_inRegimeI1 hMA hI1
    (update f (w1Sub 0) (f (w1Sub 1)))
  rw [← hD] at hAD hBD
  rw [eval_update_of_degreeOf_le_one hAdeg] at hAD
  rw [eval_update_of_degreeOf_le_one hBdeg] at hBD
  have hAg := eval_update_of_degreeOf_le_one hAdeg g (g (w1Sub 0))
  have hBg := eval_update_of_degreeOf_le_one hBdeg g (g (w1Sub 0))
  rw [update_eq_self] at hAg hBg
  rw [wronskianSub, map_sub, map_mul, map_mul]
  linear_combination eval g (pderiv (w1Sub 0) (topASub P)) * hBg -
    eval g (pderiv (w1Sub 0) (topBSub P)) * hAg +
    eval g (pderiv (w1Sub 0) (topASub P)) * hBD - eval g (pderiv (w1Sub 0) (topBSub P)) * hAD

/-- The three dead patterns on `T₀` that the sweeps of `not_inRegimeI1_of_sweepData` leave open.
`w₁₂` and `w₂₃` are dead, and the alive slots lie in `{w₁₃, y₀, y₂}`, or in
`{b, w₀₁, w₀₂, w₀₃, y₀}`, or in `{b, w₀₁, w₀₂, w₀₃, y₁, y₂, y₃}`. -/
def RegimeI1ResidualDead (P : MvPolynomial (Vertex 4) K) : Prop :=
  TripleDead P (w2Sub 1 2 (by decide)) ∧ TripleDead P (w2Sub 2 3 (by decide)) ∧
  ((TripleDead P bSub ∧ TripleDead P (w2Sub 0 1 (by decide)) ∧
      TripleDead P (w2Sub 0 2 (by decide)) ∧ TripleDead P (w2Sub 0 3 (by decide)) ∧
      TripleDead P (w3Sub 1) ∧ TripleDead P (w3Sub 3)) ∨
    (TripleDead P (w2Sub 1 3 (by decide)) ∧ TripleDead P (w3Sub 1) ∧ TripleDead P (w3Sub 2) ∧
      TripleDead P (w3Sub 3)) ∨
    (TripleDead P (w2Sub 1 3 (by decide)) ∧ TripleDead P (w3Sub 0)))

/-- **The residual of Regime `I₁`.** An `AllDegCandidate` in Regime `I₁` has one of the three dead
patterns of `RegimeI1ResidualDead` on `T₀`. -/
theorem regimeI1ResidualDead_of_inRegimeI1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) : RegimeI1ResidualDead P := by
  have d12 : TripleDead P (w2Sub 1 2 (by decide)) := by
    by_contra hne; exact not_inRegimeI1_of_alive_w12 h hne hI1
  have d23 : TripleDead P (w2Sub 2 3 (by decide)) := by
    by_contra hne; exact not_inRegimeI1_of_alive_w23 h hne hI1
  refine ⟨d12, d23, ?_⟩
  by_cases h13 : TripleDead P (w2Sub 1 3 (by decide))
  · by_cases hy0 : TripleDead P (w3Sub 0)
    · exact Or.inr (Or.inr ⟨h13, hy0⟩)
    · have dy1 : TripleDead P (w3Sub 1) := by
        by_contra hne; exact not_inRegimeI1_of_alive_y0_y1 h hy0 hne hI1
      have dy3 : TripleDead P (w3Sub 3) := by
        by_contra hne; exact not_inRegimeI1_of_alive_y0_y3 h hy0 hne hI1
      by_cases hy2 : TripleDead P (w3Sub 2)
      · exact Or.inr (Or.inl ⟨h13, dy1, hy2, dy3⟩)
      · refine Or.inl ⟨?_, ?_, ?_, ?_, dy1, dy3⟩
        · by_contra hne; exact not_inRegimeI1_of_alive_b_y0_y2 h hne hy0 hy2 hI1
        · by_contra hne; exact not_inRegimeI1_of_alive_w01_y0_y2 h hne hy0 hy2 hI1
        · by_contra hne; exact not_inRegimeI1_of_alive_w02_y0_y2 h hne hy0 hy2 hI1
        · by_contra hne; exact not_inRegimeI1_of_alive_w03_y0_y2 h hne hy0 hy2 hI1
  · refine Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hne; exact not_inRegimeI1_of_alive_b_w13 h hne h13 hI1
    · by_contra hne; exact not_inRegimeI1_of_alive_w01_w13 h hne h13 hI1
    · by_contra hne; exact not_inRegimeI1_of_alive_w02_w13 h hne h13 hI1
    · by_contra hne; exact not_inRegimeI1_of_alive_w03_w13 h hne h13 hI1
    · by_contra hne; exact not_inRegimeI1_of_alive_w13_y1 h h13 hne hI1
    · by_contra hne; exact not_inRegimeI1_of_alive_w13_y3 h h13 hne hI1

/-- **Open statement.** No `AllDegCandidate` in Regime `I₁` has slot `u₀` dead on `T₀` together with
one of the three dead patterns of `RegimeI1ResidualDead`. -/
def HypRegimeI1Residual (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → InRegimeI1 P →
    TripleDead P (w1Sub 0) → RegimeI1ResidualDead P → False

/-- `GapRegimeI1 K` is equivalent to `HypRegimeI1Residual K`. -/
theorem gapRegimeI1_iff_hypRegimeI1Residual [Infinite K] :
    GapRegimeI1 K ↔ HypRegimeI1Residual K :=
  ⟨fun g P h hI1 _ _ ↦ g P h hI1, fun H P h hI1 ↦
    H P h hI1 (tripleDead_u0_of_inRegimeI1 h.multiAffine hI1)
      (regimeI1ResidualDead_of_inRegimeI1 h hI1)⟩

/-- `HypRegimeI1TripleWeak K` implies `HypRegimeI1Residual K`. -/
theorem hypRegimeI1Residual_of_hypRegimeI1TripleWeak [Infinite K]
    (H : HypRegimeI1TripleWeak K) : HypRegimeI1Residual K :=
  gapRegimeI1_iff_hypRegimeI1Residual.mp (gapRegimeI1_of_hypRegimeI1TripleWeak H)

end RegimeI1Sweeps

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
