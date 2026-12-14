module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaTripleNV
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LevelInfClose

/-!
# Regime `I₁` (and so Branch 3B) from the triple-locus statement (`Branch3BTripleNV`)

This module does **not** prove that Regime `I₁` is empty. It proves that Regime `I₁` is empty for
every `AllDegCandidate P` that satisfies `TripleNV P` (module `LeafAlphaTripleNV`): the Wronskians
`W_{lagW3 0}(P)` and `W_{lagW3 1}(P)` do not vanish identically on `T₀ = {u₁ = u₂ = u₃}`.
Only `P` itself is used, and neither `HypBlock3Wall` nor the `δ`-configuration is needed.

* `not_inRegimeI1_of_tripleNV`: `AllDegCandidate P` and `TripleNV P` give `¬ InRegimeI1 P`.
* `gapRegimeI1_of_hypTripleNV : HypTripleNV K → GapRegimeI1 K`.
* `hypRegimeI1Branch3B_of_hypTripleNV : HypTripleNV K → HypRegimeI1Branch3B K` (vacuously: Branch 3B
  assumes `InRegimeI1 P`).
* `allDegCandidate_not_levelInf_of_hypTripleNV`: `HypTripleNV K` and `GapLeafBeta K` exclude
  Stratum 5c; `not_layerPoly_eq_zero_of_isBHCCPoly_of_hypTripleNV` is the `hLevel` form.

`HypTripleNV K` and `GapLeafBeta K` are open.

Proof (the `c₀` pattern of `Block3WallC0`, with the collapse of `LeafAlphaTripleNV`). Place the full
weight-1 diagonal `D` on lower `0` of `Q₅` (`diagCollapse5`: `e₂, e₃, e₄ ↦ e₁`). Lowers `1, …, 4` lie
on `T₀`. In Regime `I₁` both `A` and `B` vanish on `D`, so the top of lower `0` is indeterminate.

* Upper `0` is nondegenerate: `exists_upper_AB_ne_zero_of_sweep3_erase` (privates `edgeY5 0 k`,
  `k = 2, 3, 4`, local slot `lagW3 0` of lower `k` on `T₀`). Lower `0` is not used by upper `0`.
* The `c₀` lemma `wronskian_upperSubst_eq_zero_of_collapse` (`j₀ = 0`, `i = 1`) gives
  `W_{lagW3 0} = 0` at the upper-`1` profile.
* The skip sweep `eval_zero_of_triangular_sweep_skip1` of upper `1` (privates `edgeY5 1 k`,
  `k = 2, 3, 4`, local slot `lagW3 1` of lower `k` on `T₀`, skipping lower `0`) gives
  `wronskianSub P (lagW3 0) = 0`, which contradicts `wronskianSub_ne_zero`.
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

section Branch3BTripleNV

variable {K : Type*} [Field K]

/-- In Regime `I₁`, `A` and `B` vanish on the collapse `diagCollapse` (`D`). -/
theorem eval_topAB_diagCollapse_eq_zero_of_inRegimeI1 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P) (y : NonTop4 → K) :
    eval (fun v : NonTop4 ↦ y (diagCollapse v)) (topASub P) = 0 ∧
      eval (fun v : NonTop4 ↦ y (diagCollapse v)) (topBSub P) = 0 := by
  have hfun : (fun v : NonTop4 ↦ y (diagCollapse v)) =
      fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then y (w1Sub 0) else y v := by
    funext v; unfold diagCollapse; split_ifs <;> rfl
  rw [hfun]
  exact eval_topABSub_w1Const_eq_zero_of_inRegimeI1 hMA hI1 (y (w1Sub 0)) y

/-- Sweep variables for upper `0`: `edgeY5 0 k` for `k = 2, 3, 4`. -/
def v0T (i : Fin 3) : InitialVertex 4 := edgeY5 0 (k3T i) (k3T_ne_zero i).symm

theorem v0T_injective : Injective v0T := by decide

theorem diagCollapse5_upper0_ne_v0T (i : Fin 3) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) :
    diagCollapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ v0T i := by
  revert i u hw; decide

theorem diagCollapse5_lower_ne_v0T (i j : Fin 3) (hij : i < j) (u : NonTop4) :
    diagCollapse5 (lowerInitSub (k3T i) u) ≠ v0T j := by
  revert i j hij u; decide

theorem diagCollapse5_lower_eq_v0T_iff (i : Fin 3) (u : NonTop4) :
    diagCollapse5 (lowerInitSub (k3T i) u) = v0T i ↔ u = w3Sub 0 := by
  revert i u; decide

/-- **Regime `I₁` from the triple locus.** An `AllDegCandidate P` with `TripleNV P` is not in
Regime `I₁`. -/
theorem not_inRegimeI1_of_tripleNV [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hT : TripleNV P) : ¬ InRegimeI1 P := by
  intro hI1
  classical
  have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) u
  have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le h.multiAffine u
  have hAT : rename tripleCollapse (topASub P) ≠ 0 := fun h0 ↦
    hT.1 (rename_wronskianSub_eq_zero_of_topA h.multiAffine tripleCollapse_eq_w3Sub0_iff h0)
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
      ∏ i : Fin 3, rename (diagCollapse5 ∘ lowerInitSub (k3T i)) (wronskianSub P (w3Sub 0))
    have hP3 : P3 ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlowA j)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hWlow i _ hT.1)
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP3
    dsimp only [P3] at ha₀; rw [map_mul, map_prod, map_prod] at ha₀
    have ha₀_low (m : Fin 5) (hm : m ≠ 0) : eval (a₀ ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1) j (Finset.mem_univ j)
      rwa [eval_rename] at h1
    have ha₀_W (i : Fin 3) : eval (a₀ ∘ diagCollapse5 ∘ lowerInitSub (k3T i))
        (wronskianSub P (w3Sub 0)) ≠ 0 := by
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) i (Finset.mem_univ i)
      rwa [eval_rename] at h1
    exact exists_upper_AB_ne_zero_of_sweep3_erase h diagCollapse5 0 1 (by decide) k3T
      k3T_injective k3T_ne_zero k3T_ne_one v0T v0T_injective diagCollapse5_upper0_inj
      diagCollapse5_upper0_ne_v0T diagCollapse5_lower_ne_v0T a₀ ha₀_low
      (fun i ↦ exists_nc_of_wronskian_at_slot h.multiAffine diagCollapse5 (k3T i) (v0T i) (w3Sub 0)
        (diagCollapse5_lower_eq_v0T_iff i) a₀ (ha₀_W i))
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
    ∏ i : Fin 3, rename (diagCollapse5 ∘ lowerInitSub (k3T i)) (wronskianSub P (w3Sub 1))
  have hPT_ne : PT ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlowA j))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hWlow i _ hT.2)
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
      (wronskianSub P (w3Sub 1)) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₁).2) i (Finset.mem_univ i)
    rwa [eval_rename] at h1
  have hA0' (y : NonTop4 → K) : eval (fun v : NonTop4 ↦ y (diagCollapse v)) (topASub P) = 0 :=
    (eval_topAB_diagCollapse_eq_zero_of_inRegimeI1 h.multiAffine hI1 y).1
  have hB0' (y : NonTop4 → K) : eval (fun v : NonTop4 ↦ y (diagCollapse v)) (topBSub P) = 0 :=
    (eval_topAB_diagCollapse_eq_zero_of_inRegimeI1 h.multiAffine hI1 y).2
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have hW_all : wronskianSub P ⟨lagW3 (dIdx 1 0), lagW3_ne_top4V _⟩ = 0 := by
    refine eval_zero_of_triangular_sweep_skip1 h.multiAffine diagCollapse5 1 0 h01 k3T k3T_injective
      k3T_ne_one k3T_ne_zero v3T v3T_injective diagCollapse5_upper1_inj diagCollapse5_upper1_ne_v3T
      diagCollapse5_lower_ne_v3T Gopen a₁ ha₁_G ha₁_low
      (fun i ↦ exists_nc_of_wronskian_at_slot h.multiAffine diagCollapse5 (k3T i) (v3T i) (w3Sub 1)
        (diagCollapse5_lower_eq_v3T_iff i) a₁ (ha₁_W i))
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

/-- `HypTripleNV K` excludes Regime `I₁`. -/
theorem gapRegimeI1_of_hypTripleNV [Infinite K] (H : HypTripleNV K) : GapRegimeI1 K :=
  fun P h ↦ not_inRegimeI1_of_tripleNV h (H P h)

/-- `HypTripleNV K` gives Branch 3B (vacuously: Branch 3B assumes `InRegimeI1 P`). -/
theorem hypRegimeI1Branch3B_of_hypTripleNV [Infinite K] (H : HypTripleNV K) :
    HypRegimeI1Branch3B K :=
  fun P h hI1 _ _ _ _ ↦ not_inRegimeI1_of_tripleNV h (H P h) hI1

/-- **Stratum 5c from two open statements.** `HypTripleNV K` and `GapLeafBeta K` exclude Stratum 5c
for every `AllDegCandidate` over an infinite field. -/
theorem allDegCandidate_not_levelInf_of_hypTripleNV [Infinite K] (H : HypTripleNV K)
    (gβ : GapLeafBeta K) {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (h5c : LevelInfStratum5c P) : False :=
  allDegCandidate_not_levelInf_of_gaps (gapRegimeI1_of_hypTripleNV H)
    (gapLeafAlphaC1Const_of_hypTripleNV H) (gapLeafAlphaC2_of_hypTripleNV H) gβ h h5c

/-- The `hLevel` form: given `HypTripleNV K` and `GapLeafBeta K`, no `IsBHCCPoly Q` has
`layerPoly Q = 0`. -/
theorem not_layerPoly_eq_zero_of_isBHCCPoly_of_hypTripleNV [IsAlgClosed K] [CharZero K]
    (H : HypTripleNV K) (gβ : GapLeafBeta K) :
    ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False := by
  intro Q h hL
  obtain ⟨hA, hB⟩ := GlobalO1LevelProp.isBHCCPoly_levelIdeal_implies_stratum5c h hL
  exact allDegCandidate_not_levelInf_of_hypTripleNV H gβ (allDegCandidate_of_isBHCCPoly h).1
    ⟨hL, hA, hB⟩

end Branch3BTripleNV

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
