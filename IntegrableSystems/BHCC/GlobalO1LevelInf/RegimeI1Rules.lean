module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.C0Engines
public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Crux

/-!
# Regime `I₁`: the `α`-rule (`RegimeI1Rules`, O1 lane L8u)

Kernel-checked proof of `HypRegimeI1AlphaRule K` (statement in `RegimeI1Crux`; paper proof in
`docs/conjectures/o1-level-inf-l8t.md` §3.1).

Setting: an `AllDegCandidate P` in Regime `I₁`, placement `diagCollapse5` (lower `0` on `D`, lowers
`1, …, 4` on `T₀`), and slot `y₀` alive on `T₀`.

* The vertex `e₀ = {0}` is the slot `u₀` of every lower `m ≠ 0` and is dead there
  (`tripleDead_u0_of_inRegimeI1`), so changing it changes no top `Z_m`
  (`lowerZ_update_of_wronskian_eq_zero`). In upper `0` it is the slot `b`. In no other upper
  face does it occur.
* Upper `0` is swept by the four vertices `{N ∖ m}` at the slot `y₀` of lower `m`, so the cleared
  Wronskian of upper `0` at `b` is nonzero (`clearedUpperW_ne_zero_of_sweep4`). At a point where
  it is nonzero, moving `e₀` gives two data points with the same profile of upper `i` and
  non-proportional pairs `(Â₀, B̂₀)`.
* The two-point `c₀` identity (`topAB_eq_zero_of_c0_two_point`) then makes `A` and `B` vanish at
  the profile of upper `i` for every value `c₀` of its slot of `Z₀`. So `W_s(P)` vanishes there for
  the slot `s` of any third lower `jt`, and `W_s` does not depend on that slot.
* Two lowers `k 0, k 1` swept by vertices hidden from upper `i` make that profile dense
  (`eval_zero_of_sweepN` with two swept lowers), so `W_s(P) ≡ 0`, against `wronskianSub_ne_zero`.

`false_of_alphaData` is this template. Five instances kill `w₀₁` (upper `4`), `w₀₂`, `w₀₃`
(upper `1`), `w₁₃`, `y₂` (upper `2`); `hypRegimeI1AlphaRule` assembles them.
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

section RegimeI1Rules

variable {K : Type*} [Field K]

/-! ## 1. Placement facts -/

theorem diagCollapse5_upper_ne_e0 (i : Fin 5) (hi : i ≠ 0) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth i true u.1) < 4) :
    diagCollapse5 ⟨Fin.insertNth i true u.1, hw⟩ ≠ w1Init 0 := by
  revert i u; decide

theorem diagCollapse5_upper0_eq_e0_iff (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) :
    diagCollapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ = w1Init 0 ↔ u = bSub := by
  revert u; decide

theorem weight_insertNth_bSub : Cube.weight (Fin.insertNth (0 : Fin 5) true bSub.1) < 4 := by
  decide

theorem diagCollapse5_lower_eq_e0_iff (m : Fin 5) (hm : m ≠ 0) (u : NonTop4) :
    diagCollapse5 (lowerInitSub m u) = w1Init 0 ↔ u = w1Sub 0 := by
  revert m u; decide

theorem diagCollapse5_lower_y0_iff (j : Fin 4) (u : NonTop4) :
    diagCollapse5 (lowerInitSub j.succ u) = edgeY5 0 j.succ (Fin.succ_ne_zero j).symm ↔
      u = w3Sub 0 := by
  revert j u; decide

/-- In Regime `I₁` lower `0` is degenerate at every point of the placement `diagCollapse5`. -/
theorem lower0_degenerate_of_inRegimeI1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P) (a : InitialData 4 K) :
    eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) 0) = 0 ∧
      eval (a ∘ diagCollapse5) (lowerB4 (polyFn P) 0) = 0 := by
  rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]
  have hc : (a ∘ diagCollapse5) ∘ lowerInitSub 0 = fun v ↦ (a ∘ diagEmb) (diagCollapse v) := by
    funext v; exact congrArg a (congrFun diagCollapse5_lower0 v)
  rw [hc]; exact eval_topAB_diagCollapse_eq_zero_of_inRegimeI1 hMA hI1 _

/-- The shift `e₀ ↦ e₀ + 1` of the data. -/
def shiftE0 (R : MvPolynomial (InitialVertex 4) K) : MvPolynomial (InitialVertex 4) K :=
  aeval (fun w ↦ if w = w1Init 0 then X w + 1 else X w) R

theorem eval_shiftE0 (a : InitialData 4 K) (R : MvPolynomial (InitialVertex 4) K) :
    eval a (shiftE0 R) = eval (update a (w1Init 0) (a (w1Init 0) + 1)) R := by
  unfold shiftE0; rw [eval_aeval_eq]
  refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
  by_cases hw : w = w1Init 0
  · subst hw; simp
  · simp [hw, update_of_ne hw]

theorem shiftE0_ne_zero [Infinite K] {R : MvPolynomial (InitialVertex 4) K} (hR : R ≠ 0) :
    shiftE0 R ≠ 0 := by
  obtain ⟨b, hb⟩ := CubeType.exists_eval_ne_zero_iff.mpr hR
  intro h0; apply hb
  have h1 := congrArg (MvPolynomial.eval (update b (w1Init 0) (b (w1Init 0) - 1))) h0
  rwa [eval_shiftE0, map_zero, update_self, update_idem, sub_add_cancel, update_eq_self] at h1

/-! ## 2. The template -/

/-- **The `α`-rule template.** In Regime `I₁` with `y₀` alive on `T₀`, let `i ≠ 0` be an upper
face, `jt ∉ {0, i}` a test lower, and `k 0, k 1` the two other lowers feeding upper `i`, swept by
vertices `v 0, v 1` hidden from upper `i` (triangular) at alive slots `s 0, s 1`. Contradiction. -/
theorem false_of_alphaData [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) (hy0 : TripleAlive P (w3Sub 0))
    (i : Fin 5) (hi : i ≠ 0) (jt : Fin 5) (hjt0 : jt ≠ 0) (hjti : jt ≠ i)
    (k : Fin 2 → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ i) (hk_ne0 : ∀ j, k j ≠ 0)
    (hcover : ∀ m : Fin 5, m ≠ i → (∀ j, k j ≠ m) → m = 0 ∨ m = jt)
    (v : Fin 2 → InitialVertex 4)
    (hv_up : ∀ (j : Fin 2) (u : NonTop4) (hw : Cube.weight (Fin.insertNth i true u.1) < 4),
      diagCollapse5 ⟨Fin.insertNth i true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ a b : Fin 2, a < b → ∀ u : NonTop4, diagCollapse5 (lowerInitSub (k a) u) ≠ v b)
    (s : Fin 2 → NonTop4)
    (hv_slot : ∀ (j : Fin 2) (u : NonTop4), diagCollapse5 (lowerInitSub (k j) u) = v j ↔ u = s j)
    (hW : ∀ j, TripleAlive P (s j)) : False := by
  classical
  have hMA := h.multiAffine
  have hAT : rename tripleCollapse (topASub P) ≠ 0 :=
    topASub_ne_zero_of_tripleAlive hMA (by decide) hy0
  have hlowA (m : Fin 5) (hm : m ≠ 0) : rename diagCollapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
    rw [lowerA4_eq_rename_topASub hMA, rename_rename]
    exact rename_ne_zero_of_factor (diagCollapse5_lower_succ j) (tripleEmb_injective j) hAT
  have hWlow (m : Fin 5) (hm : m ≠ 0) (s' : NonTop4) (hs : TripleAlive P s') :
      rename (diagCollapse5 ∘ lowerInitSub m) (wronskianSub P s') ≠ 0 := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
    exact rename_ne_zero_of_factor (diagCollapse5_lower_succ j) (tripleEmb_injective j) hs
  have hdead (m : Fin 5) (hm : m ≠ 0) (a : InitialData 4 K) :
      eval (a ∘ diagCollapse5 ∘ lowerInitSub m) (wronskianSub P (w1Sub 0)) = 0 := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
    have h0 : rename (diagCollapse5 ∘ lowerInitSub (Fin.succ j)) (wronskianSub P (w1Sub 0)) = 0 := by
      rw [rename_comp_eq_rename_rename (diagCollapse5_lower_succ j),
        show rename tripleCollapse (wronskianSub P (w1Sub 0)) = 0 from
          tripleDead_u0_of_inRegimeI1 hMA hI1, map_zero]
    have h1 := congrArg (MvPolynomial.eval a) h0
    rwa [eval_rename, map_zero] at h1
  -- Upper `0`: the cleared Wronskian at `b` is nonzero.
  have hGup : clearedUpperW P diagCollapse5 0 bSub ≠ 0 := by
    let P4 : MvPolynomial (InitialVertex 4) K :=
      (∏ j : Fin 4, rename diagCollapse5 (lowerA4 (polyFn P) j.succ)) *
        ∏ j : Fin 4, rename (diagCollapse5 ∘ lowerInitSub j.succ) (wronskianSub P (w3Sub 0))
    have hP4 : P4 ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlowA _ (Fin.succ_ne_zero j))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hWlow _ (Fin.succ_ne_zero j) _ hy0)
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
  -- The open set.
  let Gopen : MvPolynomial (InitialVertex 4) K :=
    clearedUpperW P diagCollapse5 0 bSub *
      (∏ j : Fin 4, rename diagCollapse5 (lowerA4 (polyFn P) j.succ)) *
      ∏ j : Fin 4, shiftE0 (rename diagCollapse5 (lowerA4 (polyFn P) j.succ))
  have hGopen_ne : Gopen ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGup (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      hlowA _ (Fin.succ_ne_zero j)))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ shiftE0_ne_zero (hlowA _ (Fin.succ_ne_zero j)))
  have hGopen (a : InitialData 4 K) (ha : eval a Gopen ≠ 0) :
      eval a (clearedUpperW P diagCollapse5 0 bSub) ≠ 0 ∧
      (∀ m : Fin 5, m ≠ 0 → eval (a ∘ diagCollapse5) (lowerA4 (polyFn P) m) ≠ 0) ∧
      (∀ m : Fin 5, m ≠ 0 → eval (update a (w1Init 0) (a (w1Init 0) + 1) ∘ diagCollapse5)
        (lowerA4 (polyFn P) m) ≠ 0) := by
    dsimp only [Gopen] at ha
    rw [map_mul, map_mul, map_prod, map_prod] at ha
    refine ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2) j
        (Finset.mem_univ j)
      rwa [eval_rename] at h1
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).2) j (Finset.mem_univ j)
      rwa [eval_shiftE0, eval_rename] at h1
  -- The `α` step: at every point of the open set, `A = B = 0` at the profile of upper `i`.
  have halpha (a : InitialData 4 K) (ha : eval a Gopen ≠ 0) (c₀ : K) :
      eval (update (collapseUpperProf P diagCollapse5 a i) (upSlot i 0) c₀) (topASub P) = 0 ∧
      eval (update (collapseUpperProf P diagCollapse5 a i) (upSlot i 0) c₀) (topBSub P) = 0 := by
    obtain ⟨hGa, hlo, hlo'⟩ := hGopen a ha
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
    have eB' := eval_update_of_degreeOf_le_one (P := topBSub P) (degreeOf_restrictNonTop_le hMA bSub)
      p (a (w1Init 0) + 1)
    have eA := eval_update_of_degreeOf_le_one (P := topASub P)
      (degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) bSub)
      p (p bSub)
    have eB := eval_update_of_degreeOf_le_one (P := topBSub P) (degreeOf_restrictNonTop_le hMA bSub) p (p bSub)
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
  -- The final sweep through upper `i`.
  let s0 := upSlot i 0
  let st := upSlot i jt
  have hst : st ≠ s0 := fun heq ↦ hjt0 (upSlot_injective i hjti hi.symm heq)
  let Fc (c₀ : K) : MvPolynomial NonTop4 K :=
    aeval (fun u ↦ if u = s0 then C c₀ else X u) (wronskianSub P st)
  have hFc (c₀ : K) (g : NonTop4 → K) : eval g (Fc c₀) = eval (update g s0 c₀) (wronskianSub P st) := by
    dsimp only [Fc]; rw [eval_aeval_eq]
    refine congrArg (fun f ↦ MvPolynomial.eval f _) (funext fun u ↦ ?_)
    by_cases hu : u = s0
    · subst hu; simp
    · simp [hu, update_of_ne hu]
  let PW : MvPolynomial (InitialVertex 4) K :=
    Gopen * ∏ j : Fin 2, rename (diagCollapse5 ∘ lowerInitSub (k j)) (wronskianSub P (s j))
  have hPW : PW ≠ 0 := mul_ne_zero hGopen_ne
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hWlow _ (hk_ne0 j) _ (hW j))
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hPW
  dsimp only [PW] at ha₀
  rw [map_mul, map_prod] at ha₀
  have ha₀G : eval a₀ Gopen ≠ 0 := (mul_ne_zero_iff.mp ha₀).1
  have ha₀W (j : Fin 2) : eval (a₀ ∘ diagCollapse5 ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) j (Finset.mem_univ j)
    rwa [eval_rename] at h1
  have hFc0 (c₀ : K) : Fc c₀ = 0 := by
    refine eval_zero_of_sweepN hMA diagCollapse5 i k hk_inj hk_ne v (diagCollapse5_upper_inj i)
      hv_up hv_tri Gopen a₀ ha₀G (fun j ↦ (hGopen a₀ ha₀G).2.1 _ (hk_ne0 j))
      (fun j ↦ exists_nc_of_wronskian_at_slot hMA diagCollapse5 (k j) (v j) (s j) (hv_slot j) a₀
        (ha₀W j)) (Fc c₀) ?_ ?_
    · intro m hmi hmk g c
      rw [hFc, hFc]
      rcases hcover m hmi hmk with rfl | rfl
      · rw [update_idem]
      · rw [update_comm hst, eval_update_wronskianSub_self hMA]
    · intro a ha _
      rw [hFc]
      obtain ⟨hA, hB⟩ := halpha a ha c₀
      refine eval_wronskianSub_eq_zero_of_common_root hMA st _
        ((update (collapseUpperProf P diagCollapse5 a i) s0 c₀) st) ?_ ?_
      · rwa [update_eq_self]
      · rwa [update_eq_self]
  apply wronskianSub_ne_zero h.irreducible h.fullSupport hMA st
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
  have h1 := congrArg (MvPolynomial.eval g) (hFc0 (g s0))
  rwa [hFc, update_eq_self, map_zero] at h1

/-! ## 3. The five instances -/

/-- `w₁₃` is dead (upper `2`, test lower `1`; `a₁₄` moves `Z₃`, `a₁₃` moves `Z₄`, slot `w₁₃`). -/
theorem tripleDead_w13_of_alphaRule [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) (hy0 : TripleAlive P (w3Sub 0)) :
    TripleDead P (w2Sub 1 3 (by decide)) :=
  tripleDead_iff_not_tripleAlive.mpr fun hs ↦
    false_of_alphaData h hI1 hy0 2 (by decide) 1 (by decide) (by decide) ![3, 4] (by decide)
      (by decide) (by decide) (by decide)
      ![w2Init 1 4 (by decide), w2Init 1 3 (by decide)] (by decide) (by decide)
      ![w2Sub 1 3 (by decide), w2Sub 1 3 (by decide)] (by decide)
      (by intro j; fin_cases j <;> exact hs)

/-- `y₂` is dead (upper `2`, test lower `1`; `a₀₁₄` moves `Z₃`, `a₀₁₃` moves `Z₄`, slot `y₂`). -/
theorem tripleDead_y2_of_alphaRule [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) (hy0 : TripleAlive P (w3Sub 0)) :
    TripleDead P (w3Sub 2) :=
  tripleDead_iff_not_tripleAlive.mpr fun hs ↦
    false_of_alphaData h hI1 hy0 2 (by decide) 1 (by decide) (by decide) ![3, 4] (by decide)
      (by decide) (by decide) (by decide)
      ![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] (by decide) (by decide)
      ![w3Sub 2, w3Sub 2] (by decide)
      (by intro j; fin_cases j <;> exact hs)

/-- `w₀₂` is dead (upper `1`, test lower `4`; `a₀₃` moves `Z₂`, `a₀₂` moves `Z₃`, slot `w₀₂`). -/
theorem tripleDead_w02_of_alphaRule [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) (hy0 : TripleAlive P (w3Sub 0)) :
    TripleDead P (w2Sub 0 2 (by decide)) :=
  tripleDead_iff_not_tripleAlive.mpr fun hs ↦
    false_of_alphaData h hI1 hy0 1 (by decide) 4 (by decide) (by decide) ![2, 3] (by decide)
      (by decide) (by decide) (by decide)
      ![w2Init 0 3 (by decide), w2Init 0 2 (by decide)] (by decide) (by decide)
      ![w2Sub 0 2 (by decide), w2Sub 0 2 (by decide)] (by decide)
      (by intro j; fin_cases j <;> exact hs)

/-- `w₀₃` is dead (upper `1`, test lower `2`; `a₀₄` moves `Z₃`, `a₀₃` moves `Z₄`, slot `w₀₃`). -/
theorem tripleDead_w03_of_alphaRule [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) (hy0 : TripleAlive P (w3Sub 0)) :
    TripleDead P (w2Sub 0 3 (by decide)) :=
  tripleDead_iff_not_tripleAlive.mpr fun hs ↦
    false_of_alphaData h hI1 hy0 1 (by decide) 2 (by decide) (by decide) ![3, 4] (by decide)
      (by decide) (by decide) (by decide)
      ![w2Init 0 4 (by decide), w2Init 0 3 (by decide)] (by decide) (by decide)
      ![w2Sub 0 3 (by decide), w2Sub 0 3 (by decide)] (by decide)
      (by intro j; fin_cases j <;> exact hs)

/-- `w₀₁` is dead (upper `4`, test lower `3`; `a₀₂` moves `Z₁`, `a₀₁` moves `Z₂`, slot `w₀₁`). -/
theorem tripleDead_w01_of_alphaRule [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) (hy0 : TripleAlive P (w3Sub 0)) :
    TripleDead P (w2Sub 0 1 (by decide)) :=
  tripleDead_iff_not_tripleAlive.mpr fun hs ↦
    false_of_alphaData h hI1 hy0 4 (by decide) 3 (by decide) (by decide) ![1, 2] (by decide)
      (by decide) (by decide) (by decide)
      ![w2Init 0 2 (by decide), w2Init 0 1 (by decide)] (by decide) (by decide)
      ![w2Sub 0 1 (by decide), w2Sub 0 1 (by decide)] (by decide)
      (by intro j; fin_cases j <;> exact hs)

/-- **The `α`-rule** (`HypRegimeI1AlphaRule`, kernel-checked). -/
theorem hypRegimeI1AlphaRule [Infinite K] : HypRegimeI1AlphaRule K :=
  fun _ h hI1 hy0 ↦ ⟨tripleDead_w01_of_alphaRule h hI1 hy0, tripleDead_w02_of_alphaRule h hI1 hy0,
    tripleDead_w03_of_alphaRule h hI1 hy0, tripleDead_w13_of_alphaRule h hI1 hy0,
    tripleDead_y2_of_alphaRule h hI1 hy0⟩

/-- Regime `I₁` from the graph rule and the crux alone. -/
theorem gapRegimeI1_of_graphRule_crux [Infinite K] (Hg : HypRegimeI1GraphRule K)
    (Hc : HypRegimeI1Crux K) : GapRegimeI1 K :=
  gapRegimeI1_of_alphaRule_graphRule_crux hypRegimeI1AlphaRule Hg Hc

end RegimeI1Rules

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
