/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcCloseKillW3Ne0

/-!
# Theorem B (`Klein ≢ 0` Exclusion): Core Star-Parametrization & Weighted Cross-Kill Infrastructure

Publicly exports the general-center weighted cross-kill machinery from `World2S2JcCloseKillW3Ne0`
in a dedicated namespace, plus the refactored `ratio_indep_y_of_span_two_w3_le1` bridge so that
both generic good centers and the two `c₂ = 0` exceptional forms `E₁, E₂` share the exact same
`β = 0` elimination without duplication.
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

theorem starIdxC_nsVertC (ic : Fin 5) (k : Fin 6) :
    starIdxC ic (nsVertC ic k) = some (Sum.inl k) := by revert ic k; decide

theorem starIdxC_stVertC (ic : Fin 5) (q : Fin 4) :
    starIdxC ic (stVertC ic q) = some (Sum.inr q) := by revert ic q; decide

theorem starIdxC_none_of_wt_ne3 (ic : Fin 5) (w : Vertex 5) (hw : Cube.weight w ≠ 3) :
    starIdxC ic w = none := by revert ic w hw; decide

theorem stVertC_eq_miss2Vert (ic : Fin 5) (q : Fin 4) :
    stVertC ic q = miss2Vert ic (ic.succAbove q) := by revert ic q; decide

theorem wt_top4V_kw : Cube.weight (top4V : Vertex 4) = 4 := by decide
theorem wt_lagW3_kw (q : Fin 4) : Cube.weight (lagW3 q) = 3 := by revert q; decide
theorem lagW3_lagW3Idx_kw (v : Vertex 4) (h : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by revert v h; decide
theorem lagW3Idx_lagW3_kw (q : Fin 4) : lagW3Idx (lagW3 q) = q := by revert q; decide
theorem wt_w2Vert4_kw (k : Fin 6) : Cube.weight (w2Vert4 k) = 2 := by revert k; decide
theorem w2Idx4_w2Vert4_kw (k : Fin 6) : w2Idx4 (w2Vert4 k) = k := by revert k; decide
theorem w2Vert4_w2Idx4_kw (v : Vertex 4) (h : Cube.weight v = 2) :
    w2Vert4 (w2Idx4 v) = v := by revert v h; decide
theorem wt_ins_false_kw (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by revert m v; decide
theorem wt_ins_true_kw (i : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by revert i v; decide
theorem ins_false_lagW3_eq_miss2Vert_kw (m : Fin 5) (q : Fin 4) :
    (Fin.insertNth m false (lagW3 q) : Vertex 5) = miss2Vert m (m.succAbove q) := by
  revert m q; decide
theorem miss2Vert_comm_kw (a b : Fin 5) : miss2Vert a b = miss2Vert b a := by
  revert a b; decide
theorem miss2Vert_wt_kw (a b : Fin 5) (hab : a ≠ b) :
    Cube.weight (miss2Vert a b) = 3 := by revert a b hab; decide
theorem eq_top4V_of_wt4_kw (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide
theorem eq_bot4V_of_wt0_kw (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

-- Exact table of `starIdxC ic (miss2Vert (ic.succAbove q) ((ic.succAbove q).succAbove r))` for `ic ∈ {0, 2, 4}`:
private theorem starIdxC_ic0_m1 :
    (starIdxC 0 (miss2Vert 1 0), starIdxC 0 (miss2Vert 1 2),
     starIdxC 0 (miss2Vert 1 3), starIdxC 0 (miss2Vert 1 4)) =
    (some (Sum.inr 0), some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3)) := by decide
private theorem starIdxC_ic0_m2 :
    (starIdxC 0 (miss2Vert 2 0), starIdxC 0 (miss2Vert 2 1),
     starIdxC 0 (miss2Vert 2 3), starIdxC 0 (miss2Vert 2 4)) =
    (some (Sum.inr 1), some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1)) := by decide
private theorem starIdxC_ic0_m3 :
    (starIdxC 0 (miss2Vert 3 0), starIdxC 0 (miss2Vert 3 1),
     starIdxC 0 (miss2Vert 3 2), starIdxC 0 (miss2Vert 3 4)) =
    (some (Sum.inr 2), some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0)) := by decide
private theorem starIdxC_ic0_m4 :
    (starIdxC 0 (miss2Vert 4 0), starIdxC 0 (miss2Vert 4 1),
     starIdxC 0 (miss2Vert 4 2), starIdxC 0 (miss2Vert 4 3)) =
    (some (Sum.inr 3), some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0)) := by decide

private theorem starIdxC_ic2_m0 :
    (starIdxC 2 (miss2Vert 0 1), starIdxC 2 (miss2Vert 0 2),
     starIdxC 2 (miss2Vert 0 3), starIdxC 2 (miss2Vert 0 4)) =
    (some (Sum.inl 5), some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 3)) := by decide
private theorem starIdxC_ic2_m1 :
    (starIdxC 2 (miss2Vert 1 0), starIdxC 2 (miss2Vert 1 2),
     starIdxC 2 (miss2Vert 1 3), starIdxC 2 (miss2Vert 1 4)) =
    (some (Sum.inl 5), some (Sum.inr 1), some (Sum.inl 2), some (Sum.inl 1)) := by decide
private theorem starIdxC_ic2_m3 :
    (starIdxC 2 (miss2Vert 3 0), starIdxC 2 (miss2Vert 3 1),
     starIdxC 2 (miss2Vert 3 2), starIdxC 2 (miss2Vert 3 4)) =
    (some (Sum.inl 4), some (Sum.inl 2), some (Sum.inr 2), some (Sum.inl 0)) := by decide
private theorem starIdxC_ic2_m4 :
    (starIdxC 2 (miss2Vert 4 0), starIdxC 2 (miss2Vert 4 1),
     starIdxC 2 (miss2Vert 4 2), starIdxC 2 (miss2Vert 4 3)) =
    (some (Sum.inl 3), some (Sum.inl 1), some (Sum.inr 3), some (Sum.inl 0)) := by decide

private theorem starIdxC_ic4_m0 :
    (starIdxC 4 (miss2Vert 0 1), starIdxC 4 (miss2Vert 0 2),
     starIdxC 4 (miss2Vert 0 3), starIdxC 4 (miss2Vert 0 4)) =
    (some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3), some (Sum.inr 0)) := by decide
private theorem starIdxC_ic4_m1 :
    (starIdxC 4 (miss2Vert 1 0), starIdxC 4 (miss2Vert 1 2),
     starIdxC 4 (miss2Vert 1 3), starIdxC 4 (miss2Vert 1 4)) =
    (some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1), some (Sum.inr 1)) := by decide
private theorem starIdxC_ic4_m2 :
    (starIdxC 4 (miss2Vert 2 0), starIdxC 4 (miss2Vert 2 1),
     starIdxC 4 (miss2Vert 2 3), starIdxC 4 (miss2Vert 2 4)) =
    (some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0), some (Sum.inr 2)) := by decide
private theorem starIdxC_ic4_m3 :
    (starIdxC 4 (miss2Vert 3 0), starIdxC 4 (miss2Vert 3 1),
     starIdxC 4 (miss2Vert 3 2), starIdxC 4 (miss2Vert 3 4)) =
    (some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0), some (Sum.inr 3)) := by decide

-- Exact table of `faceW2 (starEtaC ic e t) j` for `ic ∈ {0, 2, 4}` and `j ≠ ic`:
theorem starIdxC_faceW2_ic0 :
    (fun k : Fin 6 ↦ starIdxC 0 (Fin.insertNth 1 true (w2Vert4 k))) =
      ![some (Sum.inl 0), some (Sum.inl 1), some (Sum.inl 2), some (Sum.inr 3), some (Sum.inr 2), some (Sum.inr 1)] ∧
    (fun k : Fin 6 ↦ starIdxC 0 (Fin.insertNth 2 true (w2Vert4 k))) =
      ![some (Sum.inl 0), some (Sum.inl 3), some (Sum.inl 4), some (Sum.inr 3), some (Sum.inr 2), some (Sum.inr 0)] ∧
    (fun k : Fin 6 ↦ starIdxC 0 (Fin.insertNth 3 true (w2Vert4 k))) =
      ![some (Sum.inl 1), some (Sum.inl 3), some (Sum.inl 5), some (Sum.inr 3), some (Sum.inr 1), some (Sum.inr 0)] ∧
    (fun k : Fin 6 ↦ starIdxC 0 (Fin.insertNth 4 true (w2Vert4 k))) =
      ![some (Sum.inl 2), some (Sum.inl 4), some (Sum.inl 5), some (Sum.inr 2), some (Sum.inr 1), some (Sum.inr 0)] := by
  decide

theorem starIdxC_faceW2_ic2 :
    (fun k : Fin 6 ↦ starIdxC 2 (Fin.insertNth 0 true (w2Vert4 k))) =
      ![some (Sum.inl 0), some (Sum.inr 3), some (Sum.inr 2), some (Sum.inl 1), some (Sum.inl 2), some (Sum.inr 1)] ∧
    (fun k : Fin 6 ↦ starIdxC 2 (Fin.insertNth 1 true (w2Vert4 k))) =
      ![some (Sum.inl 0), some (Sum.inr 3), some (Sum.inr 2), some (Sum.inl 3), some (Sum.inl 4), some (Sum.inr 0)] ∧
    (fun k : Fin 6 ↦ starIdxC 2 (Fin.insertNth 3 true (w2Vert4 k))) =
      ![some (Sum.inr 3), some (Sum.inl 1), some (Sum.inr 1), some (Sum.inl 3), some (Sum.inr 0), some (Sum.inl 5)] ∧
    (fun k : Fin 6 ↦ starIdxC 2 (Fin.insertNth 4 true (w2Vert4 k))) =
      ![some (Sum.inr 2), some (Sum.inl 2), some (Sum.inr 1), some (Sum.inl 4), some (Sum.inr 0), some (Sum.inl 5)] := by
  decide

theorem starIdxC_faceW2_ic4 :
    (fun k : Fin 6 ↦ starIdxC 4 (Fin.insertNth 0 true (w2Vert4 k))) =
      ![some (Sum.inr 3), some (Sum.inr 2), some (Sum.inl 0), some (Sum.inr 1), some (Sum.inl 1), some (Sum.inl 2)] ∧
    (fun k : Fin 6 ↦ starIdxC 4 (Fin.insertNth 1 true (w2Vert4 k))) =
      ![some (Sum.inr 3), some (Sum.inr 2), some (Sum.inl 0), some (Sum.inr 0), some (Sum.inl 3), some (Sum.inl 4)] ∧
    (fun k : Fin 6 ↦ starIdxC 4 (Fin.insertNth 2 true (w2Vert4 k))) =
      ![some (Sum.inr 3), some (Sum.inr 1), some (Sum.inl 1), some (Sum.inr 0), some (Sum.inl 3), some (Sum.inl 5)] ∧
    (fun k : Fin 6 ↦ starIdxC 4 (Fin.insertNth 3 true (w2Vert4 k))) =
      ![some (Sum.inr 2), some (Sum.inr 1), some (Sum.inl 2), some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 5)] := by
  decide

noncomputable section

open scoped Classical

variable {K : Type*} [Field K]

theorem starEtaC_w3 (ic : Fin 5) (e : Fin 6 → K) (t : Fin 4 → K)
    (w : Vertex 5) (hw : Cube.weight w ≠ 3) : starEtaC ic e t w = 0 := by
  unfold starEtaC; rw [starIdxC_none_of_wt_ne3 ic w hw]

theorem faceW2_starEtaC_self (ic : Fin 5) (e : Fin 6 → K) (t : Fin 4 → K) :
    faceW2 (starEtaC ic e t) ic = e := by
  funext k; unfold faceW2 starEtaC
  change (match starIdxC ic (nsVertC ic k) with | some (Sum.inl r) => e r | some (Sum.inr q) => t q | none => 0) = e k
  rw [starIdxC_nsVertC]

theorem star_face_Z_evalC {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    (c₁ c₂ : K) (e : Fin 6 → K) (t : Fin 4 → K) :
    (-topBForm c₁ c₂ (fun r ↦ starEtaC ic e t (miss2Vert ic (ic.succAbove r))) =
      -topBForm c₁ c₂ t) ∧
    (∀ q : Fin 4,
      -topBForm c₁ c₂ (fun r ↦ starEtaC ic e t (miss2Vert (ic.succAbove q) ((ic.succAbove q).succAbove r))) =
        eval e (starLPolyC ic c₁ c₂ q) * t q + eval e (starCPolyC ic c₁ c₂ q)) := by
  constructor
  · congr 1; congr 1; funext r
    rw [← stVertC_eq_miss2Vert]; unfold starEtaC; rw [starIdxC_stVertC]
  · intro q
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
      (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
    have hfin4 (ic' : Fin 5) (q' : Fin 4) (f : Fin 4 → Option (Sum (Fin 6) (Fin 4)))
        (hf : ∀ r : Fin 4, starIdxC ic' (miss2Vert (ic'.succAbove q') ((ic'.succAbove q').succAbove r)) = f r) :
        (fun r : Fin 4 ↦ starEtaC ic' e t (miss2Vert (ic'.succAbove q') ((ic'.succAbove q').succAbove r))) =
          fun r ↦ match f r with | some (Sum.inl k) => e k | some (Sum.inr p) => t p | none => 0 := by
      funext r; unfold starEtaC; rw [hf r]; cases f r with | none => rfl | some x => cases x <;> rfl
    rcases hic with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    · rw [hfin4 0 0 ![some (Sum.inr 0), some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC]; ring
    · rw [hfin4 0 1 ![some (Sum.inr 1), some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC]; ring
    · rw [hfin4 0 2 ![some (Sum.inr 2), some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC]; ring
    · rw [hfin4 0 3 ![some (Sum.inr 3), some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC]; ring
    · rw [hfin4 2 0 ![some (Sum.inl 5), some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 3)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
    · rw [hfin4 2 1 ![some (Sum.inl 5), some (Sum.inr 1), some (Sum.inl 2), some (Sum.inl 1)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
    · rw [hfin4 2 2 ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inr 2), some (Sum.inl 0)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
    · rw [hfin4 2 3 ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inr 3), some (Sum.inl 0)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (2 : Fin 5) ≠ 0 by decide]; ring
    · rw [hfin4 4 0 ![some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3), some (Sum.inr 0)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide]; ring
    · rw [hfin4 4 1 ![some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1), some (Sum.inr 1)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide]; ring
    · rw [hfin4 4 2 ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0), some (Sum.inr 2)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide]; ring
    · rw [hfin4 4 3 ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0), some (Sum.inr 3)] (by decide)]
      simp [topBForm, starLPolyC, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide]; ring

theorem starLPolyC_ne_zero {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ c₂ : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (q : Fin 4) :
    starLPolyC ic c₁ c₂ q ≠ 0 := by
  intro h0
  have hev (v : Fin 6 → K) : eval v (starLPolyC ic c₁ c₂ q) = 0 := by rw [h0, map_zero]
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
  rcases hic with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
  · have h5 := hev ![0, 0, 0, 0, 0, 1]; have h4 := hev ![0, 0, 0, 0, 1, 0]
    simp [starLPolyC] at h5 h4; exact hc.elim (fun h ↦ h h5) (fun h ↦ h h4)
  · have h5 := hev ![0, 0, 0, 0, 0, 1]; have h2 := hev ![0, 0, 1, 0, 0, 0]
    simp [starLPolyC] at h5 h2; exact hc.elim (fun h ↦ h h5) (fun h ↦ h h2)
  · have h4 := hev ![0, 0, 0, 0, 1, 0]; have h2 := hev ![0, 0, 1, 0, 0, 0]
    simp [starLPolyC] at h4 h2; exact hc.elim (fun h ↦ h h4) (fun h ↦ h h2)
  · have h3 := hev ![0, 0, 0, 1, 0, 0]; have h1 := hev ![0, 1, 0, 0, 0, 0]
    simp [starLPolyC] at h3 h1; exact hc.elim (fun h ↦ h h3) (fun h ↦ h h1)
  · have h5 := hev ![0, 0, 0, 0, 0, 1]; have h3 := hev ![0, 0, 0, 1, 0, 0]
    simp [starLPolyC] at h5 h3; exact hc.elim (fun h ↦ h h5) (fun h ↦ h h3)
  · have h5 := hev ![0, 0, 0, 0, 0, 1]; have h1 := hev ![0, 1, 0, 0, 0, 0]
    simp [starLPolyC] at h5 h1; exact hc.elim (fun h ↦ h h5) (fun h ↦ h h1)
  · have h0' := hev ![1, 0, 0, 0, 0, 0]; have h4 := hev ![0, 0, 0, 0, 1, 0]
    simp [starLPolyC] at h0' h4; exact hc.elim (fun h ↦ h h0') (fun h ↦ h h4)
  · have h0' := hev ![1, 0, 0, 0, 0, 0]; have h3 := hev ![0, 0, 0, 1, 0, 0]
    simp [starLPolyC] at h0' h3; exact hc.elim (fun h ↦ h h0') (fun h ↦ h h3)
  · have h3 := hev ![0, 0, 0, 1, 0, 0]; have h4 := hev ![0, 0, 0, 0, 1, 0]
    simp [starLPolyC] at h3 h4; exact hc.elim (fun h ↦ h h3) (fun h ↦ h h4)
  · have h1 := hev ![0, 1, 0, 0, 0, 0]; have h2 := hev ![0, 0, 1, 0, 0, 0]
    simp [starLPolyC] at h1 h2; exact hc.elim (fun h ↦ h h1) (fun h ↦ h h2)
  · have h0' := hev ![1, 0, 0, 0, 0, 0]; have h2 := hev ![0, 0, 1, 0, 0, 0]
    simp [starLPolyC] at h0' h2; exact hc.elim (fun h ↦ h h0') (fun h ↦ h h2)
  · have h0' := hev ![1, 0, 0, 0, 0, 0]; have h1 := hev ![0, 1, 0, 0, 0, 0]
    simp [starLPolyC] at h0' h1; exact hc.elim (fun h ↦ h h0') (fun h ↦ h h1)

theorem eval_topBFormPoly (c₁ c₂ : K) (t : Fin 4 → K) :
    eval t (topBFormPoly c₁ c₂) = topBForm c₁ c₂ t := by
  unfold topBFormPoly topBForm; simp; ring

theorem nullPlane_update_self (c₁ c₂ : K) (q : Fin 4) (t : Fin 4 → K) (s : K)
    (ht : nullPlane c₁ c₂ q t) : nullPlane c₁ c₂ q (update t q s) := by
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
  rcases hq with rfl | rfl | rfl | rfl <;>
    simpa [nullPlane, update] using ht

theorem topBForm_update_eq_of_nullPlane (c₁ c₂ : K) (q : Fin 4) (t : Fin 4 → K) (s : K)
    (ht : nullPlane c₁ c₂ q t) :
    topBForm c₁ c₂ (update t q s) = topBForm c₁ c₂ t := by
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
  rcases hq with rfl | rfl | rfl | rfl
  · simp only [topBForm, update_self, update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      update_of_ne (by decide : (2 : Fin 4) ≠ 0), update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    dsimp only [nullPlane] at ht
    linear_combination (s - t 0) * ht
  · simp only [topBForm, update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      update_of_ne (by decide : (2 : Fin 4) ≠ 1), update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    dsimp only [nullPlane] at ht
    linear_combination (s - t 1) * ht
  · simp only [topBForm, update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 2),
      update_of_ne (by decide : (1 : Fin 4) ≠ 2), update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
    dsimp only [nullPlane] at ht
    linear_combination (s - t 2) * ht
  · simp only [topBForm, update_self, update_of_ne (by decide : (0 : Fin 4) ≠ 3),
      update_of_ne (by decide : (1 : Fin 4) ≠ 3), update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
    dsimp only [nullPlane] at ht
    linear_combination (s - t 3) * ht

theorem nullPlane_add (c₁ c₂ : K) (q : Fin 4) (t₁ t₂ : Fin 4 → K)
    (h1 : nullPlane c₁ c₂ q t₁) (h2 : nullPlane c₁ c₂ q t₂) :
    nullPlane c₁ c₂ q (fun i ↦ t₁ i + t₂ i) := by
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
  rcases hq with rfl | rfl | rfl | rfl <;> (dsimp only [nullPlane] at h1 h2 ⊢; linear_combination h1 + h2)

theorem nullPlane_const (c₁ c₂ u : K) (q : Fin 4) :
    nullPlane c₁ c₂ q (fun _ ↦ u) := by
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
    (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
  rcases hq with rfl | rfl | rfl | rfl <;> (dsimp only [nullPlane]; ring)

theorem topBForm_add_of_all_nullPlane (c₁ c₂ : K) (t₀ t : Fin 4 → K)
    (h0 : ∀ q : Fin 4, nullPlane c₁ c₂ q t₀) (ht0 : topBForm c₁ c₂ t₀ = 0) :
    topBForm c₁ c₂ (fun i ↦ t i + t₀ i) = topBForm c₁ c₂ t := by
  have hq0 := h0 0; have hq1 := h0 1; have hq2 := h0 2; have hq3 := h0 3
  dsimp only [nullPlane] at hq0 hq1 hq2 hq3
  unfold topBForm at ht0 ⊢
  linear_combination ht0 + t 0 * hq0 + t 1 * hq1 + t 2 * hq2 + t 3 * hq3

theorem eval_eval₂_C_kw {σ τ : Type*} (g : σ → MvPolynomial τ K)
    (u : τ → K) (F : MvPolynomial σ K) :
    eval u (eval₂ C g F) = eval (fun i ↦ eval u (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p i ih => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]

theorem eval_eval₂_poly_kw {σ : Type*} (g : σ → Polynomial K)
    (t : K) (F : MvPolynomial σ K) :
    (eval₂ Polynomial.C g F).eval t = eval (fun i ↦ (g i).eval t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i ih => simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]

theorem degreeOf_shift_le_kw {σ : Type*} [DecidableEq σ] (base : σ → K)
    (P : MvPolynomial σ K) (v : σ) :
    (shiftPolyBT base P).degreeOf v ≤ P.degreeOf v := by
  unfold shiftPolyBT
  conv_lhs => rw [P.as_sum, eval₂_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le v _ _).trans ?_
  have hterm : ∀ u ∈ s.support, ((X u + C (base u) : MvPolynomial σ K) ^ s u).degreeOf v ≤
      if u = v then s v else 0 := fun u _ ↦ by
    refine (degreeOf_pow_le v _ _).trans ?_
    have h1 : (X u + C (base u) : MvPolynomial σ K).degreeOf v ≤ if u = v then 1 else 0 := by
      refine (degreeOf_add_le v _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
      rw [degreeOf_X]; by_cases h : u = v <;> simp [h, Ne.symm]
    calc s u * (X u + C (base u) : MvPolynomial σ K).degreeOf v
        ≤ s u * (if u = v then 1 else 0) := Nat.mul_le_mul_left _ h1
      _ = if u = v then s v else 0 := by by_cases h : u = v <;> simp [h]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with hv
  · exact monomial_le_degreeOf v hs
  · exact Nat.zero_le _

theorem pderiv_shift_kw {σ : Type*} [DecidableEq σ] (base : σ → K)
    (v : σ) (G : MvPolynomial σ K) :
    pderiv v (shiftPolyBT base G) = shiftPolyBT base (pderiv v G) := by
  unfold shiftPolyBT
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p u ih =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, map_add,
      pderiv_X, pderiv_C, add_zero, eval₂_add]
    rw [ih]; by_cases huv : u = v
    · subst huv; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne huv]

theorem eval_shift_kw {σ : Type*} [DecidableEq σ] (base : σ → K)
    (x : σ → K) (G : MvPolynomial σ K) :
    eval x (shiftPolyBT base G) = eval (fun u ↦ x u + base u) G := by
  unfold shiftPolyBT
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p u ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]

theorem eval_update_linear_kw {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K} {v : σ}
    (hdeg : P.degreeOf v ≤ 1) (x : σ → K) (t : K) :
    eval (update x v t) P = t * eval x (pderiv v P) + eval (update x v 0) P :=
  eval_update_of_degreeOf_le_one hdeg x t

theorem eval_eq_of_degreeOf_eq_zero_kw {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K}
    {v : σ} (hdeg : P.degreeOf v = 0) (x y : σ → K) (hxy : ∀ u : σ, u ≠ v → x u = y u) :
    eval x P = eval y P := by
  conv_lhs => rw [P.as_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval_monomial, eval_monomial]; congr 1
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  have huv : u ≠ v := by
    intro h; subst h
    have hle := monomial_le_degreeOf u hd
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu); omega
  dsimp only; rw [hxy u huv]

/-- If `W_B, W_R` are supported on weight `{2, 3}`, homogeneous of weighted degrees `k_B, k_R`,
satisfy the 5-face cross equation along all weight-3 perturbations `η`, and have `W_R / W_B`
independent of `y` (`W_B(e, y) W_R(e, y') = W_B(e, y') W_R(e, y)`), then `∃ c, W_R = C c * W_B`
(and hence `W_R = 0` whenever `k_R ≠ k_B`)! -/
theorem wPart_eq_C_mul_of_ratio_indep_y [Infinite K]
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {k_B k_R : ℕ} {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ne : W_B ≠ 0)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = k_B)
    (hWR_supp : ∀ d ∈ W_R.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = k_R)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R)
    (hindep_y : ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R) :
    (k_R ≠ k_B → W_R = 0) ∧ (k_R = k_B → ∃ c : K, W_R = C c * W_B) := by
  -- Pick a point `(e₀, y₀)` with `eval (vec23 e₀ y₀) W_B ≠ 0`:
  have hex_ey : ∃ (e₀ : Fin 6 → K) (y₀ : Fin 4 → K), eval (vec23 e₀ y₀) W_B ≠ 0 := by
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hWB_ne
    refine ⟨fun k ↦ x (w2Vert4 k), fun q ↦ x (lagW3 q), ?_⟩
    convert hx using 1
    rw [W_B.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    dsimp only; congr 1; unfold vec23
    rcases (hWB_supp d hd).1 v hv with h2 | h3
    · rw [ite_eq_left h2]; dsimp only; rw [w2Vert4_w2Idx4_kw v h2]
    · rw [ite_eq_right (by omega : Cube.weight v ≠ 2), ite_eq_left h3]; dsimp only; rw [lagW3_lagW3Idx_kw v h3]
  obtain ⟨e₀, y₀, hy0_ne⟩ := hex_ey
  -- Define `b(e) := W_B(e, y₀)` (`b ≠ 0`) and `r(e) := W_R(e, y₀)` in `MvPolynomial (Fin 6) K`!
  let subY0 : Vertex 4 → MvPolynomial (Fin 6) K := fun v ↦
    if Cube.weight v = 2 then X (w2Idx4 v)
    else if Cube.weight v = 3 then C (y₀ (lagW3Idx v))
    else 0
  let b : MvPolynomial (Fin 6) K := eval₂ C subY0 W_B
  let r : MvPolynomial (Fin 6) K := eval₂ C subY0 W_R
  have hev_b (e : Fin 6 → K) : eval e b = eval (vec23 e y₀) W_B := by
    dsimp only [b]; rw [eval_eval₂_C_kw]
    congr 2; funext v; dsimp only [subY0, vec23]; split_ifs <;> simp
  have hev_r (e : Fin 6 → K) : eval e r = eval (vec23 e y₀) W_R := by
    dsimp only [r]; rw [eval_eval₂_C_kw]
    congr 2; funext v; dsimp only [subY0, vec23]; split_ifs <;> simp
  have hb_ne : b ≠ 0 := fun h0 ↦ hy0_ne (by rw [← hev_b, h0, map_zero])
  -- Show `eval (faceW2 η 2) b * eval (faceW2 η j) r = eval (faceW2 η j) b * eval (faceW2 η 2) r` for all `η, j`!
  -- First show `eval (vec23 (faceW2 η i) (ζ^{(i)})) W_B ≠ 0` generically in `η = starEtaC 2 e t`!
  let lift10 (j : Fin 5) (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 10) K :=
    eval₂ C (fun v ↦
      if Cube.weight v = 2 then
        match starIdxC 2 (Fin.insertNth j true v) with
        | some (Sum.inl k) => X (Fin.castAdd 4 k)
        | some (Sum.inr q) => X (Fin.natAdd 6 q)
        | none => 0
      else if Cube.weight v = 3 then
        let m := j.succAbove (lagW3Idx v)
        let ym : Fin 4 → MvPolynomial (Fin 10) K := fun q ↦
          match starIdxC 2 (miss2Vert m (m.succAbove q)) with
          | some (Sum.inl k) => X (Fin.castAdd 4 k)
          | some (Sum.inr q') => X (Fin.natAdd 6 q')
          | none => 0
        C (-s⁻¹) * (C c₁ * (ym 0 * ym 1 + ym 2 * ym 3) + C c₂ * (ym 0 * ym 2 + ym 1 * ym 3) -
          C (c₁ + c₂) * (ym 0 * ym 3 + ym 1 * ym 2))
      else 0) F
  have hev_lift10 (j : Fin 5) (F : MvPolynomial (Vertex 4) K) (e : Fin 6 → K) (t : Fin 4 → K) :
      eval (Fin.append e t) (lift10 j F) =
        eval (vec23 (faceW2 (starEtaC 2 e t) j)
          (fun q ↦ -topBForm c₁ c₂ (fun r ↦ starEtaC 2 e t (miss2Vert (j.succAbove q) ((j.succAbove q).succAbove r))) / s)) F := by
    dsimp only [lift10]; rw [eval_eval₂_C_kw]
    congr 2; funext v; unfold vec23
    by_cases h2 : Cube.weight v = 2
    · rw [ite_eq_left h2, ite_eq_left h2]
      unfold faceW2 starEtaC; rw [w2Vert4_w2Idx4_kw v h2]
      cases starIdxC 2 (Fin.insertNth j true v) with
      | none => simp
      | some x => cases x with
        | inl k => simp [Fin.append_left]
        | inr q => simp [Fin.append_right]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : Cube.weight v = 3
      · rw [ite_eq_left h3, ite_eq_left h3]
        simp only [map_mul, map_sub, map_add, eval_C]
        have harg (q : Fin 4) :
            eval (Fin.append e t) (match starIdxC 2 (miss2Vert (j.succAbove (lagW3Idx v)) ((j.succAbove (lagW3Idx v)).succAbove q)) with
              | some (Sum.inl k) => X (Fin.castAdd 4 k)
              | some (Sum.inr q') => X (Fin.natAdd 6 q')
              | none => (0 : MvPolynomial (Fin 10) K)) =
            starEtaC 2 e t (miss2Vert (j.succAbove (lagW3Idx v)) ((j.succAbove (lagW3Idx v)).succAbove q)) := by
          unfold starEtaC
          cases starIdxC 2 (miss2Vert (j.succAbove (lagW3Idx v)) ((j.succAbove (lagW3Idx v)).succAbove q)) with
          | none => simp
          | some x => cases x with
            | inl k => simp [Fin.append_left]
            | inr q' => simp [Fin.append_right]
        simp_rw [harg]; unfold topBForm; field_simp [hs]; ring
      · rw [ite_eq_right h3, ite_eq_right h3, map_zero]
  have hlift_ne_024 (j : Fin 5) (hj : j = 0 ∨ j = 2 ∨ j = 4) : lift10 j W_B ≠ 0 := by
    intro h0
    -- Pick `e'` with `eval e' (b * ∏ q, starLPolyC j c₁ c₂ q) ≠ 0`!
    let prodL : MvPolynomial (Fin 6) K := ∏ q : Fin 4, starLPolyC j c₁ c₂ q
    have hprodL_ne : prodL ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q _ ↦ starLPolyC_ne_zero hj hc q
    obtain ⟨e', he'⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hb_ne hprodL_ne)
    rw [map_mul, map_prod] at he'
    have hb_e' : eval (vec23 e' y₀) W_B ≠ 0 := by rw [← hev_b]; exact left_ne_zero_of_mul he'
    have hL_e' (q : Fin 4) : eval e' (starLPolyC j c₁ c₂ q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he') q (Finset.mem_univ _)
    let t' : Fin 4 → K := fun q ↦ (s * y₀ q - eval e' (starCPolyC j c₁ c₂ q)) / eval e' (starLPolyC j c₁ c₂ q)
    let η := starEtaC j e' t'
    have hη_eq : η = starEtaC 2 (faceW2 η 2) (fun q ↦ η (stVertC 2 q)) := by
      funext w; unfold starEtaC
      cases hidx : starIdxC 2 w with
      | none =>
        have hnw3 : Cube.weight w ≠ 3 := by
          by_contra h3
          have hex : ∃ x, starIdxC 2 w = some x :=
            (show ∀ w' : Vertex 5, Cube.weight w' = 3 → ∃ x, starIdxC 2 w' = some x by decide) w h3
          obtain ⟨x, hx⟩ := hex; rw [hidx] at hx; cases hx
        exact starEtaC_w3 j e' t' w hnw3
      | some x => cases x with
        | inl k =>
          have hwk : w = nsVertC 2 k :=
            (show ∀ w' : Vertex 5, ∀ k' : Fin 6, starIdxC 2 w' = some (Sum.inl k') → w' = nsVertC 2 k' by decide) w k hidx
          rw [hwk]; rfl
        | inr q =>
          have hwq : w = stVertC 2 q :=
            (show ∀ w' : Vertex 5, ∀ q' : Fin 4, starIdxC 2 w' = some (Sum.inr q') → w' = stVertC 2 q' by decide) w q hidx
          rw [hwq]
    have hev0 := congrArg (eval (Fin.append (faceW2 η 2) (fun q ↦ η (stVertC 2 q)))) h0
    rw [map_zero, hev_lift10, ← hη_eq] at hev0
    have hf2 : faceW2 η j = e' := faceW2_starEtaC_self j e' t'
    have hz : (fun q : Fin 4 ↦ -topBForm c₁ c₂ (fun r ↦ η (miss2Vert (j.succAbove q) ((j.succAbove q).succAbove r))) / s) = y₀ := by
      funext q
      rw [(star_face_Z_evalC hj c₁ c₂ e' t').2 q]
      dsimp only [t']
      rw [mul_div_cancel₀ _ (hL_e' q)]; field_simp [hs]; ring
    rw [hf2, hz] at hev0
    exact hb_e' hev0
  -- Hence for `i, j ∈ {0, 2, 4}`, `b(faceW2 η i) * r(faceW2 η j) = b(faceW2 η j) * r(faceW2 η i)` for all `η = starEtaC ic e t`!
  have hbr_cross (ic j : Fin 5) (hic : ic = 0 ∨ ic = 2 ∨ ic = 4) (hj : j = 0 ∨ j = 2 ∨ j = 4)
      (e : Fin 6 → K) (t : Fin 4 → K) :
      eval (faceW2 (starEtaC ic e t) ic) b * eval (faceW2 (starEtaC ic e t) j) r =
        eval (faceW2 (starEtaC ic e t) j) b * eval (faceW2 (starEtaC ic e t) ic) r := by
    let P10 : MvPolynomial (Fin 10) K :=
      eval₂ C (fun k ↦ match starIdxC 2 (Fin.insertNth ic true (w2Vert4 k)) with
        | some (Sum.inl a) => X (Fin.castAdd 4 a) | some (Sum.inr a) => X (Fin.natAdd 6 a) | none => 0) b *
      eval₂ C (fun k ↦ match starIdxC 2 (Fin.insertNth j true (w2Vert4 k)) with
        | some (Sum.inl a) => X (Fin.castAdd 4 a) | some (Sum.inr a) => X (Fin.natAdd 6 a) | none => 0) r -
      eval₂ C (fun k ↦ match starIdxC 2 (Fin.insertNth j true (w2Vert4 k)) with
        | some (Sum.inl a) => X (Fin.castAdd 4 a) | some (Sum.inr a) => X (Fin.natAdd 6 a) | none => 0) b *
      eval₂ C (fun k ↦ match starIdxC 2 (Fin.insertNth ic true (w2Vert4 k)) with
        | some (Sum.inl a) => X (Fin.castAdd 4 a) | some (Sum.inr a) => X (Fin.natAdd 6 a) | none => 0) r
    have hP10_eval (e' : Fin 6 → K) (t' : Fin 4 → K) :
        eval (Fin.append e' t') P10 =
          eval (faceW2 (starEtaC 2 e' t') ic) b * eval (faceW2 (starEtaC 2 e' t') j) r -
          eval (faceW2 (starEtaC 2 e' t') j) b * eval (faceW2 (starEtaC 2 e' t') ic) r := by
      dsimp only [P10]; simp only [map_sub, map_mul, eval_eval₂_C_kw]
      have hf (m : Fin 5) : (fun k : Fin 6 ↦ eval (Fin.append e' t')
          (match starIdxC 2 (Fin.insertNth m true (w2Vert4 k)) with
            | some (Sum.inl a) => X (Fin.castAdd 4 a) | some (Sum.inr a) => X (Fin.natAdd 6 a) | none => (0 : MvPolynomial (Fin 10) K))) =
          faceW2 (starEtaC 2 e' t') m := by
        funext k; unfold faceW2 starEtaC
        cases starIdxC 2 (Fin.insertNth m true (w2Vert4 k)) with
        | none => simp
        | some x => cases x with
          | inl a => simp [Fin.append_left]
          | inr a => simp [Fin.append_right]
      rw [hf ic, hf j]
    have hP10_zero : P10 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero (hlift_ne_024 ic hic) (hlift_ne_024 j hj)) fun u hu ↦ ?_
      let e' : Fin 6 → K := fun k ↦ u (Fin.castAdd 4 k)
      let t' : Fin 4 → K := fun q ↦ u (Fin.natAdd 6 q)
      have hu_eq : u = Fin.append e' t' := by
        funext a; refine Fin.addCases (m := 6) (n := 4) (fun k ↦ ?_) (fun q ↦ ?_) a
        · simp [e', Fin.append_left]
        · simp [t', Fin.append_right]
      rw [hu_eq] at hu ⊢
      rw [map_mul, hev_lift10, hev_lift10] at hu
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ starEtaC 2 e' t' (miss2Vert m (m.succAbove q))) / s
      have hBi : eval (vec23 (faceW2 (starEtaC 2 e' t') ic) (fun q ↦ ζ (ic.succAbove q))) W_B ≠ 0 := left_ne_zero_of_mul hu
      have hBj : eval (vec23 (faceW2 (starEtaC 2 e' t') j) (fun q ↦ ζ (j.succAbove q))) W_B ≠ 0 := right_ne_zero_of_mul hu
      have hcr :
          eval (vec23 (faceW2 (starEtaC 2 e' t') ic) (fun q ↦ ζ (ic.succAbove q))) W_B *
            eval (vec23 (faceW2 (starEtaC 2 e' t') j) (fun q ↦ ζ (j.succAbove q))) W_R =
          eval (vec23 (faceW2 (starEtaC 2 e' t') j) (fun q ↦ ζ (j.succAbove q))) W_B *
            eval (vec23 (faceW2 (starEtaC 2 e' t') ic) (fun q ↦ ζ (ic.succAbove q))) W_R :=
        hcross (starEtaC 2 e' t') (starEtaC_w3 2 e' t') ic j
      have hi1 := hindep_y (faceW2 (starEtaC 2 e' t') ic) (fun q ↦ ζ (ic.succAbove q)) y₀
      have hj1 := hindep_y (faceW2 (starEtaC 2 e' t') j) (fun q ↦ ζ (j.succAbove q)) y₀
      rw [hP10_eval, hev_b, hev_b, hev_r, hev_r]
      have hprod :
          eval (vec23 (faceW2 (starEtaC 2 e' t') ic) (fun q ↦ ζ (ic.succAbove q))) W_B *
            eval (vec23 (faceW2 (starEtaC 2 e' t') j) (fun q ↦ ζ (j.succAbove q))) W_B *
            (eval (vec23 (faceW2 (starEtaC 2 e' t') ic) y₀) W_B * eval (vec23 (faceW2 (starEtaC 2 e' t') j) y₀) W_R -
             eval (vec23 (faceW2 (starEtaC 2 e' t') j) y₀) W_B * eval (vec23 (faceW2 (starEtaC 2 e' t') ic) y₀) W_R) = 0 := by
        linear_combination
          eval (vec23 (faceW2 (starEtaC 2 e' t') ic) (fun q ↦ ζ (ic.succAbove q))) W_B * eval (vec23 (faceW2 (starEtaC 2 e' t') ic) y₀) W_B * hj1 -
          eval (vec23 (faceW2 (starEtaC 2 e' t') j) (fun q ↦ ζ (j.succAbove q))) W_B * eval (vec23 (faceW2 (starEtaC 2 e' t') j) y₀) W_B * hi1 +
          eval (vec23 (faceW2 (starEtaC 2 e' t') ic) y₀) W_B * eval (vec23 (faceW2 (starEtaC 2 e' t') j) y₀) W_B * hcr
      exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hBi hBj)
    let η := starEtaC ic e t
    have hη_eq : η = starEtaC 2 (faceW2 η 2) (fun q ↦ η (stVertC 2 q)) := by
      funext w; unfold starEtaC
      cases hidx : starIdxC 2 w with
      | none =>
        have hnw3 : Cube.weight w ≠ 3 := by
          by_contra h3
          have hex : ∃ x, starIdxC 2 w = some x :=
            (show ∀ w' : Vertex 5, Cube.weight w' = 3 → ∃ x, starIdxC 2 w' = some x by decide) w h3
          obtain ⟨x, hx⟩ := hex; rw [hidx] at hx; cases hx
        exact starEtaC_w3 ic e t w hnw3
      | some x => cases x with
        | inl k =>
          have hwk : w = nsVertC 2 k :=
            (show ∀ w' : Vertex 5, ∀ k' : Fin 6, starIdxC 2 w' = some (Sum.inl k') → w' = nsVertC 2 k' by decide) w k hidx
          rw [hwk]; rfl
        | inr q =>
          have hwq : w = stVertC 2 q :=
            (show ∀ w' : Vertex 5, ∀ q' : Fin 4, starIdxC 2 w' = some (Sum.inr q') → w' = stVertC 2 q' by decide) w q hidx
          rw [hwq]
    have hev := congrArg (eval (Fin.append (faceW2 η 2) (fun q ↦ η (stVertC 2 q)))) hP10_zero
    rw [map_zero, hP10_eval, ← hη_eq] at hev
    exact sub_eq_zero.mp hev
  -- Now kill dependence of `r / b` on `{3, 4, 5}` (via `ic = 2, j = 0`), `{1, 2, 5}` (via `ic = 0, j = 2`),
  -- and `{0, 1, 3}` (via `ic = 0, j = 4`) — union = ALL 6 coordinates!
  have hindep_coord (k : Fin 6) : ∀ e : Fin 6 → K, ∀ v : K,
      eval e b * eval (update e k v) r = eval (update e k v) b * eval e r := by
    -- Pick `(ic, j)` such that `e k` does NOT appear in `faceW2 (starEtaC ic e t) j`!
    have hex_ij : ∃ (ic j : Fin 5), (ic = 0 ∨ ic = 2 ∨ ic = 4) ∧ (j = 0 ∨ j = 2 ∨ j = 4) ∧
        ∀ m : Fin 6, starIdxC ic (Fin.insertNth j true (w2Vert4 m)) ≠ some (Sum.inl k) := by
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
        (show ∀ k' : Fin 6, k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 ∨ k' = 4 ∨ k' = 5 by decide) k
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, 4, Or.inl rfl, Or.inr (Or.inr rfl), by decide⟩
      · exact ⟨0, 4, Or.inl rfl, Or.inr (Or.inr rfl), by decide⟩
      · exact ⟨0, 2, Or.inl rfl, Or.inr (Or.inl rfl), by decide⟩
      · exact ⟨2, 0, Or.inr (Or.inl rfl), Or.inl rfl, by decide⟩
      · exact ⟨2, 0, Or.inr (Or.inl rfl), Or.inl rfl, by decide⟩
      · exact ⟨2, 0, Or.inr (Or.inl rfl), Or.inl rfl, by decide⟩
    obtain ⟨ic, j, hic, hj, hmiss⟩ := hex_ij
    -- Also show `faceW2 (starEtaC ic e t) j` is surjective onto `K⁶`? We just need `∃ t, eval (faceW2 (starEtaC ic e t) j) b ≠ 0`
    -- for generic `e`, which is `eval (faceW2 (starEtaC ic e t) j) b` as a nonzero poly in `(e, t)`!
    -- Even better: work in `MvPolynomial (Fin 7) K` (`(e, v)`), or simply pick `(e, v)` on the open set where `∃ t, b(faceW2 (starEtaC ic e t) j) ≠ 0`!
    let bjPoly : MvPolynomial (Fin 10) K :=
      eval₂ C (fun m ↦ match starIdxC ic (Fin.insertNth j true (w2Vert4 m)) with
        | some (Sum.inl a) => X (Fin.castAdd 4 a) | some (Sum.inr a) => X (Fin.natAdd 6 a) | none => 0) b
    have hbj_eval (e' : Fin 6 → K) (t' : Fin 4 → K) :
        eval (Fin.append e' t') bjPoly = eval (faceW2 (starEtaC ic e' t') j) b := by
      dsimp only [bjPoly]; rw [eval_eval₂_C_kw]
      congr 2; funext m; unfold faceW2 starEtaC
      cases starIdxC ic (Fin.insertNth j true (w2Vert4 m)) with
      | none => simp
      | some x => cases x with
        | inl a => simp [Fin.append_left]
        | inr a => simp [Fin.append_right]
    have hbj_ne : bjPoly ≠ 0 := by
      intro h0
      obtain ⟨e', he'⟩ := CubeType.exists_eval_ne_zero_iff.mpr hb_ne
      let η := starEtaC j e' 0
      have hη_eq : η = starEtaC ic (faceW2 η ic) (fun q ↦ η (stVertC ic q)) := by
        funext w; unfold starEtaC
        cases hidx : starIdxC ic w with
        | none =>
          have hnw3 : Cube.weight w ≠ 3 := by
            by_contra h3
            have hex : ∃ x, starIdxC ic w = some x :=
              (show ∀ ic' : Fin 5, ∀ w' : Vertex 5, Cube.weight w' = 3 → ∃ x, starIdxC ic' w' = some x by decide) ic w h3
            obtain ⟨x, hx⟩ := hex; rw [hidx] at hx; cases hx
          exact starEtaC_w3 j e' 0 w hnw3
        | some x => cases x with
          | inl a =>
            have hwa : w = nsVertC ic a :=
              (show ∀ ic' : Fin 5, ∀ w' : Vertex 5, ∀ a' : Fin 6, starIdxC ic' w' = some (Sum.inl a') → w' = nsVertC ic' a' by decide) ic w a hidx
            rw [hwa]; rfl
          | inr q =>
            have hwq : w = stVertC ic q :=
              (show ∀ ic' : Fin 5, ∀ w' : Vertex 5, ∀ q' : Fin 4, starIdxC ic' w' = some (Sum.inr q') → w' = stVertC ic' q' by decide) ic w q hidx
            rw [hwq]
      have hev := congrArg (eval (Fin.append (faceW2 η ic) (fun q ↦ η (stVertC ic q)))) h0
      rw [map_zero, hbj_eval, ← hη_eq, faceW2_starEtaC_self] at hev
      exact he' hev
    -- Work in `Fin 11` = `(e : Fin 6, t : Fin 4, v : K)` so `bjPoly` lifted to `Fin 11` is nonzero!
    let P11 : MvPolynomial (Fin 11) K :=
      eval₂ C (fun a : Fin 6 ↦ X a.castSucc.castSucc.castSucc.castSucc.castSucc) b *
      eval₂ C (fun a : Fin 6 ↦ if a = k then X 10 else X a.castSucc.castSucc.castSucc.castSucc.castSucc) r -
      eval₂ C (fun a : Fin 6 ↦ if a = k then X 10 else X a.castSucc.castSucc.castSucc.castSucc.castSucc) b *
      eval₂ C (fun a : Fin 6 ↦ X a.castSucc.castSucc.castSucc.castSucc.castSucc) r
    have hP11_eval (e : Fin 6 → K) (t : Fin 4 → K) (v : K) :
        eval (Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v) P11 =
          eval e b * eval (update e k v) r - eval (update e k v) b * eval e r := by
      dsimp only [P11]; simp only [map_sub, map_mul, eval_eval₂_C_kw]
      have h1 : (fun a : Fin 6 ↦ eval (Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v)
          (X a.castSucc.castSucc.castSucc.castSucc.castSucc : MvPolynomial (Fin 11) K)) = e := by
        funext a; rw [eval_X]
        change Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v (Fin.castSucc (Fin.castAdd 4 a)) = e a
        rw [Fin.snoc_castSucc, Fin.append_left]
      have h2 : (fun a : Fin 6 ↦ eval (Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v)
          (if a = k then (X 10 : MvPolynomial (Fin 11) K) else X a.castSucc.castSucc.castSucc.castSucc.castSucc)) = update e k v := by
        funext a; by_cases ha : a = k
        · subst ha; rw [ite_eq_left rfl, update_self, eval_X]
          change Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v (Fin.last 10) = v
          rw [Fin.snoc_last]
        · rw [ite_eq_right ha, update_of_ne ha, eval_X]
          change Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v (Fin.castSucc (Fin.castAdd 4 a)) = e a
          rw [Fin.snoc_castSucc, Fin.append_left]
      rw [h1, h2]
    have hP11_zero : P11 = 0 := by
      have hbj11_ne : rename (Fin.castSucc : Fin 10 → Fin 11) bjPoly ≠ 0 :=
        fun h0 ↦ hbj_ne (MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective 10) (h0.trans (map_zero _).symm))
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hbj11_ne fun u hu ↦ ?_
      let e : Fin 6 → K := fun a ↦ u (Fin.castSucc (Fin.castAdd 4 a))
      let t : Fin 4 → K := fun q ↦ u (Fin.castSucc (Fin.natAdd 6 q))
      let v : K := u 10
      have hu_eq : u = Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v := by
        funext i; refine Fin.lastCases ?_ (fun j' ↦ ?_) i
        · simp [v]; rfl
        · rw [Fin.snoc_castSucc]; refine Fin.addCases (m := 6) (n := 4) (fun a ↦ ?_) (fun q ↦ ?_) j'
          · simp [e, Fin.append_left]
          · simp [t, Fin.append_right]
      rw [hu_eq] at hu ⊢
      rw [eval_rename] at hu
      have hcomp : Fin.snoc (α := fun _ ↦ K) (Fin.append e t) v ∘ Fin.castSucc = Fin.append e t := by
        funext i; simp [Fin.snoc_castSucc]
      rw [hcomp, hbj_eval] at hu
      rw [hP11_eval]
      have h1 := hbr_cross ic j hic hj e t
      have h2 := hbr_cross ic j hic hj (update e k v) t
      rw [faceW2_starEtaC_self] at h1 h2
      have hsame_j : faceW2 (starEtaC ic (update e k v) t) j = faceW2 (starEtaC ic e t) j := by
        funext m; unfold faceW2 starEtaC
        have hm := hmiss m
        cases hidx : starIdxC ic (Fin.insertNth j true (w2Vert4 m)) with
        | none => rfl
        | some x => cases x with
          | inl a =>
            have hak : a ≠ k := fun ha ↦ hm (by rw [hidx, ha])
            exact update_of_ne hak v e
          | inr q => rfl
      rw [hsame_j] at h2
      have hprod : eval (faceW2 (starEtaC ic e t) j) b *
          (eval e b * eval (update e k v) r - eval (update e k v) b * eval e r) = 0 := by
        linear_combination eval (update e k v) b * h1 - eval e b * h2
      exact (mul_eq_zero.mp hprod).resolve_left hu
    intro e v
    have hev := congrArg (eval (Fin.snoc (α := fun _ ↦ K) (Fin.append e (0 : Fin 4 → K)) v)) hP11_zero
    rw [hP11_eval, map_zero] at hev
    exact sub_eq_zero.mp hev
  -- Telescope all 6 coordinates from `e₀` to arbitrary `e`!
  set c : K := eval e₀ r / eval e₀ b
  have hb_e0 : eval e₀ b ≠ 0 := by rw [hev_b]; exact hy0_ne
  -- Show `r = C c * b`!
  have hr_eq : r = C c * b := by
    let step (m : ℕ) (e : Fin 6 → K) : Fin 6 → K := fun i ↦ if i.val < m then e i else e₀ i
    let hstep_poly (m : ℕ) : MvPolynomial (Fin 6) K :=
      eval₂ C (fun i : Fin 6 ↦ if i.val < m then X i else C (e₀ i)) b
    have hstep_eval (m : ℕ) (e : Fin 6 → K) : eval e (hstep_poly m) = eval (step m e) b := by
      dsimp only [hstep_poly]; rw [eval_eval₂_C_kw]
      congr 2; funext i; dsimp only [step]; split_ifs <;> simp
    have hstep_ne (m : ℕ) : hstep_poly m ≠ 0 := by
      intro h0
      have hev := congrArg (eval e₀) h0
      rw [map_zero, hstep_eval] at hev
      have hsame : step m e₀ = e₀ := by funext i; dsimp only [step]; split_ifs <;> rfl
      rw [hsame] at hev; exact hb_e0 hev
    let prodStep : MvPolynomial (Fin 6) K := ∏ m ∈ Finset.range 6, hstep_poly m
    have hprodStep_ne : prodStep ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ hstep_ne m
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprodStep_ne fun e he ↦ ?_)
    rw [map_prod] at he
    have hb_step (m : ℕ) (hm : m < 6) : eval (step m e) b ≠ 0 := by
      rw [← hstep_eval]
      exact Finset.prod_ne_zero_iff.mp he m (Finset.mem_range.mpr hm)
    have hrec (m : ℕ) (hm : m ≤ 6) : eval (step m e) r = c * eval (step m e) b := by
      induction m with
      | zero =>
        have h0 : step 0 e = e₀ := by funext i; simp [step]
        rw [h0]; dsimp only [c]; field_simp [hb_e0]
      | succ m ih =>
        have hm6 : m < 6 := Nat.lt_of_succ_le hm
        have hm_ih := ih (Nat.le_of_lt hm6)
        have hupd : step (m + 1) e = update (step m e) ⟨m, hm6⟩ (e ⟨m, hm6⟩) := by
          funext i; dsimp only [step]
          by_cases hi : i = ⟨m, hm6⟩
          · subst hi; simp
          · rw [update_of_ne hi]
            have hne : i.val ≠ m := fun h ↦ hi (Fin.ext h)
            by_cases hlt : i.val < m
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · have hlt2 : ¬ i.val < m + 1 := by omega
              simp [hlt, hlt2]
        rw [hupd]
        have hc_eq := hindep_coord ⟨m, hm6⟩ (step m e) (e ⟨m, hm6⟩)
        rw [hm_ih] at hc_eq
        have hmul : eval (step m e) b * (eval (update (step m e) ⟨m, hm6⟩ (e ⟨m, hm6⟩)) r -
            c * eval (update (step m e) ⟨m, hm6⟩ (e ⟨m, hm6⟩)) b) = 0 := by
          linear_combination hc_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hb_step m hm6))
    have h6 := hrec 6 le_rfl
    have hs6 : step 6 e = e := by funext i; simp [step, i.isLt]
    rw [hs6] at h6
    simp only [map_sub, map_mul, eval_C]; linear_combination h6
  -- Lift `r = C c * b` to `W_R = C c * W_B` via `hindep_y`!
  have hWR_eq : W_R = C c * W_B := by
    let bV : MvPolynomial (Vertex 4) K :=
      eval₂ C (fun k : Fin 6 ↦ X (w2Vert4 k)) b
    have hbV_eval (x : Vertex 4 → K) : eval x bV = eval (fun k ↦ x (w2Vert4 k)) b := by
      dsimp only [bV]; rw [eval_eval₂_C_kw]; congr 2; funext k; simp
    have hbV_ne : bV ≠ 0 := by
      intro h0
      have hev := congrArg (eval (vec23 e₀ y₀)) h0
      rw [map_zero, hbV_eval] at hev
      have harg : (fun k : Fin 6 ↦ vec23 e₀ y₀ (w2Vert4 k)) = e₀ := by
        funext k; unfold vec23; rw [ite_eq_left (wt_w2Vert4_kw k), w2Idx4_w2Vert4_kw]
      rw [harg] at hev; exact hb_e0 hev
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hbV_ne fun x hx ↦ ?_)
    rw [hbV_eval] at hx
    let ex : Fin 6 → K := fun k ↦ x (w2Vert4 k)
    let yx : Fin 4 → K := fun q ↦ x (lagW3 q)
    have hsame (F : MvPolynomial (Vertex 4) K)
        (hF : ∀ d ∈ F.support, ∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) :
        eval x F = eval (vec23 ex yx) F := by
      rw [F.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      dsimp only; congr 1; unfold vec23
      rcases hF d hd v hv with h2 | h3
      · rw [ite_eq_left h2]; dsimp only [ex]; rw [w2Vert4_w2Idx4_kw v h2]
      · rw [ite_eq_right (by omega : Cube.weight v ≠ 2), ite_eq_left h3]; dsimp only [yx]; rw [lagW3_lagW3Idx_kw v h3]
    rw [map_sub, map_mul, eval_C, hsame W_R (fun d hd ↦ (hWR_supp d hd).1),
      hsame W_B (fun d hd ↦ (hWB_supp d hd).1)]
    have hy := hindep_y ex y₀ yx
    have hr_ex : eval (vec23 ex y₀) W_R = c * eval (vec23 ex y₀) W_B := by
      rw [← hev_r, ← hev_b, hr_eq, map_mul, eval_C]
    rw [hr_ex] at hy
    have hmul : eval (vec23 ex y₀) W_B * (eval (vec23 ex yx) W_R - c * eval (vec23 ex yx) W_B) = 0 := by
      linear_combination hy
    rw [← hev_b] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hx
  constructor
  · intro hne
    by_cases hc0 : c = 0
    · rw [hWR_eq, hc0, map_zero, zero_mul]
    · exfalso
      obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hWB_ne
      have hdR : d ∈ W_R.support := by
        rw [hWR_eq, mem_support_iff, coeff_C_mul]
        exact mul_ne_zero hc0 (mem_support_iff.mp hd)
      exact hne ((hWR_supp d hdR).2.symm.trans (hWB_supp d hd).2)
  · intro _; exact ⟨c, hWR_eq⟩

/-! ### 4. Center-Face Bridge: Extracting `D_q|_{nullPlane q} = 0` & Killing `β` -/

/-- Along `starEtaC ic e t` (`ic ∈ {0, 2, 4}`), if `W_B` evaluated on `U_{ic.succAbove q}` does
not vanish identically on `nullPlane c₁ c₂ q`, then `∂_{t_q} h * g = h * ∂_{t_q} g` holds on
`nullPlane c₁ c₂ q` for `h(t) = W_B(e, ζ^{(ic)})` and `g(t) = W_R(e, ζ^{(ic)})`! -/
theorem nullPlane_wronskian_of_cross [Infinite K]
    {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R)
    (q : Fin 4)
    (hUj_ne : ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t ∧
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun r ↦ starEtaC ic e t (miss2Vert m (m.succAbove r))) / s
      eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
        (fun r ↦ ζ ((ic.succAbove q).succAbove r))) W_B ≠ 0) :
    ∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
      let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
      eval (vec23 e z) (pderiv (lagW3 q) W_B) * eval (vec23 e z) W_R =
        eval (vec23 e z) W_B * eval (vec23 e z) (pderiv (lagW3 q) W_R) := by
  set j := ic.succAbove q
  have hUj_indep (e : Fin 6 → K) (t : Fin 4 → K) (ht : nullPlane c₁ c₂ q t) (u : K) :
      faceW2 (starEtaC ic e (update t q u)) j = faceW2 (starEtaC ic e t) j ∧
      (fun r : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (update t q u) (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s) =
      (fun r : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s) := by
    constructor
    · funext k; unfold faceW2 starEtaC
      have hne : starIdxC ic (Fin.insertNth j true (w2Vert4 k)) ≠ some (Sum.inr q) := by
        have h : ∀ ic' : Fin 5, ∀ q' : Fin 4, ∀ k' : Fin 6,
            starIdxC ic' (Fin.insertNth (ic'.succAbove q') true (w2Vert4 k')) ≠ some (Sum.inr q') := by decide
        exact h ic q k
      cases hidx : starIdxC ic (Fin.insertNth j true (w2Vert4 k)) with
      | none => rfl
      | some x => cases x with
        | inl a => rfl
        | inr q' =>
          have hqq : q' ≠ q := fun h ↦ hne (by rw [hidx, h])
          exact update_of_ne hqq u t
    · funext r
      by_cases hr : j.succAbove r = ic
      · rw [hr, (star_face_Z_evalC hic c₁ c₂ e (update t q u)).1,
          (star_face_Z_evalC hic c₁ c₂ e t).1, topBForm_update_eq_of_nullPlane c₁ c₂ q t u ht]
      · obtain ⟨q', hq'⟩ : ∃ q' : Fin 4, j.succAbove r = ic.succAbove q' ∧ q' ≠ q := by
          have hex : ∀ ic' : Fin 5, ∀ q₀ r₀ : Fin 4, (ic'.succAbove q₀).succAbove r₀ ≠ ic' →
              ∃ q' : Fin 4, (ic'.succAbove q₀).succAbove r₀ = ic'.succAbove q' ∧ q' ≠ q₀ := by decide
          exact hex ic q r hr
        rw [hq'.1, (star_face_Z_evalC hic c₁ c₂ e (update t q u)).2 q',
          (star_face_Z_evalC hic c₁ c₂ e t).2 q', update_of_ne hq'.2]
  have hpt (e : Fin 6 → K) (t : Fin 4 → K) (ht : nullPlane c₁ c₂ q t)
      (hL_ne : eval e (starLPolyC ic c₁ c₂ q) ≠ 0)
      (hBj : eval (vec23 (faceW2 (starEtaC ic e t) j)
        (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s)) W_B ≠ 0) :
      let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
      eval (vec23 e z) (pderiv (lagW3 q) W_B) * eval (vec23 e z) W_R =
        eval (vec23 e z) W_B * eval (vec23 e z) (pderiv (lagW3 q) W_R) := by
    set uJ := vec23 (faceW2 (starEtaC ic e t) j)
      (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t (miss2Vert (j.succAbove r) ((j.succAbove r).succAbove a))) / s)
    set z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
    have hcr_u (u : K) :
        eval (update (vec23 e z) (lagW3 q) ((eval e (starLPolyC ic c₁ c₂ q) * u + eval e (starCPolyC ic c₁ c₂ q)) / s)) W_B *
          eval uJ W_R =
        eval uJ W_B *
          eval (update (vec23 e z) (lagW3 q) ((eval e (starLPolyC ic c₁ c₂ q) * u + eval e (starCPolyC ic c₁ c₂ q)) / s)) W_R := by
      have hc0 := hcross (starEtaC ic e (update t q u)) (starEtaC_w3 ic e (update t q u)) ic j
      dsimp only at hc0
      rw [faceW2_starEtaC_self, (hUj_indep e t ht u).1, (hUj_indep e t ht u).2] at hc0
      have hvec : vec23 e (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (update t q u)
          (miss2Vert (ic.succAbove r) ((ic.succAbove r).succAbove a))) / s) =
          update (vec23 e z) (lagW3 q) ((eval e (starLPolyC ic c₁ c₂ q) * u + eval e (starCPolyC ic c₁ c₂ q)) / s) := by
        funext v; unfold vec23
        by_cases hv : v = lagW3 q
        · subst hv; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw q),
            lagW3Idx_lagW3_kw]; dsimp only; rw [(star_face_Z_evalC hic c₁ c₂ e (update t q u)).2 q, update_self]
        · rw [update_of_ne hv]
          by_cases h2 : Cube.weight v = 2
          · simp [h2]
          · rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h3 : Cube.weight v = 3
            · rw [ite_eq_left h3, ite_eq_left h3]; dsimp only; rw [(star_face_Z_evalC hic c₁ c₂ e (update t q u)).2]
              have hne : lagW3Idx v ≠ q := fun h ↦ hv (by rw [← lagW3_lagW3Idx_kw v h3, h])
              rw [update_of_ne hne]
            · simp [h3]
      rw [hvec] at hc0; exact hc0
    have h0 := hcr_u 0
    have h1 := hcr_u 1
    rw [eval_update_linear_kw (hWB_ma (lagW3 q)), eval_update_linear_kw (hWR_ma (lagW3 q))] at h0 h1
    set z0 := eval e (starCPolyC ic c₁ c₂ q) / s
    set z1 := (eval e (starLPolyC ic c₁ c₂ q) * 1 + eval e (starCPolyC ic c₁ c₂ q)) / s
    have hdiff_ne : z1 - z0 ≠ 0 := by
      dsimp only [z1, z0]
      rw [show (eval e (starLPolyC ic c₁ c₂ q) * 1 + eval e (starCPolyC ic c₁ c₂ q)) / s -
          eval e (starCPolyC ic c₁ c₂ q) / s = eval e (starLPolyC ic c₁ c₂ q) / s by ring]
      exact div_ne_zero hL_ne hs
    have hlin : (z1 - z0) * (eval (vec23 e z) (pderiv (lagW3 q) W_B) * eval uJ W_R -
        eval uJ W_B * eval (vec23 e z) (pderiv (lagW3 q) W_R)) = 0 := by
      linear_combination h1 - h0
    have hpd_eq : eval (vec23 e z) (pderiv (lagW3 q) W_B) * eval uJ W_R =
        eval uJ W_B * eval (vec23 e z) (pderiv (lagW3 q) W_R) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hdiff_ne)
    have hcr_t := hcr_u (t q)
    have hzt : update (vec23 e z) (lagW3 q) ((eval e (starLPolyC ic c₁ c₂ q) * t q + eval e (starCPolyC ic c₁ c₂ q)) / s) = vec23 e z := by
      funext v; by_cases hv : v = lagW3 q
      · subst hv; rw [update_self]; unfold vec23
        rw [ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw q), lagW3Idx_lagW3_kw]
      · rw [update_of_ne hv]
    rw [hzt] at hcr_t
    have hmul : eval uJ W_B * (eval (vec23 e z) (pderiv (lagW3 q) W_B) * eval (vec23 e z) W_R -
        eval (vec23 e z) W_B * eval (vec23 e z) (pderiv (lagW3 q) W_R)) = 0 := by
      linear_combination eval (vec23 e z) W_B * hpd_eq - eval (vec23 e z) (pderiv (lagW3 q) W_B) * hcr_t
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hBj)
  -- Linearly parametrize `nullPlane c₁ c₂ q` via `Fin 3 → K`:
  have hparam : ∃ (φ : (Fin 3 → K) → (Fin 4 → K)) (φP : Fin 4 → MvPolynomial (Fin 9) K),
      (∀ (e : Fin 6 → K) (u : Fin 3 → K) (r : Fin 4), eval (Fin.append e u) (φP r) = φ u r) ∧
      (∀ u : Fin 3 → K, nullPlane c₁ c₂ q (φ u)) ∧
      (∀ t : Fin 4 → K, nullPlane c₁ c₂ q t → ∃ u : Fin 3 → K, φ u = t) := by
    -- Coefficients of `t 0, t 1, t 2, t 3` in `nullPlane c₁ c₂ q`:
    let a : Fin 4 → K := match q with
      | 0 => ![0, c₁, c₂, -(c₁ + c₂)]
      | 1 => ![c₁, 0, -(c₁ + c₂), c₂]
      | 2 => ![c₂, -(c₁ + c₂), 0, c₁]
      | 3 => ![-(c₁ + c₂), c₂, c₁, 0]
    have ha_iff (t : Fin 4 → K) : nullPlane c₁ c₂ q t ↔ ∑ r : Fin 4, a r * t r = 0 := by
      have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
        (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
      rcases hq with rfl | rfl | rfl | rfl <;>
        (simp only [nullPlane, a, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Matrix.cons_val_succ, zero_mul, zero_add, add_zero];
         try (constructor <;> (intro h; linear_combination h)))
    have hex_r0 : ∃ r₀ : Fin 4, a r₀ ≠ 0 := by
      have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
        (show ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 by decide) q
      rcases hq with rfl | rfl | rfl | rfl
      · rcases hc with h1 | h2
        · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      · rcases hc with h1 | h2
        · exact ⟨0, h1⟩
        · exact ⟨3, h2⟩
      · rcases hc with h1 | h2
        · exact ⟨3, h1⟩
        · exact ⟨0, h2⟩
      · rcases hc with h1 | h2
        · exact ⟨2, h1⟩
        · exact ⟨1, h2⟩
    obtain ⟨r₀, hr0⟩ := hex_r0
    let back (r : Fin 4) : Fin 3 :=
      if r = r₀.succAbove 0 then 0 else if r = r₀.succAbove 1 then 1 else 2
    have hback (k : Fin 3) : back (r₀.succAbove k) = k :=
      (show ∀ r₀' : Fin 4, ∀ k' : Fin 3,
        (if r₀'.succAbove k' = r₀'.succAbove 0 then (0 : Fin 3) else if r₀'.succAbove k' = r₀'.succAbove 1 then 1 else 2) = k' by decide) r₀ k
    have hback_inv (r : Fin 4) (hr : r ≠ r₀) : r₀.succAbove (back r) = r :=
      (show ∀ r₀' r' : Fin 4, r' ≠ r₀' →
        r₀'.succAbove (if r' = r₀'.succAbove 0 then (0 : Fin 3) else if r' = r₀'.succAbove 1 then 1 else 2) = r' by decide) r₀ r hr
    let φ' : (Fin 3 → K) → (Fin 4 → K) := fun u r ↦
      if r = r₀ then -(∑ k : Fin 3, a (r₀.succAbove k) * u k) / a r₀
      else u (back r)
    let φP' : Fin 4 → MvPolynomial (Fin 9) K := fun r ↦
      if r = r₀ then C (-(a r₀)⁻¹) * (∑ k : Fin 3, C (a (r₀.succAbove k)) * X (Fin.natAdd 6 k))
      else X (Fin.natAdd 6 (back r))
    refine ⟨φ', φP', ?_, ?_, ?_⟩
    · intro e u r; dsimp only [φ', φP']
      split_ifs with h
      · simp only [map_mul, map_sum, eval_C, eval_X, Fin.append_right]; ring
      · simp [Fin.append_right]
    · intro u; rw [ha_iff, Fin.sum_univ_succAbove _ r₀]
      have hrest : (∑ k : Fin 3, a (r₀.succAbove k) * φ' u (r₀.succAbove k)) =
          ∑ k : Fin 3, a (r₀.succAbove k) * u k :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [φ']; rw [ite_eq_right (Fin.succAbove_ne r₀ k), hback]
      rw [hrest]; dsimp only [φ']; rw [ite_eq_left rfl]; field_simp [hr0]; ring
    · intro t ht; rw [ha_iff, Fin.sum_univ_succAbove _ r₀] at ht
      refine ⟨fun k ↦ t (r₀.succAbove k), funext fun r ↦ ?_⟩
      dsimp only [φ']
      by_cases h : r = r₀
      · subst h; rw [ite_eq_left rfl]; field_simp [hr0]; linear_combination -ht
      · rw [ite_eq_right h, hback_inv r h]
  obtain ⟨φ, φP, hφ_eval, hφ_null, hφ_surj⟩ := hparam
  -- Build polynomials in `MvPolynomial (Fin 9) K` for `L_q(e)`, `W_B(U_j)`, and `D_q(U_{ic})`!
  let Lq9 : MvPolynomial (Fin 9) K := rename (Fin.castAdd 3) (starLPolyC ic c₁ c₂ q)
  have hLq9_ne : Lq9 ≠ 0 :=
    fun h0 ↦ starLPolyC_ne_zero hic hc q (MvPolynomial.rename_injective (Fin.castAdd 3)
      (Fin.castAdd_injective 6 3) (h0.trans (map_zero _).symm))
  let subStar (w : Vertex 5) : MvPolynomial (Fin 9) K :=
    match starIdxC ic w with
    | some (Sum.inl k) => X (Fin.castAdd 3 k)
    | some (Sum.inr r) => φP r
    | none => 0
  have hev_subStar (e : Fin 6 → K) (u : Fin 3 → K) (w : Vertex 5) :
      eval (Fin.append e u) (subStar w) = starEtaC ic e (φ u) w := by
    dsimp only [subStar]; unfold starEtaC
    cases starIdxC ic w with
    | none => simp
    | some x => cases x with
      | inl k => simp [Fin.append_left]
      | inr r => exact hφ_eval e u r
  let liftFace (m : Fin 5) (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 9) K :=
    eval₂ C (fun v ↦
      if Cube.weight v = 2 then subStar (Fin.insertNth m true v)
      else if Cube.weight v = 3 then
        let l := m.succAbove (lagW3Idx v)
        let yl : Fin 4 → MvPolynomial (Fin 9) K := fun a ↦ subStar (miss2Vert l (l.succAbove a))
        C (-s⁻¹) * (C c₁ * (yl 0 * yl 1 + yl 2 * yl 3) + C c₂ * (yl 0 * yl 2 + yl 1 * yl 3) -
          C (c₁ + c₂) * (yl 0 * yl 3 + yl 1 * yl 2))
      else 0) F
  have hev_liftFace (m : Fin 5) (F : MvPolynomial (Vertex 4) K) (e : Fin 6 → K) (u : Fin 3 → K) :
      eval (Fin.append e u) (liftFace m F) =
        eval (vec23 (faceW2 (starEtaC ic e (φ u)) m)
          (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (φ u) (miss2Vert (m.succAbove r) ((m.succAbove r).succAbove a))) / s)) F := by
    dsimp only [liftFace]; rw [eval_eval₂_C_kw]
    congr 2; funext v; unfold vec23
    by_cases h2 : Cube.weight v = 2
    · rw [ite_eq_left h2, ite_eq_left h2, hev_subStar]; unfold faceW2; rw [w2Vert4_w2Idx4_kw v h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : Cube.weight v = 3
      · rw [ite_eq_left h3, ite_eq_left h3]
        simp only [map_mul, map_sub, map_add, eval_C, hev_subStar]
        unfold topBForm; field_simp [hs]; ring
      · rw [ite_eq_right h3, ite_eq_right h3, map_zero]
  have hBj9_ne : liftFace j W_B ≠ 0 := by
    intro h0
    obtain ⟨e₀, t₀, ht0_null, hne⟩ := hUj_ne
    obtain ⟨u₀, hu₀⟩ := hφ_surj t₀ ht0_null
    have hev := congrArg (eval (Fin.append e₀ u₀)) h0
    rw [map_zero, hev_liftFace, hu₀] at hev
    exact hne hev
  let D9 : MvPolynomial (Fin 9) K :=
    liftFace ic (pderiv (lagW3 q) W_B) * liftFace ic W_R -
    liftFace ic W_B * liftFace ic (pderiv (lagW3 q) W_R)
  have hD9_zero : D9 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hLq9_ne hBj9_ne) fun w hw ↦ ?_
    let e : Fin 6 → K := fun k ↦ w (Fin.castAdd 3 k)
    let u : Fin 3 → K := fun k ↦ w (Fin.natAdd 6 k)
    have hw_eq : w = Fin.append e u := by
      funext i; refine Fin.addCases (m := 6) (n := 3) (fun k ↦ ?_) (fun k ↦ ?_) i
      · simp [e, Fin.append_left]
      · simp [u, Fin.append_right]
    rw [hw_eq] at hw ⊢
    rw [map_mul] at hw
    have hL : eval e (starLPolyC ic c₁ c₂ q) ≠ 0 := by
      have h1 := left_ne_zero_of_mul hw
      dsimp only [Lq9] at h1; rw [eval_rename] at h1
      have hc' : Fin.append e u ∘ Fin.castAdd 3 = e := by funext k; simp [Fin.append_left]
      rwa [hc'] at h1
    have hB := right_ne_zero_of_mul hw
    rw [hev_liftFace] at hB
    dsimp only [D9]; simp only [map_sub, map_mul, hev_liftFace, faceW2_starEtaC_self]
    have hzz : (fun r : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e (φ u)
        (miss2Vert (ic.succAbove r) ((ic.succAbove r).succAbove a))) / s) =
        (fun r : Fin 4 ↦ (eval e (starLPolyC ic c₁ c₂ r) * φ u r + eval e (starCPolyC ic c₁ c₂ r)) / s) := by
      funext r; rw [(star_face_Z_evalC hic c₁ c₂ e (φ u)).2 r]
    rw [hzz]
    exact sub_eq_zero.mpr (hpt e (φ u) (hφ_null u) hL hB)
  intro e t ht
  obtain ⟨u, hu⟩ := hφ_surj t ht
  have hev := congrArg (eval (Fin.append e u)) hD9_zero
  rw [map_zero] at hev; dsimp only [D9] at hev
  simp only [map_sub, map_mul, hev_liftFace, faceW2_starEtaC_self, hu] at hev
  have hzz : (fun r : Fin 4 ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t
      (miss2Vert (ic.succAbove r) ((ic.succAbove r).succAbove a))) / s) =
      (fun r : Fin 4 ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s) := by
    funext r; rw [(star_face_Z_evalC hic c₁ c₂ e t).2 r]
  rw [hzz] at hev
  exact sub_eq_zero.mp hev

/-- Basic degree-2 vs degree-≤ 1 kill: if `P * F = Q * G` in `MvPolynomial (Fin 6) K` with
`P.degreeOf k = 2`, `Q.degreeOf k = 0`, `G.degreeOf k ≤ 1`, then `F = 0`! -/
theorem eq_zero_of_deg2_mul_eq_deg0_mul_le1
    {P Q F G : MvPolynomial (Fin 6) K} {k : Fin 6}
    (heq : P * F = Q * G)
    (hP : P.degreeOf k = 2) (hQ : Q.degreeOf k = 0) (hG : G.degreeOf k ≤ 1) :
    F = 0 := by
  by_contra hF_ne
  -- Convert `P * F = Q * G` to univariate polynomials over `MvPolynomial (Fin 6) K` via `finSuccEquiv`?
  -- Even simpler: map `k ↦ Polynomial.X`, `i ≠ k ↦ Polynomial.C (X i)` into `Polynomial (MvPolynomial (Fin 6) K)`!
  -- Wait: `MvPolynomial (Fin 6) K` is an `IsDomain`, so `natDegree_mul` works directly!
  let toUni : MvPolynomial (Fin 6) K →+* Polynomial (MvPolynomial (Fin 6) K) :=
    eval₂Hom (Polynomial.C.comp C) (fun i ↦ if i = k then Polynomial.X else Polynomial.C (X i))
  have hdeg_toUni (H : MvPolynomial (Fin 6) K) :
      (toUni H).natDegree = H.degreeOf k ∧ (toUni H = 0 ↔ H = 0) := by
    -- Compute `(toUni H).coeff n` directly:
    have hcoeff (n : ℕ) : (toUni H).coeff n =
        ∑ s ∈ H.support.filter (fun s ↦ s k = n),
          monomial (Finsupp.update s k 0) (H.coeff s) := by
      conv_lhs => rw [H.as_sum, map_sum, Polynomial.finsetSum_coeff]
      rw [← Finset.sum_filter_add_sum_filter_not H.support (fun s ↦ s k = n)]
      have hterm (s : Fin 6 →₀ ℕ) :
          (toUni (monomial s (H.coeff s))).coeff n =
            if s k = n then monomial (Finsupp.update s k 0) (H.coeff s) else 0 := by
        dsimp only [toUni]
        rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
        have hprod : (∏ i ∈ s.support, (if i = k then Polynomial.X else Polynomial.C (X i : MvPolynomial (Fin 6) K)) ^ s i) =
            Polynomial.C (∏ i ∈ s.support.erase k, (X i : MvPolynomial (Fin 6) K) ^ s i) * Polynomial.X ^ s k := by
          by_cases hk : k ∈ s.support
          · rw [← Finset.mul_prod_erase s.support _ hk, ite_eq_left rfl, mul_comm]
            congr 1; rw [map_prod]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [ite_eq_right (Finset.ne_of_mem_erase hi), map_pow]
          · have hsk : s k = 0 := Finsupp.notMem_support_iff.mp hk
            rw [hsk, pow_zero, mul_one, Finset.erase_eq_of_notMem hk, map_prod]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
            rw [ite_eq_right hik, map_pow]
        rw [hprod, ← mul_assoc, RingHom.comp_apply, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        by_cases heq' : s k = n
        · rw [ite_eq_left heq'.symm, ite_eq_left heq', monomial_eq, Finsupp.prod]; congr 1
          have hsup : (Finsupp.update s k 0).support = s.support.erase k := by
            ext i; simp only [Finsupp.mem_support_iff, Finset.mem_erase]
            by_cases hi : i = k
            · subst hi; simp
            · simp [hi, Finsupp.update_apply]
          rw [hsup]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [Finsupp.update_apply, ite_eq_right (Finset.ne_of_mem_erase hi)]
        · rw [ite_eq_right (Ne.symm heq'), ite_eq_right heq']
      simp_rw [hterm]
      rw [Finset.sum_congr rfl (fun s hs ↦ ite_eq_left (Finset.mem_filter.mp hs).2),
        Finset.sum_eq_zero (fun s hs ↦ ite_eq_right (Finset.mem_filter.mp hs).2), add_zero]
    have hcoeff_ne (n : ℕ) : (toUni H).coeff n ≠ 0 ↔ ∃ s ∈ H.support, s k = n := by
      rw [hcoeff]
      constructor
      · intro hne
        by_contra hall; push Not at hall
        apply hne; refine Finset.sum_eq_zero fun s hs ↦ ?_
        exact absurd (Finset.mem_filter.mp hs).2 (hall s (Finset.mem_filter.mp hs).1)
      · rintro ⟨s₀, hs₀, hsk⟩ h0
        have hc0 := congrArg (fun f : MvPolynomial (Fin 6) K ↦ f.coeff (Finsupp.update s₀ k 0)) h0
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum] at hc0
        rw [Finset.sum_eq_single s₀] at hc0
        · rw [coeff_monomial, ite_eq_left rfl] at hc0
          exact mem_support_iff.mp hs₀ hc0
        · intro s hs hne
          rw [coeff_monomial, ite_eq_right]
          intro heq'; apply hne
          ext i; by_cases hi : i = k
          · subst hi; rw [(Finset.mem_filter.mp hs).2, hsk]
          · have h1 := congrArg (fun f : Fin 6 →₀ ℕ ↦ f i) heq'
            simpa [Finsupp.update_apply, hi] using h1
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hs₀, hsk⟩) h
    have hzero : toUni H = 0 ↔ H = 0 := by
      constructor
      · intro h0; by_contra hH
        obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hH
        have := (hcoeff_ne (s k)).mpr ⟨s, hs, rfl⟩
        rw [h0, Polynomial.coeff_zero] at this; exact this rfl
      · intro h0; rw [h0, map_zero]
    refine ⟨?_, hzero⟩
    by_cases hH : H = 0
    · subst hH; simp [degreeOf_zero]
    · have htH : toUni H ≠ 0 := fun h ↦ hH (hzero.mp h)
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
        by_contra hne
        obtain ⟨s, hs, hsk⟩ := (hcoeff_ne n).mp hne
        have := monomial_le_degreeOf k hs; omega
      · rw [degreeOf_eq_sup]
        refine Finset.sup_le fun s hs ↦ ?_
        exact Polynomial.le_natDegree_of_ne_zero ((hcoeff_ne (s k)).mpr ⟨s, hs, rfl⟩)
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, degreeOf_zero] at hP; omega
  have h1 := congrArg toUni heq
  rw [map_mul, map_mul] at h1
  have hdegL : (toUni P * toUni F).natDegree = (toUni P).natDegree + (toUni F).natDegree :=
    Polynomial.natDegree_mul (mt (hdeg_toUni P).2.mp hP_ne) (mt (hdeg_toUni F).2.mp hF_ne)
  have hdegR : (toUni Q * toUni G).natDegree ≤ (toUni Q).natDegree + (toUni G).natDegree :=
    Polynomial.natDegree_mul_le
  rw [h1] at hdegL
  rw [(hdeg_toUni P).1, hP] at hdegL
  rw [(hdeg_toUni Q).1, hQ] at hdegR
  have hG' := (hdeg_toUni G).1
  omega

/-- Compute `evalY0 (pderiv (lagW3 a) (pderiv (lagW3 b) F))` as a polynomial in `MvPolynomial (Fin 6) K`
(multiaffine when `F` is multiaffine!). -/
def y2CoeffPoly (a b : Fin 4) (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 6) K :=
  eval₂ C (fun v ↦ if Cube.weight v = 2 then X (w2Idx4 v) else 0) (pderiv (lagW3 a) (pderiv (lagW3 b) F))

theorem eval_y2CoeffPoly (a b : Fin 4) (F : MvPolynomial (Vertex 4) K) (e : Fin 6 → K) :
    eval e (y2CoeffPoly a b F) = eval (vec23 e 0) (pderiv (lagW3 a) (pderiv (lagW3 b) F)) := by
  dsimp only [y2CoeffPoly]; rw [eval_eval₂_C_kw]
  congr 2; funext v; unfold vec23; split_ifs <;> simp

theorem degreeOf_y2CoeffPoly_le_one (a b : Fin 4) {F : MvPolynomial (Vertex 4) K}
    (hF_ma : IsMultiAffine F) (k : Fin 6) :
    (y2CoeffPoly a b F).degreeOf k ≤ 1 := by
  set G := pderiv (lagW3 a) (pderiv (lagW3 b) F)
  have hG_ma : IsMultiAffine G := fun v ↦
    (pderiv_degreeOf_le_bt (lagW3 a) v _).trans ((pderiv_degreeOf_le_bt (lagW3 b) v _).trans (hF_ma v))
  dsimp only [y2CoeffPoly]
  change (eval₂ C (fun v ↦ if Cube.weight v = 2 then X (w2Idx4 v) else 0) G).degreeOf k ≤ 1
  conv_lhs => rw [G.as_sum, eval₂_sum]
  refine (degreeOf_sum_le k _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le k _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le k _ _).trans ?_
  have hterm : ∀ v ∈ s.support,
      ((if Cube.weight v = 2 then (X (w2Idx4 v) : MvPolynomial (Fin 6) K) else 0) ^ s v).degreeOf k ≤
      if v = w2Vert4 k then s v else 0 := fun v _ ↦ by
    refine (degreeOf_pow_le k _ _).trans ?_
    by_cases h2 : Cube.weight v = 2
    · rw [ite_eq_left h2, degreeOf_X]
      by_cases hvk : v = w2Vert4 k
      · subst hvk; rw [w2Idx4_w2Vert4_kw]; simp
      · have hne : w2Idx4 v ≠ k := fun h ↦ hvk (by rw [← h, w2Vert4_w2Idx4_kw v h2])
        simp [hvk, Ne.symm hne]
    · rw [ite_eq_right h2, degreeOf_zero, mul_zero]; exact Nat.zero_le _
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with hv
  · exact (monomial_le_degreeOf (w2Vert4 k) hs).trans (hG_ma (w2Vert4 k))
  · exact Nat.zero_le _

/-- Compute the mixed `t_a, t_b` second difference of `eval (vec23 e (ζ_ic e t)) F` for multiaffine `F`:
it equals `(L_a(e) * L_b(e) / s²) * eval (vec23 e (ζ_ic e t)) (∂_{y_a} ∂_{y_b} F)`! -/
theorem mixed_diff_t_vec23 {F : MvPolynomial (Vertex 4) K} (hF_ma : IsMultiAffine F)
    (e : Fin 6 → K) (L C0 : Fin 4 → K) (s : K) (a b : Fin 4) (hab : a ≠ b) :
    let f (t : Fin 4 → K) : K := eval (vec23 e (fun r ↦ (L r * t r + C0 r) / s)) F
    f (update (update 0 a 1) b 1) - f (update 0 a 1) - f (update 0 b 1) + f 0 =
      (L a / s) * (L b / s) * eval (vec23 e (fun r ↦ C0 r / s)) (pderiv (lagW3 a) (pderiv (lagW3 b) F)) := by
  intro f
  have h1 (t : Fin 4 → K) :
      f (update t b 1) - f (update t b 0) =
        (L b / s) * eval (vec23 e (fun r ↦ (L r * t r + C0 r) / s)) (pderiv (lagW3 b) F) := by
    dsimp only [f]
    have hu (v : K) : vec23 e (fun r ↦ (L r * update t b v r + C0 r) / s) =
        update (vec23 e (fun r ↦ (L r * t r + C0 r) / s)) (lagW3 b) ((L b * v + C0 b) / s) := by
      funext w; unfold vec23
      by_cases hw : w = lagW3 b
      · subst hw; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw b),
          lagW3Idx_lagW3_kw]; dsimp only; rw [update_self]
      · rw [update_of_ne hw]
        by_cases h2 : Cube.weight w = 2
        · simp [h2]
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : Cube.weight w = 3
          · rw [ite_eq_left h3, ite_eq_left h3]
            have hne : lagW3Idx w ≠ b := fun h ↦ hw (by rw [← lagW3_lagW3Idx_kw w h3, h])
            dsimp only; rw [update_of_ne hne]
          · simp [h3]
    have hl1 := eval_update_linear_kw (hF_ma (lagW3 b)) (vec23 e (fun r ↦ (L r * t r + C0 r) / s)) ((L b * 1 + C0 b) / s)
    have hl0 := eval_update_linear_kw (hF_ma (lagW3 b)) (vec23 e (fun r ↦ (L r * t r + C0 r) / s)) ((L b * 0 + C0 b) / s)
    rw [hu 1, hu 0, hl1, hl0]
    ring
  have h2 : f (update (update (0 : Fin 4 → K) a 1) b 1) - f (update (0 : Fin 4 → K) a 1) =
      (L b / s) * eval (vec23 e (fun r ↦ (L r * update (0 : Fin 4 → K) a 1 r + C0 r) / s)) (pderiv (lagW3 b) F) := by
    have := h1 (update (0 : Fin 4 → K) a 1)
    have h0' : update (update (0 : Fin 4 → K) a 1) b 0 = update (0 : Fin 4 → K) a 1 := by
      funext r; by_cases hr : r = b
      · subst hr; simp [update_self, update_of_ne hab.symm]
      · rw [update_of_ne hr]
    rwa [h0'] at this
  have h3 : f (update (0 : Fin 4 → K) b 1) - f 0 =
      (L b / s) * eval (vec23 e (fun r ↦ C0 r / s)) (pderiv (lagW3 b) F) := by
    have := h1 0
    have h0' : update (0 : Fin 4 → K) b 0 = 0 := by
      funext r; by_cases hr : r = b <;> simp [hr, update]
    have hc' : (fun r : Fin 4 ↦ (L r * (0 : Fin 4 → K) r + C0 r) / s) = fun r ↦ C0 r / s := by
      funext r; simp
    rwa [h0', hc'] at this
  have hG_ma : (pderiv (lagW3 b) F).degreeOf (lagW3 a) ≤ 1 :=
    (pderiv_degreeOf_le_bt (lagW3 b) (lagW3 a) F).trans (hF_ma (lagW3 a))
  have hua : vec23 e (fun r ↦ (L r * update (0 : Fin 4 → K) a 1 r + C0 r) / s) =
      update (vec23 e (fun r ↦ C0 r / s)) (lagW3 a) ((L a * 1 + C0 a) / s) := by
    funext w; unfold vec23
    by_cases hw : w = lagW3 a
    · subst hw; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw a),
        lagW3Idx_lagW3_kw]; dsimp only; rw [update_self]
    · rw [update_of_ne hw]
      by_cases h2' : Cube.weight w = 2
      · simp [h2']
      · rw [ite_eq_right h2', ite_eq_right h2']
        by_cases h3' : Cube.weight w = 3
        · rw [ite_eq_left h3', ite_eq_left h3']
          have hne : lagW3Idx w ≠ a := fun h ↦ hw (by rw [← lagW3_lagW3Idx_kw w h3', h])
          dsimp only; rw [update_of_ne hne]; simp
        · simp [h3']
  have hu0 : vec23 e (fun r ↦ C0 r / s) =
      update (vec23 e (fun r ↦ C0 r / s)) (lagW3 a) (C0 a / s) := by
    funext w; by_cases hw : w = lagW3 a
    · subst hw; rw [update_self]; unfold vec23
      rw [ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw a), lagW3Idx_lagW3_kw]
    · rw [update_of_ne hw]
  have hdiff : eval (vec23 e (fun r ↦ (L r * update (0 : Fin 4 → K) a 1 r + C0 r) / s)) (pderiv (lagW3 b) F) -
      eval (vec23 e (fun r ↦ C0 r / s)) (pderiv (lagW3 b) F) =
      (L a / s) * eval (vec23 e (fun r ↦ C0 r / s)) (pderiv (lagW3 a) (pderiv (lagW3 b) F)) := by
    have hl1 := eval_update_linear_kw hG_ma (vec23 e (fun r ↦ C0 r / s)) ((L a * 1 + C0 a) / s)
    have hl0 := eval_update_linear_kw hG_ma (vec23 e (fun r ↦ C0 r / s)) (C0 a / s)
    rw [hua]; conv_lhs => arg 2; rw [hu0]
    rw [hl1, hl0]; ring
  linear_combination h2 - h3 + (L b / s) * hdiff

/-- **General Good-Center Bridge (`span_two_on_good_center`):**
Given `ic ∈ {0, 2, 4}` satisfying (H1) (`W_B(U_{ic.succAbove q})|_{nullPlane q} ≠ 0` for all `q`)
and (H2) (`∃ e t₀`, `t₀ ∈ ⋂ nullPlane`, `topBForm t₀ = 0`, `W_B(U_{ic}) ≠ 0`), there is a nonzero
polynomial `openE : MvPolynomial (Fin 6) K` such that for every `e` with `eval e openE ≠ 0`,
`∃ α β : K, ∀ t : Fin 4 → K, W_R(e, ζ^{(ic)}(e, t)) = α * W_B(e, ζ^{(ic)}(e, t)) + β * topBForm c₁ c₂ t`! -/
theorem span_two_on_good_center [CharZero K]
    {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R)
    (hH1 : ∀ q : Fin 4, ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t ∧
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun r ↦ starEtaC ic e t (miss2Vert m (m.succAbove r))) / s
      eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
        (fun r ↦ ζ ((ic.succAbove q).succAbove r))) W_B ≠ 0)
    (hH2 : ∃ (e : Fin 6 → K) (t₀ : Fin 4 → K), (∀ q : Fin 4, nullPlane c₁ c₂ q t₀) ∧
      topBForm c₁ c₂ t₀ = 0 ∧
      eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t₀ r + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B ≠ 0) :
    ∃ openE : MvPolynomial (Fin 6) K, openE ≠ 0 ∧
      ∀ e : Fin 6 → K, eval e openE ≠ 0 →
        (∀ q : Fin 4, eval e (starLPolyC ic c₁ c₂ q) ≠ 0) ∧
        ∃ α β : K, ∀ t : Fin 4 → K,
          let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
          eval (vec23 e z) W_R = α * eval (vec23 e z) W_B + β * topBForm c₁ c₂ t := by
  obtain ⟨e₀, t₀, ht0_null, ht0_tb, hB_t0⟩ := hH2
  -- Build `diagE : MvPolynomial (Fin 6) K` evaluating `W_B(e, ζ^{(ic)}(e, t₀))`!
  let diagE : MvPolynomial (Fin 6) K :=
    eval₂ C (fun v ↦
      if Cube.weight v = 2 then X (w2Idx4 v)
      else if Cube.weight v = 3 then
        C s⁻¹ * (starLPolyC ic c₁ c₂ (lagW3Idx v) * C (t₀ (lagW3Idx v)) + starCPolyC ic c₁ c₂ (lagW3Idx v))
      else 0) W_B
  have hdiag_eval (e : Fin 6 → K) :
      eval e diagE =
        eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t₀ r + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B := by
    dsimp only [diagE]; rw [eval_eval₂_C_kw]
    congr 2; funext v; unfold vec23
    by_cases h2 : Cube.weight v = 2
    · simp [h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : Cube.weight v = 3
      · rw [ite_eq_left h3, ite_eq_left h3]
        simp only [map_mul, map_add, eval_C]; ring
      · simp [h3]
  have hdiag_ne : diagE ≠ 0 := fun h0 ↦ hB_t0 (by rw [← hdiag_eval, h0, map_zero])
  let prodL : MvPolynomial (Fin 6) K := ∏ q : Fin 4, starLPolyC ic c₁ c₂ q
  have hprodL_ne : prodL ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ ↦ starLPolyC_ne_zero hic hc q
  refine ⟨diagE * prodL, mul_ne_zero hdiag_ne hprodL_ne, fun e he ↦ ?_⟩
  rw [map_mul, map_prod] at he
  have hdiag_e : eval e diagE ≠ 0 := left_ne_zero_of_mul he
  have hL_e (q : Fin 4) : eval e (starLPolyC ic c₁ c₂ q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he) q (Finset.mem_univ _)
  refine ⟨hL_e, ?_⟩
  -- Build 4-var multiaffine polynomials `h_e, g_e : MvPolynomial (Fin 4) K`!
  let sub4 (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v ↦
      if Cube.weight v = 2 then C (e (w2Idx4 v))
      else if Cube.weight v = 3 then
        C (eval e (starLPolyC ic c₁ c₂ (lagW3Idx v)) / s) * X (lagW3Idx v) +
          C (eval e (starCPolyC ic c₁ c₂ (lagW3Idx v)) / s)
      else 0) F
  have hsub4_eval (F : MvPolynomial (Vertex 4) K) (t : Fin 4 → K) :
      eval t (sub4 F) =
        eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s)) F := by
    dsimp only [sub4]; rw [eval_eval₂_C_kw]
    congr 2; funext v; unfold vec23
    by_cases h2 : Cube.weight v = 2
    · simp [h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : Cube.weight v = 3
      · rw [ite_eq_left h3, ite_eq_left h3]
        simp only [map_add, map_mul, eval_C, eval_X]; ring
      · simp [h3]
  have hsub4_ma (F : MvPolynomial (Vertex 4) K) (hF_ma : IsMultiAffine F) (q : Fin 4) :
      (sub4 F).degreeOf q ≤ 1 := by
    dsimp only [sub4]
    conv_lhs => rw [F.as_sum, eval₂_sum]
    refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    rw [eval₂_monomial]
    refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
    refine (degreeOf_prod_le q _ _).trans ?_
    have hterm : ∀ v ∈ d.support,
        ((if Cube.weight v = 2 then C (e (w2Idx4 v))
          else if Cube.weight v = 3 then
            C (eval e (starLPolyC ic c₁ c₂ (lagW3Idx v)) / s) * X (lagW3Idx v) +
              C (eval e (starCPolyC ic c₁ c₂ (lagW3Idx v)) / s)
          else (0 : MvPolynomial (Fin 4) K)) ^ d v).degreeOf q ≤
        if v = lagW3 q then d v else 0 := fun v _ ↦ by
      refine (degreeOf_pow_le q _ _).trans ?_
      by_cases h2 : Cube.weight v = 2
      · rw [ite_eq_left h2, degreeOf_C, mul_zero]; exact Nat.zero_le _
      · rw [ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · rw [ite_eq_left h3]
          have h1 : (C (eval e (starLPolyC ic c₁ c₂ (lagW3Idx v)) / s) * X (lagW3Idx v) +
              C (eval e (starCPolyC ic c₁ c₂ (lagW3Idx v)) / s) : MvPolynomial (Fin 4) K).degreeOf q ≤
              if v = lagW3 q then 1 else 0 := by
            refine (degreeOf_add_le q _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
            refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]
            by_cases hvq : v = lagW3 q
            · subst hvq; rw [lagW3Idx_lagW3_kw]; simp
            · have hne : lagW3Idx v ≠ q := fun h ↦ hvq (by rw [← lagW3_lagW3Idx_kw v h3, h])
              simp [hvq, Ne.symm hne]
          calc d v * _ ≤ d v * (if v = lagW3 q then 1 else 0) := Nat.mul_le_mul_left _ h1
            _ = if v = lagW3 q then d v else 0 := by split_ifs <;> simp
        · rw [ite_eq_right h3, degreeOf_zero, mul_zero]; exact Nat.zero_le _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs with hv
    · exact (monomial_le_degreeOf (lagW3 q) hd).trans (hF_ma (lagW3 q))
    · exact Nat.zero_le _
  have hsub4_pderiv (F : MvPolynomial (Vertex 4) K) (hF_ma : IsMultiAffine F) (q : Fin 4) (t : Fin 4 → K) :
      eval t (pderiv q (sub4 F)) =
        (eval e (starLPolyC ic c₁ c₂ q) / s) *
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
            (pderiv (lagW3 q) F) := by
    have h1 := eval_update_linear_kw (hsub4_ma F hF_ma q) t 1
    have hpd : eval t (pderiv q (sub4 F)) = eval (update t q 1) (sub4 F) - eval (update t q 0) (sub4 F) := by
      linear_combination -h1
    rw [hpd, hsub4_eval, hsub4_eval]
    have hu (v : K) : vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * update t q v r + eval e (starCPolyC ic c₁ c₂ r)) / s) =
        update (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
          (lagW3 q) ((eval e (starLPolyC ic c₁ c₂ q) * v + eval e (starCPolyC ic c₁ c₂ q)) / s) := by
      funext w; unfold vec23
      by_cases hw : w = lagW3 q
      · subst hw; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw q),
          lagW3Idx_lagW3_kw]; dsimp only; rw [update_self]
      · rw [update_of_ne hw]
        by_cases h2 : Cube.weight w = 2
        · simp [h2]
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : Cube.weight w = 3
          · rw [ite_eq_left h3, ite_eq_left h3]
            have hne : lagW3Idx w ≠ q := fun h ↦ hw (by rw [← lagW3_lagW3Idx_kw w h3, h])
            dsimp only; rw [update_of_ne hne]
          · simp [h3]
    have hl1 := eval_update_linear_kw (hF_ma (lagW3 q))
      (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
      ((eval e (starLPolyC ic c₁ c₂ q) * 1 + eval e (starCPolyC ic c₁ c₂ q)) / s)
    have hl0 := eval_update_linear_kw (hF_ma (lagW3 q))
      (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s))
      ((eval e (starLPolyC ic c₁ c₂ q) * 0 + eval e (starCPolyC ic c₁ c₂ q)) / s)
    rw [hu 1, hu 0, hl1, hl0]; ring
  have hD (q : Fin 4) (t : Fin 4 → K) (ht : nullPlane c₁ c₂ q t) :
      eval t (pderiv q (sub4 W_B)) * eval t (sub4 W_R) =
        eval t (sub4 W_B) * eval t (pderiv q (sub4 W_R)) := by
    rw [hsub4_pderiv W_B hWB_ma, hsub4_pderiv W_R hWR_ma, hsub4_eval, hsub4_eval]
    have hw := nullPlane_wronskian_of_cross hic hc hs hWB_ma hWR_ma hcross q (hH1 q) e t ht
    dsimp only at hw; linear_combination (eval e (starLPolyC ic c₁ c₂ q) / s) * hw
  have hh_t0 : eval t₀ (sub4 W_B) ≠ 0 := by rw [hsub4_eval, ← hdiag_eval]; exact hdiag_e
  obtain ⟨α, β, hspan⟩ := nullPlane_span_two hc (hsub4_ma W_B hWB_ma) (hsub4_ma W_R hWR_ma)
    ht0_null ht0_tb hh_t0 hD
  refine ⟨α, β, fun t ↦ ?_⟩
  have hev := congrArg (eval t) hspan
  rwa [hsub4_eval, map_add, map_mul, map_mul, eval_C, eval_C, hsub4_eval, eval_topBFormPoly] at hev


set_option maxHeartbeats 1600000 in
/-- Extract `β = 0` and `y`-independence of `W_R / W_B` from any `openE` on which
`W_R(e, z(e, t)) = α W_B(e, z(e, t)) + β topBForm c₁ c₂ t`, whenever `W_B` has `w3Deg ≤ 1`. -/
theorem ratio_indep_y_of_span_two_w3_le1 [CharZero K]
    {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hB_y2_zero : ∀ a b : Fin 4, a ≠ b → ∀ x : Vertex 4 → K, eval x (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)) = 0)
    {openE : MvPolynomial (Fin 6) K} (hopenE_ne : openE ≠ 0)
    (hspan : ∀ e : Fin 6 → K, eval e openE ≠ 0 →
      (∀ q : Fin 4, eval e (starLPolyC ic c₁ c₂ q) ≠ 0) ∧
      ∃ α β : K, ∀ t : Fin 4 → K,
        let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
        eval (vec23 e z) W_R = α * eval (vec23 e z) W_B + β * topBForm c₁ c₂ t) :
    ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
  -- Extract the exact `(a, b)` mixed `t`-difference on `openE`:
  have hmix_val (e : Fin 6 → K) (he : eval e openE ≠ 0) (α β : K)
      (hβ : ∀ t : Fin 4 → K,
        let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
        eval (vec23 e z) W_R = α * eval (vec23 e z) W_B + β * topBForm c₁ c₂ t)
      (a b : Fin 4) (hab : a ≠ b) :
      (eval e (starLPolyC ic c₁ c₂ a) / s) * (eval e (starLPolyC ic c₁ c₂ b) / s) *
        eval (vec23 e (fun r ↦ eval e (starCPolyC ic c₁ c₂ r) / s)) (pderiv (lagW3 a) (pderiv (lagW3 b) W_R)) =
      β * (topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
        topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0) := by
    have hR := mixed_diff_t_vec23 hWR_ma e (fun r ↦ eval e (starLPolyC ic c₁ c₂ r))
      (fun r ↦ eval e (starCPolyC ic c₁ c₂ r)) s a b hab
    have hB := mixed_diff_t_vec23 hWB_ma e (fun r ↦ eval e (starLPolyC ic c₁ c₂ r))
      (fun r ↦ eval e (starCPolyC ic c₁ c₂ r)) s a b hab
    rw [hB_y2_zero a b hab, mul_zero] at hB
    dsimp only at hR hB
    rw [← hR, hβ, hβ, hβ, hβ]
    linear_combination α * hB
  -- Notice `pderiv (lagW3 a) (pderiv (lagW3 b) W_R)` is independent of `y` on `openE`:
  have hR_y2_indep (a b : Fin 4) (hab : a ≠ b) (e : Fin 6 → K) (he : eval e openE ≠ 0) (y : Fin 4 → K) :
      eval (vec23 e y) (pderiv (lagW3 a) (pderiv (lagW3 b) W_R)) =
        eval e (y2CoeffPoly a b W_R) := by
    obtain ⟨hL_e, α, β, hβ⟩ := hspan e he
    have hconst (t₀ : Fin 4 → K) :
        (eval e (starLPolyC ic c₁ c₂ a) / s) * (eval e (starLPolyC ic c₁ c₂ b) / s) *
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t₀ r + eval e (starCPolyC ic c₁ c₂ r)) / s))
            (pderiv (lagW3 a) (pderiv (lagW3 b) W_R)) =
        β * (topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
          topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0) := by
      let C' : Fin 4 → K := fun r ↦ eval e (starLPolyC ic c₁ c₂ r) * t₀ r + eval e (starCPolyC ic c₁ c₂ r)
      have hR := mixed_diff_t_vec23 hWR_ma e (fun r ↦ eval e (starLPolyC ic c₁ c₂ r)) C' s a b hab
      have hB := mixed_diff_t_vec23 hWB_ma e (fun r ↦ eval e (starLPolyC ic c₁ c₂ r)) C' s a b hab
      rw [hB_y2_zero a b hab, mul_zero] at hB
      dsimp only [C'] at hR hB
      have hsh (F : MvPolynomial (Vertex 4) K) (t : Fin 4 → K) :
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r +
            (eval e (starLPolyC ic c₁ c₂ r) * t₀ r + eval e (starCPolyC ic c₁ c₂ r))) / s)) F =
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * (t r + t₀ r) + eval e (starCPolyC ic c₁ c₂ r)) / s)) F := by
        congr 2; funext v; unfold vec23; split_ifs <;> try rfl
        ring
      rw [hsh, hsh, hsh, hsh] at hR hB
      have htb_shift :
          topBForm c₁ c₂ (fun r ↦ update (update (0 : Fin 4 → K) a 1) b 1 r + t₀ r) -
          topBForm c₁ c₂ (fun r ↦ update (0 : Fin 4 → K) a 1 r + t₀ r) -
          topBForm c₁ c₂ (fun r ↦ update (0 : Fin 4 → K) b 1 r + t₀ r) +
          topBForm c₁ c₂ (fun r ↦ (0 : Fin 4 → K) r + t₀ r) =
          topBForm c₁ c₂ (update (update (0 : Fin 4 → K) a 1) b 1) - topBForm c₁ c₂ (update (0 : Fin 4 → K) a 1) -
          topBForm c₁ c₂ (update (0 : Fin 4 → K) b 1) + topBForm c₁ c₂ 0 := by
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 :=
          (show ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) a
        have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 :=
          (show ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) b
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hab | (simp [topBForm, update]; ring)
      rw [← hR, hβ, hβ, hβ, hβ]
      linear_combination α * hB + β * htb_shift
    have hmul_ne : (eval e (starLPolyC ic c₁ c₂ a) / s) * (eval e (starLPolyC ic c₁ c₂ b) / s) ≠ 0 :=
      mul_ne_zero (div_ne_zero (hL_e a) hs) (div_ne_zero (hL_e b) hs)
    let ty : Fin 4 → K := fun r ↦ (s * y r - eval e (starCPolyC ic c₁ c₂ r)) / eval e (starLPolyC ic c₁ c₂ r)
    let tz : Fin 4 → K := fun r ↦ (-eval e (starCPolyC ic c₁ c₂ r)) / eval e (starLPolyC ic c₁ c₂ r)
    have hzy : (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * ty r + eval e (starCPolyC ic c₁ c₂ r)) / s) = y := by
      funext r; dsimp only [ty]; rw [mul_div_cancel₀ _ (hL_e r)]; field_simp [hs]; ring
    have hzz : (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * tz r + eval e (starCPolyC ic c₁ c₂ r)) / s) = 0 := by
      funext r; dsimp only [tz]; rw [mul_div_cancel₀ _ (hL_e r)]; simp
    have h1 := hconst ty; rw [hzy] at h1
    have h2 := hconst tz; rw [hzz, ← eval_y2CoeffPoly] at h2
    exact (mul_left_cancel₀ hmul_ne (h1.trans h2.symm))
  -- Now prove `L_a * L_b * y2CoeffPoly a b W_R = L_c * L_d * y2CoeffPoly c d W_R` for opposite pairs!
  have hopp_eq (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d)
      (hcoeff : topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
          topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0 =
        topBForm c₁ c₂ (update (update 0 c 1) d 1) - topBForm c₁ c₂ (update 0 c 1) -
          topBForm c₁ c₂ (update 0 d 1) + topBForm c₁ c₂ 0) :
      starLPolyC ic c₁ c₂ a * starLPolyC ic c₁ c₂ b * y2CoeffPoly a b W_R =
        starLPolyC ic c₁ c₂ c * starLPolyC ic c₁ c₂ d * y2CoeffPoly c d W_R := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopenE_ne fun e he ↦ ?_)
    obtain ⟨_, α, β, hβ⟩ := hspan e he
    have h1 := hmix_val e he α β hβ a b hab
    have h2 := hmix_val e he α β hβ c d hcd
    rw [hR_y2_indep a b hab e he] at h1
    rw [hR_y2_indep c d hcd e he] at h2
    rw [hcoeff] at h1
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    simp only [map_sub, map_mul]
    have heq' : (eval e (starLPolyC ic c₁ c₂ a) * eval e (starLPolyC ic c₁ c₂ b) * eval e (y2CoeffPoly a b W_R) -
        eval e (starLPolyC ic c₁ c₂ c) * eval e (starLPolyC ic c₁ c₂ d) * eval e (y2CoeffPoly c d W_R)) / s ^ 2 = 0 := by
      have hsub := h1.trans h2.symm
      field_simp [hs] at hsub ⊢; linear_combination hsub
    exact (div_eq_zero_iff.mp heq').resolve_right hs2
  -- Helper: compute `degreeOf k` of `starLPolyC ic c₁ c₂ a * starLPolyC ic c₁ c₂ b`!
  have hdeg_lin_mul (p q : MvPolynomial (Fin 6) K) (k : Fin 6) (α₁ α₂ : K) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
      (hp1 : p.degreeOf k ≤ 1) (hq1 : q.degreeOf k ≤ 1)
      (hp_lead : pderiv k p = C α₁) (hq_lead : pderiv k q = C α₂) :
      (p * q).degreeOf k = 2 := by
    have hle : (p * q).degreeOf k ≤ 2 := (degreeOf_mul_le k p q).trans (Nat.add_le_add hp1 hq1)
    have hge : 2 ≤ (p * q).degreeOf k := by
      have hpd2 : pderiv k (pderiv k (p * q)) = C (2 * α₁ * α₂) := by
        simp only [Derivation.leibniz, smul_eq_mul, hp_lead, hq_lead, map_add, pderiv_C, mul_zero, zero_add]
        rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
      have h2ne : (C (2 * α₁ * α₂) : MvPolynomial (Fin 6) K) ≠ 0 := by
        intro h0
        have := congrArg (eval (0 : Fin 6 → K)) h0
        rw [eval_C, map_zero] at this
        exact mul_ne_zero (mul_ne_zero (by norm_num) hα₁) hα₂ this
      by_contra hlt; push Not at hlt
      have hlt1 : (p * q).degreeOf k ≤ 1 := by omega
      have hpd_deg : (pderiv k (p * q)).degreeOf k = 0 := degreeOf_pderiv_self_eq_zero_bt hlt1
      have hpd2_zero : pderiv k (pderiv k (p * q)) = 0 := by
        ext s; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        have h0 : (pderiv k (p * q)).coeff (s + Finsupp.single k 1) = 0 := by
          by_contra hne
          have := monomial_le_degreeOf k (mem_support_iff.mpr hne)
          rw [hpd_deg, Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
        rw [h0, zero_mul]
      exact h2ne (hpd2.symm.trans hpd2_zero)
    omega
  -- Prove `β = 0` on ALL of `openE` by our 3-line degree-2 kill!
  have hβ_zero (e : Fin 6 → K) (he : eval e openE ≠ 0) (α β : K)
      (hβ : ∀ t : Fin 4 → K,
        let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t r + eval e (starCPolyC ic c₁ c₂ r)) / s
        eval (vec23 e z) W_R = α * eval (vec23 e z) W_B + β * topBForm c₁ c₂ t) :
      β = 0 := by
    have hkill_pair (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) (k : Fin 6)
        (hcoeff_eq : topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
            topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0 =
          topBForm c₁ c₂ (update (update 0 c 1) d 1) - topBForm c₁ c₂ (update 0 c 1) -
            topBForm c₁ c₂ (update 0 d 1) + topBForm c₁ c₂ 0)
        (hcoeff_ne : topBForm c₁ c₂ (update (update 0 a 1) b 1) - topBForm c₁ c₂ (update 0 a 1) -
            topBForm c₁ c₂ (update 0 b 1) + topBForm c₁ c₂ 0 ≠ 0)
        (hP2 : (starLPolyC ic c₁ c₂ a * starLPolyC ic c₁ c₂ b).degreeOf k = 2)
        (hQ0 : (starLPolyC ic c₁ c₂ c * starLPolyC ic c₁ c₂ d).degreeOf k = 0) :
        β = 0 := by
      have hy2_zero : y2CoeffPoly a b W_R = 0 :=
        eq_zero_of_deg2_mul_eq_deg0_mul_le1 (hopp_eq a b c d hab hcd hcoeff_eq) hP2 hQ0
          (degreeOf_y2CoeffPoly_le_one c d hWR_ma k)
      have hm := hmix_val e he α β hβ a b hab
      rw [hR_y2_indep a b hab e he, hy2_zero, map_zero, mul_zero] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_right hcoeff_ne
    -- Helper to bound `degreeOf k` of a linear combination of `X`'s:
    have hdeg_lin0 (P : MvPolynomial (Fin 6) K) (k : Fin 6) (h : P.degreeOf k ≤ 0) : P.degreeOf k = 0 :=
      Nat.eq_zero_of_le_zero h
    rcases hic with rfl | rfl | rfl
    · by_cases hc1 : c₁ ≠ 0
      · refine hkill_pair 0 1 2 3 (by decide) (by decide) 5 (by simp [topBForm, update])
          (by simp [topBForm, update]; exact hc1) ?_ ?_
        · refine hdeg_lin_mul _ _ 5 (-c₁) (-c₁) (neg_ne_zero.mpr hc1) (neg_ne_zero.mpr hc1) ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp [pderiv_X]
          · unfold starLPolyC; simp [pderiv_X]
        · refine hdeg_lin0 _ 5 ((degreeOf_mul_le 5 _ _).trans ?_)
          have h1 : (starLPolyC 0 c₁ c₂ 2).degreeOf 5 ≤ 0 := by
            unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          have h2 : (starLPolyC 0 c₁ c₂ 3).degreeOf 5 ≤ 0 := by
            unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          omega
      · push Not at hc1
        have hc2 : c₂ ≠ 0 := hc.resolve_left (by simp [hc1])
        refine hkill_pair 1 2 0 3 (by decide) (by decide) 2 (by simp [topBForm, update])
          (by simp [topBForm, update, hc1]; exact hc2) ?_ ?_
        · refine hdeg_lin_mul _ _ 2 (-c₂) (-c₂) (neg_ne_zero.mpr hc2) (neg_ne_zero.mpr hc2) ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 2 _ _).trans (max_le ((degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 2 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 2 _ _).trans (max_le ((degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 2 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp [pderiv_X]
          · unfold starLPolyC; simp [pderiv_X]
        · refine hdeg_lin0 _ 2 ((degreeOf_mul_le 2 _ _).trans ?_)
          have h1 : (starLPolyC 0 c₁ c₂ 0).degreeOf 2 ≤ 0 := by
            unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 2 _ _).trans (max_le ((degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 2 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          have h2 : (starLPolyC 0 c₁ c₂ 3).degreeOf 2 ≤ 0 := by
            unfold starLPolyC; simp only [↓reduceIte]
            refine (degreeOf_sub_le 2 _ _).trans (max_le ((degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 2 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          omega
    · by_cases hc1 : c₁ ≠ 0
      · refine hkill_pair 0 1 2 3 (by decide) (by decide) 5 (by simp [topBForm, update])
          (by simp [topBForm, update]; exact hc1) ?_ ?_
        · refine hdeg_lin_mul _ _ 5 (-c₁) (-c₁) (neg_ne_zero.mpr hc1) (neg_ne_zero.mpr hc1) ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X]
          · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X]
        · refine hdeg_lin0 _ 5 ((degreeOf_mul_le 5 _ _).trans ?_)
          have h1 : (starLPolyC 2 c₁ c₂ 2).degreeOf 5 ≤ 0 := by
            unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          have h2 : (starLPolyC 2 c₁ c₂ 3).degreeOf 5 ≤ 0 := by
            unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          omega
      · push Not at hc1
        have hc2 : c₂ ≠ 0 := hc.resolve_left (by simp [hc1])
        refine hkill_pair 0 2 1 3 (by decide) (by decide) 4 (by simp [topBForm, update])
          (by simp [topBForm, update]; exact hc2) ?_ ?_
        · refine hdeg_lin_mul _ _ 4 (c₁ + c₂) (-c₂) (by rw [hc1, zero_add]; exact hc2) (neg_ne_zero.mpr hc2) ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X]
          · unfold starLPolyC; simp [show (2 : Fin 5) ≠ 0 by decide, pderiv_X]
        · refine hdeg_lin0 _ 4 ((degreeOf_mul_le 4 _ _).trans ?_)
          have h1 : (starLPolyC 2 c₁ c₂ 1).degreeOf 4 ≤ 0 := by
            unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          have h2 : (starLPolyC 2 c₁ c₂ 3).degreeOf 4 ≤ 0 := by
            unfold starLPolyC; simp only [show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          omega
    · by_cases hc12 : c₁ + c₂ ≠ 0
      · by_cases hc1 : c₁ ≠ 0
        · refine hkill_pair 0 1 2 3 (by decide) (by decide) 5 (by simp [topBForm, update])
            (by simp [topBForm, update]; exact hc1) ?_ ?_
          · refine hdeg_lin_mul _ _ 5 (c₁ + c₂) (c₁ + c₂) hc12 hc12 ?_ ?_ ?_ ?_
            · unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            · unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            · unfold starLPolyC; simp [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, pderiv_X]
            · unfold starLPolyC; simp [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, pderiv_X]
          · refine hdeg_lin0 _ 5 ((degreeOf_mul_le 5 _ _).trans ?_)
            have h1 : (starLPolyC 4 c₁ c₂ 2).degreeOf 5 ≤ 0 := by
              unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            have h2 : (starLPolyC 4 c₁ c₂ 3).degreeOf 5 ≤ 0 := by
              unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 5 _ _).trans (max_le ((degreeOf_sub_le 5 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 5 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            omega
        · push Not at hc1
          have hc2 : c₂ ≠ 0 := hc.resolve_left (by simp [hc1])
          refine hkill_pair 0 2 1 3 (by decide) (by decide) 4 (by simp [topBForm, update])
            (by simp [topBForm, update]; exact hc2) ?_ ?_
          · refine hdeg_lin_mul _ _ 4 (-c₂) (c₁ + c₂) (neg_ne_zero.mpr hc2) hc12 ?_ ?_ ?_ ?_
            · unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            · unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            · unfold starLPolyC; simp [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, pderiv_X]
            · unfold starLPolyC; simp [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, pderiv_X]
          · refine hdeg_lin0 _ 4 ((degreeOf_mul_le 4 _ _).trans ?_)
            have h1 : (starLPolyC 4 c₁ c₂ 1).degreeOf 4 ≤ 0 := by
              unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            have h2 : (starLPolyC 4 c₁ c₂ 3).degreeOf 4 ≤ 0 := by
              unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
              refine (degreeOf_sub_le 4 _ _).trans (max_le ((degreeOf_sub_le 4 _ _).trans (max_le ?_ ?_)) ?_) <;>
                (refine (degreeOf_mul_le 4 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
            omega
      · push Not at hc12
        have hc2 : c₂ ≠ 0 := by
          intro h2; rw [h2, add_zero] at hc12; exact hc.elim (fun h ↦ h hc12) (fun h ↦ h h2)
        have hc1_eq : c₁ = -c₂ := by linear_combination hc12
        refine hkill_pair 1 3 0 2 (by decide) (by decide) 1 (by simp [topBForm, update])
          (by simp [topBForm, update]; exact hc2) ?_ ?_
        · refine hdeg_lin_mul _ _ 1 (-c₁) (-c₂) (by rw [hc1_eq]; simpa using hc2) (neg_ne_zero.mpr hc2) ?_ ?_ ?_ ?_
          · unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_sub_le 1 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 1 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_sub_le 1 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 1 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          · unfold starLPolyC; simp [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, pderiv_X]
          · unfold starLPolyC; simp [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, pderiv_X]
        · refine hdeg_lin0 _ 1 ((degreeOf_mul_le 1 _ _).trans ?_)
          have h1 : (starLPolyC 4 c₁ c₂ 0).degreeOf 1 ≤ 0 := by
            unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_sub_le 1 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 1 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          have h2 : (starLPolyC 4 c₁ c₂ 2).degreeOf 1 ≤ 0 := by
            unfold starLPolyC; simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide, ↓reduceIte]
            refine (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_sub_le 1 _ _).trans (max_le ?_ ?_)) ?_) <;>
              (refine (degreeOf_mul_le 1 _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]; simp)
          omega
  -- Lift `eval (vec23 e y) W_B * eval (vec23 e y') W_R = eval (vec23 e y') W_B * eval (vec23 e y) W_R` from `openE` to ALL `(e, y, y')`!
  let diff14 : MvPolynomial (Fin 14) K :=
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.castAdd 4 (Fin.natAdd 6 (lagW3Idx v))) else 0) W_B *
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.natAdd 10 (lagW3Idx v)) else 0) W_R -
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.natAdd 10 (lagW3Idx v)) else 0) W_B *
    eval₂ C (fun v ↦ if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
      else if Cube.weight v = 3 then X (Fin.castAdd 4 (Fin.natAdd 6 (lagW3Idx v))) else 0) W_R
  have hdiff14_eval (e : Fin 6 → K) (y y' : Fin 4 → K) :
      eval (Fin.append (Fin.append e y) y') diff14 =
        eval (vec23 e y) W_B * eval (vec23 e y') W_R - eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
    dsimp only [diff14]; simp only [map_sub, map_mul, eval_eval₂_C_kw]
    have h1 (F : MvPolynomial (Vertex 4) K) :
        eval (fun v ↦ eval (Fin.append (Fin.append e y) y')
          (if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
            else if Cube.weight v = 3 then X (Fin.castAdd 4 (Fin.natAdd 6 (lagW3Idx v))) else (0 : MvPolynomial (Fin 14) K))) F =
        eval (vec23 e y) F := by
      congr 2; funext v; unfold vec23
      by_cases h2 : Cube.weight v = 2
      · rw [ite_eq_left h2, ite_eq_left h2, eval_X]
        change Fin.append (Fin.append e y) y' (Fin.castAdd 4 (Fin.castAdd 4 (w2Idx4 v))) = e (w2Idx4 v)
        rw [Fin.append_left, Fin.append_left]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · rw [ite_eq_left h3, ite_eq_left h3, eval_X, Fin.append_left, Fin.append_right]
        · rw [ite_eq_right h3, ite_eq_right h3, map_zero]
    have h2 (F : MvPolynomial (Vertex 4) K) :
        eval (fun v ↦ eval (Fin.append (Fin.append e y) y')
          (if Cube.weight v = 2 then X (Fin.castAdd 8 (w2Idx4 v))
            else if Cube.weight v = 3 then X (Fin.natAdd 10 (lagW3Idx v)) else (0 : MvPolynomial (Fin 14) K))) F =
        eval (vec23 e y') F := by
      congr 2; funext v; unfold vec23
      by_cases h2' : Cube.weight v = 2
      · rw [ite_eq_left h2', ite_eq_left h2', eval_X]
        change Fin.append (Fin.append e y) y' (Fin.castAdd 4 (Fin.castAdd 4 (w2Idx4 v))) = e (w2Idx4 v)
        rw [Fin.append_left, Fin.append_left]
      · rw [ite_eq_right h2', ite_eq_right h2']
        by_cases h3' : Cube.weight v = 3
        · rw [ite_eq_left h3', ite_eq_left h3', eval_X, Fin.append_right]
        · rw [ite_eq_right h3', ite_eq_right h3', map_zero]
    rw [h1 W_B, h2 W_R, h2 W_B, h1 W_R]
  have hdiff14_zero : diff14 = 0 := by
    have hopen14_ne : rename (Fin.castAdd 8) openE ≠ 0 :=
      fun h0 ↦ hopenE_ne (MvPolynomial.rename_injective (Fin.castAdd 8) (Fin.castAdd_injective 6 8) (h0.trans (map_zero _).symm))
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen14_ne fun w hw ↦ ?_
    let e : Fin 6 → K := fun k ↦ w (Fin.castAdd 8 k)
    let y : Fin 4 → K := fun r ↦ w (Fin.castAdd 4 (Fin.natAdd 6 r))
    let y' : Fin 4 → K := fun r ↦ w (Fin.natAdd 10 r)
    have hw_eq : w = Fin.append (Fin.append e y) y' := by
      funext i; refine Fin.addCases (m := 10) (n := 4) (fun a ↦ ?_) (fun r ↦ ?_) i
      · rw [Fin.append_left]; refine Fin.addCases (m := 6) (n := 4) (fun k ↦ ?_) (fun r ↦ ?_) a
        · rw [Fin.append_left]; rfl
        · simp [y, Fin.append_right]
      · simp [y', Fin.append_right]
    rw [hw_eq] at hw ⊢
    rw [eval_rename] at hw
    have hc' : Fin.append (Fin.append e y) y' ∘ Fin.castAdd 8 = e := by
      funext k; change Fin.append (Fin.append e y) y' (Fin.castAdd 4 (Fin.castAdd 4 k)) = e k
      rw [Fin.append_left, Fin.append_left]
    rw [hc'] at hw
    obtain ⟨hL_e, α, β, hβ⟩ := hspan e hw
    have hβ0 : β = 0 := hβ_zero e hw α β hβ
    let ty : Fin 4 → K := fun r ↦ (s * y r - eval e (starCPolyC ic c₁ c₂ r)) / eval e (starLPolyC ic c₁ c₂ r)
    let ty' : Fin 4 → K := fun r ↦ (s * y' r - eval e (starCPolyC ic c₁ c₂ r)) / eval e (starLPolyC ic c₁ c₂ r)
    have hzy : (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * ty r + eval e (starCPolyC ic c₁ c₂ r)) / s) = y := by
      funext r; dsimp only [ty]; rw [mul_div_cancel₀ _ (hL_e r)]; field_simp [hs]; ring
    have hzy' : (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * ty' r + eval e (starCPolyC ic c₁ c₂ r)) / s) = y' := by
      funext r; dsimp only [ty']; rw [mul_div_cancel₀ _ (hL_e r)]; field_simp [hs]; ring
    have h1 := hβ ty; dsimp only at h1; rw [hzy, hβ0, zero_mul, add_zero] at h1
    have h2 := hβ ty'; dsimp only at h2; rw [hzy', hβ0, zero_mul, add_zero] at h2
    rw [hdiff14_eval, h1, h2]; ring
  intro e y y'
  have hev := congrArg (eval (Fin.append (Fin.append e y) y')) hdiff14_zero
  rw [map_zero, hdiff14_eval] at hev
  exact sub_eq_zero.mp hev

/-- Extract `β = 0` from `span_two_on_good_center` whenever `W_B` has `w3Deg ≤ 1`. -/
theorem ratio_indep_y_of_good_center_w3_le1 [CharZero K]
    {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hB_y2_zero : ∀ a b : Fin 4, a ≠ b → ∀ x : Vertex 4 → K, eval x (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)) = 0)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R)
    (hH1 : ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
      eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
        (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t
          (miss2Vert ((ic.succAbove q).succAbove r) (((ic.succAbove q).succAbove r).succAbove a))) / s)) W_B = 0))
    (hH2 : ¬ (∀ (e : Fin 6 → K) (u : K),
      eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * u + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B = 0)) :
    ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
  have hH1' : ∀ q : Fin 4, ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t ∧
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun r ↦ starEtaC ic e t (miss2Vert m (m.succAbove r))) / s
      eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
        (fun r ↦ ζ ((ic.succAbove q).succAbove r))) W_B ≠ 0 := fun q ↦ by
    have h := hH1 q; push Not at h; exact h
  have hH2' : ∃ (e : Fin 6 → K) (t₀ : Fin 4 → K), (∀ q : Fin 4, nullPlane c₁ c₂ q t₀) ∧
      topBForm c₁ c₂ t₀ = 0 ∧
      eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * t₀ r + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B ≠ 0 := by
    push Not at hH2; obtain ⟨e, u, hu⟩ := hH2
    refine ⟨e, fun _ ↦ u, fun q ↦ nullPlane_const c₁ c₂ u q, by simp [topBForm]; ring, hu⟩
  obtain ⟨openE, hopenE_ne, hspan⟩ := span_two_on_good_center hic hc hs hWB_ma hWR_ma hcross hH1' hH2'
  exact ratio_indep_y_of_span_two_w3_le1 hic hc hs hWB_ma hWR_ma hB_y2_zero hopenE_ne hspan


/-- Helper: `degreeOf k` of `p * q` equals `2` when both linear factors have nonzero `k`-derivative. -/
theorem degreeOf_lin_mul_eq_two [CharZero K] {p q : MvPolynomial (Fin 6) K} {k : Fin 6}
    {α₁ α₂ : K} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hp1 : p.degreeOf k ≤ 1) (hq1 : q.degreeOf k ≤ 1)
    (hp_lead : pderiv k p = C α₁) (hq_lead : pderiv k q = C α₂) :
    (p * q).degreeOf k = 2 := by
  have hle : (p * q).degreeOf k ≤ 2 := (degreeOf_mul_le k p q).trans (Nat.add_le_add hp1 hq1)
  have hge : 2 ≤ (p * q).degreeOf k := by
    have hpd2 : pderiv k (pderiv k (p * q)) = C (2 * α₁ * α₂) := by
      simp only [Derivation.leibniz, smul_eq_mul, hp_lead, hq_lead, map_add, pderiv_C, mul_zero, zero_add]
      rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
    have h2ne : (C (2 * α₁ * α₂) : MvPolynomial (Fin 6) K) ≠ 0 := by
      intro h0
      have := congrArg (eval (0 : Fin 6 → K)) h0
      rw [eval_C, map_zero] at this
      exact mul_ne_zero (mul_ne_zero (by norm_num) hα₁) hα₂ this
    by_contra hlt; push Not at hlt
    have hlt1 : (p * q).degreeOf k ≤ 1 := by omega
    have hpd_deg : (pderiv k (p * q)).degreeOf k = 0 := degreeOf_pderiv_self_eq_zero_bt hlt1
    have hpd2_zero : pderiv k (pderiv k (p * q)) = 0 := by
      ext s; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have h0 : (pderiv k (p * q)).coeff (s + Finsupp.single k 1) = 0 := by
        by_contra hne
        have := monomial_le_degreeOf k (mem_support_iff.mpr hne)
        rw [hpd_deg, Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
      rw [h0, zero_mul]
    exact h2ne (hpd2.symm.trans hpd2_zero)
  omega

end

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero.KleinNZ
