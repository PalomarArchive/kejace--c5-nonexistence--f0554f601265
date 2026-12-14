/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparseW3

/-!
# World II S2Z Sparse Survivors — Complete All-`W₃` (`|W₃| = 4`) Closure

This file unconditionally eliminates **ALL 1,024** all-`W₃` gradient supports (`∀ q : Fin 4, g q ≠ 0`,
arbitrary `c : Fin 4 → K` on `W₁`, arbitrary `a : Fin 6 → K` on `W₂`, BOTH `∑ g ≠ 0` and `∑ g = 0`)
inside `Sing` (`HypWorldIIS2FifthSingPerturbed K`), with **ZERO** `FlatBot` dependency!

## Architecture
1. For `c = 0` (`W₁ = 0`, 64 supports), we dispatch directly to
   `World2S2ZSparseW3.false_of_allW3_w1Zero_of_sing`.
2. For `c ≠ 0` (`∃ p : Fin 4, c p ≠ 0`, 960 supports):
   - `tauUp` on `embedEdge x` still equals `embed10 (A10Mat g i x)` (weight `< 3` vanishes on
     `embedEdge`), so `surj_all`, `T10` closure, `vw2Vec`, and `w1Lift` all hold identically!
   - `sing5V k` (`k : Fin 5`) yields `vc1Vec g c k j i ∈ U` (`i, j ≠ k`) and
     `Pi.single bot4V 1 + embed10 (vc1Vec g c 0 1 0) ∈ kerImgClosure`.
   - From ANY `c p ≠ 0`, `vc1Vec` immediately places `sC0 g` or `sC5 g` into `U`.
   - Explicit rational `T10`-identities show `sC0 g ∈ U ∨ sC5 g ∈ U` forces EITHER `seedS31 g ∈ U`
     (hence `H9 ⊆ U`, giving a `w3Cov15_bot` hyperplane or full 15D!) OR the single alternating
     point `g = (g₀, -g₀, g₀, -g₀)` with ALL 5 basis vectors of `span{e10 0..5} ∩ ker(uCov10)` in `U`.
   - At `g = (g₀, -g₀, g₀, -g₀)`:
     * `c 0 + c 1 ≠ 0 ∨ c 2 + c 3 ≠ 0` gives `e10 6 ∈ U → seedS30 g ∈ U → Full 15D`.
     * `c 1 = -c 0 ∧ c 3 = -c 2 ∧ c 0 ≠ c 2` gives `e10 2 ∈ U → e10 0..5 ∈ U`, plus
       `a 0 ≠ 0 ∨ a 3 ≠ 0 ∨ a 5 ≠ 0 ∨ a 1 + a 2 + a 4 ≠ 0` → `seedS31 g ∈ U`, else ALL 11
       weight-`≤ 2` vectors lie in `kerImgClosure` (`W₂`-free kill!).
     * `c = (c₀, -c₀, c₀, -c₀)` and `a ≠ 0`: same `vw2Vec` branch (`seedS31 g ∈ U` or `WtLe2`).
     * `c = (c₀, -c₀, c₀, -c₀)` and `a = 0`: ALL 4 `singV p ∈ kerImgClosure`,
       `embed10 (e10 0 + e10 1) ∈ kerImgClosure`, and
       `Pi.single bot4V 1 + (c₀ / g₀) • Pi.single (w2V 0) 1 ∈ kerImgClosure`.
       Using individual translation-invariance of coprime homogeneous `(H₀, L₀)`, pulling back along
       `X 0 ↦ X (w2V 0) - C (c₀ / g₀) * X bot4V` yields coprime multiaffine `(p, r)` in `K[Fin 10]`
       invariant under `e10 0 + e10 1`, ruling out `P2AltPoly`, and leaving only `P1Poly` (killed
       via `w3Cov15_bot g (-c₀ * g₀) 0` + `false_of_dr_sum_eq_of_three_w3_ne_zero`) or constant
       (killed via exact order induction on `topAt c Q` + `hDr_ne`)!

## Exports
- `kerImgClosure_allW3_w1NeZero_classify`: complete 4-outcome classification for `|W₃| = 4, W₁ ≠ 0`.
- `false_of_allW3_of_sing`: unconditional `False` for ALL 1,024 `|W₃| = 4` supports inside `Sing`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.CubeType
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. Basic `tauUp` / `surj` / `T10` / `vw2Vec` / `cSpill` / `vc1Vec` for General `(c, a, g)` -/

/-- The 5 weight-1 vertices of the 5-cube. -/
private def sing5V_aw (k : Fin 5) : Vertex 5 := fun l ↦ decide (l = k)

private theorem wt_sing5V_aw (k : Fin 5) : Cube.weight (sing5V_aw k) = 1 := by revert k; decide
private theorem ins_true_bot4V_aw (m : Fin 5) : Fin.insertNth m true bot4V = sing5V_aw m := by
  revert m; decide
private theorem sing5V_inj_aw : Function.Injective sing5V_aw := by decide
private theorem ins_true_ne_sing5V_aw (m : Fin 5) (v : Vertex 4) (hv : v ≠ bot4V) (k : Fin 5) :
    Fin.insertNth m true v ≠ sing5V_aw k := by
  revert m v hv k; decide
private theorem ins_false_singV_wt_aw (m : Fin 5) (p : Fin 4) :
    Cube.weight (Fin.insertNth m false (singV p)) = 1 := by revert m p; decide
private theorem ins_false_w2V_wt_aw (m : Fin 5) (r : Fin 6) :
    Cube.weight (Fin.insertNth m false (w2V r)) = 2 := by revert m r; decide
private theorem ins_false_lagW3_wt_aw (m : Fin 5) (p : Fin 4) :
    Cube.weight (Fin.insertNth m false (lagW3 p)) = 3 := by revert m p; decide
private theorem ins_true_wt_aw (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m true v) = Cube.weight v + 1 := by revert m v; decide
private theorem v4_cases_ne_top_aw (v : Vertex 4) (hvt : v ≠ top4V) :
    v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) := by
  revert v hvt; decide
private theorem bot4V_not_w23_aw : Cube.weight bot4V ≠ 2 ∧ Cube.weight bot4V ≠ 3 := by decide
private theorem singV_not_w23_aw (p : Fin 4) :
    Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3 := by revert p; decide
private theorem top4V_not_w23_aw : Cube.weight top4V ≠ 2 ∧ Cube.weight top4V ≠ 3 := by decide
private theorem bot4V_ne_singV_aw (p : Fin 4) : bot4V ≠ singV p := by revert p; decide
private theorem bot4V_ne_w23V_aw (k : Fin 10) : bot4V ≠ w23V k := by revert k; decide
private theorem singV_ne_w23V_aw (p : Fin 4) (k : Fin 10) : singV p ≠ w23V k := by revert p k; decide
private theorem singV_inj_aw : Function.Injective singV := by decide
private theorem bot4V_ne_lagW3_aw (q : Fin 4) : bot4V ≠ lagW3 q := by revert q; decide
private theorem singV_ne_lagW3_aw (p q : Fin 4) : singV p ≠ lagW3 q := by revert p q; decide
private theorem w23V_zero_ne_lagW3_aw (q : Fin 4) : w23V 0 ≠ lagW3 q := by revert q; decide
private theorem lagW3_eq_w23V_aw (q : Fin 4) : lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := by
  fin_cases q <;> rfl
private theorem edgeV_eq_ins_w2V_aw (i : Fin 5) (r : Fin 6) :
    ∃ k : Fin 10, Fin.insertNth i true (w2V r) = edgeV k := by revert i r; decide
private theorem edgeV_eq_ins_lagW3_aw (m : Fin 5) (p : Fin 4) :
    ∃ k : Fin 10, Fin.insertNth m false (lagW3 p) = edgeV k := by revert m p; decide
private theorem wt_v4_le4_aw (v : Vertex 4) : Cube.weight v ≤ 4 := by revert v; decide
private theorem eq_top4V_of_wt4_aw (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide
private theorem eq_bot4V_of_wt0_aw (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide
private theorem eq_lagW3_of_wt3_aw (v : Vertex 4) (h : Cube.weight v = 3) :
    ∃ q : Fin 4, v = lagW3 q := by revert v h; decide
private theorem eq_singV_of_wt1_aw (v : Vertex 4) (h : Cube.weight v = 1) :
    ∃ p : Fin 4, v = singV p := by revert v h; decide
private theorem eq_w2V_of_wt2_aw (v : Vertex 4) (h : Cube.weight v = 2) :
    ∃ r : Fin 6, v = w2V r := by revert v h; decide

private theorem tauUp_of_wt_lt_three {R : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {η : Vertex 5 → K} {i : Fin 5} {v : Vertex 4} (hv : Cube.weight v < 3) :
    tauUp R b η i v = η (Fin.insertNth i true v) := by
  unfold tauUp
  have hlt : Cube.weight (Fin.insertNth i true v) < 4 := by rw [ins_true_wt_aw]; omega
  exact ite_eq_left hlt

private theorem kerImgClosure_step_mem {S : Finset (Fin 5)} {R : MvPolynomial (Vertex 4) K}
    {b : InitialData 4 K} {j i : Fin 5} (hj : j ∈ S) (hi : i ∈ S) (η : Vertex 5 → K)
    (hη : tauUp R b η j ∈ kerImgClosure S R b) :
    tauUp R b η i ∈ kerImgClosure S R b := by
  obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hη
  refine mem_kerImgClosure_iff.mpr ⟨n + 1, ?_⟩
  rw [kerImgStep]
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
    (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)))
  exact ⟨η, hn, rfl⟩

private theorem insertNth_removeNth_of_eq_aw {m : Fin 5} {u₅ : Vertex 5} (h : u₅ m = true) :
    Fin.insertNth m true (Fin.removeNth m u₅) = u₅ := by
  revert m u₅ h; decide

private theorem wt_singV_lt3_aw (p : Fin 4) : Cube.weight (singV p) < 3 := by revert p; decide
private theorem wt_w2V_eq2_aw (r : Fin 6) : Cube.weight (w2V r) = 2 := by revert r; decide
private theorem ins_true_singV_wt_ne3_aw (i : Fin 5) (p : Fin 4) :
    Cube.weight (Fin.insertNth i true (singV p) : Vertex 5) ≠ 3 := by revert i p; decide
private theorem ins_true_bot4V_wt1_aw (i : Fin 5) :
    Cube.weight (Fin.insertNth i true bot4V : Vertex 5) = 1 ∧
      (Fin.insertNth i true bot4V : Vertex 5) i = true := by revert i; decide
private theorem ins_true_singV_not_wt1_aw (i : Fin 5) (p : Fin 4) :
    ¬ (Cube.weight (Fin.insertNth i true (singV p) : Vertex 5) = 1 ∧
      (Fin.insertNth i true (singV p) : Vertex 5) i = true) := by revert i p; decide
private theorem ins_true_singV_wt2_aw (i : Fin 5) (p : Fin 4) :
    Cube.weight (Fin.insertNth i true (singV p) : Vertex 5) = 2 ∧
      (Fin.insertNth i true (singV p) : Vertex 5) i = true := by revert i p; decide
private theorem wt_ins_false_eq_aw (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by revert m v; decide
private theorem wt_ins_false_top4V_aw (m : Fin 5) :
    Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by revert m; decide

/-- General covector `w3Cov15_bot g d₀ d`: `bot4V ↦ d₀`, `singV p ↦ d p`, `w23V k ↦ uCov10 g k`,
`top4V ↦ 0`. -/
def w3Cov15_bot (g : Fin 4 → K) (d₀ : K) (d : Fin 4 → K) : Vertex 4 → K :=
  d₀ • (Pi.single bot4V (1 : K) : Vertex 4 → K) +
  (∑ p : Fin 4, d p • (Pi.single (singV p) (1 : K) : Vertex 4 → K)) +
  embed10 (uCov10 g)

private theorem w3Cov15_bot_top (g : Fin 4 → K) (d₀ : K) (d : Fin 4 → K) :
    w3Cov15_bot g d₀ d top4V = 0 := by
  unfold w3Cov15_bot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    embed10_apply_of_not_w23 _ top4V_not_w23_aw, add_zero]
  rw [Pi.single_eq_of_ne (by decide : top4V ≠ bot4V), mul_zero, zero_add]
  exact Finset.sum_eq_zero fun p _ ↦ by
    rw [Pi.single_eq_of_ne (show top4V ≠ singV p by revert p; decide), mul_zero]

private theorem w3Cov15_bot_bot (g : Fin 4 → K) (d₀ : K) (d : Fin 4 → K) :
    w3Cov15_bot g d₀ d bot4V = d₀ := by
  unfold w3Cov15_bot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_eq_same,
    mul_one, embed10_apply_of_not_w23 _ bot4V_not_w23_aw, add_zero]
  have h0 : ∑ p : Fin 4, d p * (Pi.single (singV p) (1 : K) : Vertex 4 → K) bot4V = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [Pi.single_eq_of_ne (bot4V_ne_singV_aw p), mul_zero]
  rw [h0, add_zero]

private theorem w3Cov15_bot_singV (g : Fin 4 → K) (d₀ : K) (d : Fin 4 → K) (p : Fin 4) :
    w3Cov15_bot g d₀ d (singV p) = d p := by
  unfold w3Cov15_bot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    embed10_apply_of_not_w23 _ (singV_not_w23_aw p), add_zero]
  rw [Pi.single_eq_of_ne (bot4V_ne_singV_aw p).symm, mul_zero, zero_add, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    rw [Pi.single_eq_of_ne (fun h ↦ hqp (singV_inj_aw h.symm)), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ p) hm

private theorem w3Cov15_bot_w23V (g : Fin 4 → K) (d₀ : K) (d : Fin 4 → K) (k : Fin 10) :
    w3Cov15_bot g d₀ d (w23V k) = uCov10 g k := by
  unfold w3Cov15_bot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, embed10_apply_w23V]
  rw [Pi.single_eq_of_ne (bot4V_ne_w23V_aw k).symm, mul_zero, zero_add]
  have h0 : ∑ p : Fin 4, d p * (Pi.single (singV p) (1 : K) : Vertex 4 → K) (w23V k) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [Pi.single_eq_of_ne (singV_ne_w23V_aw p k).symm, mul_zero]
  rw [h0, zero_add]

private theorem w3Cov15_bot_lagW3 (g : Fin 4 → K) (d₀ : K) (d : Fin 4 → K) (q : Fin 4) :
    w3Cov15_bot g d₀ d (lagW3 q) = g q := by
  rw [lagW3_eq_w23V_aw q, w3Cov15_bot_w23V]; fin_cases q <;> rfl

private theorem sum_w3Cov15_bot_eq (g : Fin 4 → K) (d₀ : K) (d : Fin 4 → K) (w : Vertex 4 → K) :
    ∑ v : Vertex 4, w3Cov15_bot g d₀ d v * w v =
      d₀ * w bot4V + (∑ p : Fin 4, d p * w (singV p)) + ∑ k : Fin 10, uCov10 g k * w (w23V k) := by
  classical
  let s0 : Finset (Vertex 4) := {bot4V}
  let s1 : Finset (Vertex 4) := Finset.univ.image singV
  let s23 : Finset (Vertex 4) := Finset.univ.image w23V
  have hdisj01 : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]; intro v hv0 hv1
    rw [Finset.mem_singleton] at hv0; subst hv0
    rcases Finset.mem_image.mp hv1 with ⟨p, _, hp⟩; exact bot4V_ne_singV_aw p hp.symm
  have hdisj01_23 : Disjoint (s0 ∪ s1) s23 := by
    rw [Finset.disjoint_left]; intro v hv01 hv23
    rcases Finset.mem_image.mp hv23 with ⟨k, _, rfl⟩
    rcases Finset.mem_union.mp hv01 with hv0 | hv1
    · rw [Finset.mem_singleton] at hv0; exact bot4V_ne_w23V_aw k hv0.symm
    · rcases Finset.mem_image.mp hv1 with ⟨p, _, hp⟩; exact singV_ne_w23V_aw p k hp
  have hsub : (s0 ∪ s1) ∪ s23 ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun v _ hnot ↦ by
    by_cases hvt : v = top4V
    · subst hvt; rw [w3Cov15_bot_top, zero_mul]
    · exfalso; apply hnot
      rcases v4_cases_ne_top_aw v hvt with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))]
  rw [Finset.sum_union hdisj01_23, Finset.sum_union hdisj01, Finset.sum_singleton, w3Cov15_bot_bot]
  congr 1
  · congr 1
    rw [Finset.sum_image (fun a _ b _ h ↦ singV_inj_aw h)]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [w3Cov15_bot_singV]
  · rw [Finset.sum_image (fun a _ b _ h ↦ w23V_injective h)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [w3Cov15_bot_w23V]

private def insTrueW2Idx_aw : Fin 5 → Fin 6 → Fin 10
  | 0, 0 => 4 | 0, 1 => 5 | 0, 2 => 6 | 0, 3 => 7 | 0, 4 => 8 | 0, 5 => 9
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 7 | 1, 4 => 8 | 1, 5 => 9
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => 5 | 2, 4 => 6 | 2, 5 => 9
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 3 | 3, 3 => 4 | 3, 4 => 6 | 3, 5 => 8
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 4 | 4, 4 => 5 | 4, 5 => 7

private theorem ins_true_w2V_eq_edgeV_aw (i : Fin 5) (r : Fin 6) :
    Fin.insertNth i true (w2V r) = edgeV (insTrueW2Idx_aw i r) := by
  revert i r; decide

private theorem tauUp_embedEdge_eq_w123 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (x : Fin 10 → K) (i : Fin 5) :
    tauUp R b (embedEdge x) i = embed10 (A10Mat g i x) := by
  funext v
  by_cases hvt : v = top4V
  · subst hvt; rw [tauUp_top, embed10_apply_of_not_w23 _ top4V_not_w23_aw]
  · rcases v4_cases_ne_top_aw v hvt with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
    · rw [tauUp_of_wt_lt_three (by decide), embedEdge_apply_of_wt_ne3 x (by rw [ins_true_wt_aw]; decide),
        embed10_apply_of_not_w23 _ bot4V_not_w23_aw]
    · rw [tauUp_of_wt_lt_three (wt_singV_lt3_aw p),
        embedEdge_apply_of_wt_ne3 x (ins_true_singV_wt_ne3_aw i p),
        embed10_apply_of_not_w23 _ (singV_not_w23_aw p)]
    · rw [embed10_apply_w23V]
      by_cases hk : k.1 < 6
      · set r : Fin 6 := ⟨k.1, hk⟩
        have hw : w23V k = w2V r := by fin_cases k <;> dsimp only at hk ⊢ <;> first | rfl | omega
        rw [hw, tauUp_of_wt_lt_three (by rw [wt_w2V_eq2_aw]; decide),
          ins_true_w2V_eq_edgeV_aw i r, embedEdge_apply_edgeV]
        fin_cases i <;> fin_cases k <;> dsimp only [r, insTrueW2Idx_aw, A10Mat] at hk ⊢ <;> first | rfl | omega
      · set q : Fin 4 := ⟨k.1 - 6, by omega⟩
        have hw : w23V k = lagW3 q := by fin_cases k <;> dsimp only at hk ⊢ <;> first | rfl | omega
        rw [hw, hW123]
        have h0c : ∑ p : Fin 4, c p * embedEdge x (Fin.insertNth (i.succAbove q) false (singV p)) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            rw [embedEdge_apply_of_wt_ne3 x (by rw [ins_false_singV_wt_aw]; decide), mul_zero]
        have h0a : ∑ r : Fin 6, a r * embedEdge x (Fin.insertNth (i.succAbove q) false (w2V r)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            rw [embedEdge_apply_of_wt_ne3 x (by rw [ins_false_w2V_wt_aw]; decide), mul_zero]
        rw [h0c, h0a, zero_add, zero_add]
        have hterm (p : Fin 4) :
            embedEdge x (Fin.insertNth (i.succAbove q) false (lagW3 p)) =
              x (insFalseW3Idx (i.succAbove q) p) := by
          rw [ins_false_lagW3_eq_edgeV, embedEdge_apply_edgeV]
        simp_rw [hterm, Fin.sum_univ_four]
        have hA : ∀ (i' : Fin 5) (q' : Fin 4),
            g 0 * x (insFalseW3Idx (i'.succAbove q') 0) +
            g 1 * x (insFalseW3Idx (i'.succAbove q') 1) +
            g 2 * x (insFalseW3Idx (i'.succAbove q') 2) +
            g 3 * x (insFalseW3Idx (i'.succAbove q') 3) =
            A10Mat g i' x ⟨q'.1 + 6, by omega⟩ := by
          intro i' q'; fin_cases i' <;> fin_cases q' <;> rfl
        rw [hA i q]
        have hk_eq : (⟨q.1 + 6, by omega⟩ : Fin 10) = k := Fin.ext (by dsimp only [q]; omega)
        rw [hk_eq]

private theorem surj_all_of_allW3_w123 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (i : Fin 5) (w : Vertex 4 → K) :
    ∃ η : Vertex 5 → K, ∀ v : Vertex 4, v ≠ top4V → tauUp R b η i v = w v := by
  let η₁₂ : Vertex 5 → K := fun S ↦
    if Cube.weight S = 1 ∧ S i = true then w bot4V
    else if Cube.weight S = 2 ∧ S i = true then w (Fin.removeNth i S)
    else 0
  let w_rem : Fin 10 → K := fun k ↦ w (w23V k) - tauUp R b η₁₂ i (w23V k)
  let η : Vertex 5 → K := η₁₂ + embedEdge (A10MatInv g i w_rem)
  refine ⟨η, fun v hv ↦ ?_⟩
  have hadd : tauUp R b η i v = tauUp R b η₁₂ i v + tauUp R b (embedEdge (A10MatInv g i w_rem)) i v := by
    have := congrFun ((tauUpLin R b i).map_add η₁₂ (embedEdge (A10MatInv g i w_rem))) v
    exact this
  rw [hadd, tauUp_embedEdge_eq_w123 R b c a g hW123, A10Mat_A10MatInv hg i w_rem]
  rcases v4_cases_ne_top_aw v hv with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
  · rw [embed10_apply_of_not_w23 _ bot4V_not_w23_aw, add_zero, tauUp_of_wt_lt_three (by decide)]
    dsimp only [η₁₂]
    rw [ite_eq_left (ins_true_bot4V_wt1_aw i)]
  · rw [embed10_apply_of_not_w23 _ (singV_not_w23_aw p), add_zero,
      tauUp_of_wt_lt_three (wt_singV_lt3_aw p)]
    dsimp only [η₁₂]
    rw [ite_eq_right (ins_true_singV_not_wt1_aw i p), ite_eq_left (ins_true_singV_wt2_aw i p),
      Fin.removeNth_insertNth]
  · rw [embed10_apply_w23V]; dsimp only [w_rem]; ring

private theorem T10_mem_of_w123 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {v : Fin 10 → K} (hv : embed10 v ∈ kerImgClosure Finset.univ R b) (i j : Fin 5) :
    embed10 (T10 g i j v) ∈ kerImgClosure Finset.univ R b := by
  have hstep : tauUp R b (embedEdge (A10MatInv g j v)) i ∈ kerImgClosure Finset.univ R b := by
    refine kerImgClosure_step_mem (Finset.mem_univ j) (Finset.mem_univ i)
      (embedEdge (A10MatInv g j v)) ?_
    rw [tauUp_embedEdge_eq_w123 R b c a g hW123, A10Mat_A10MatInv hg j v]; exact hv
  rwa [tauUp_embedEdge_eq_w123 R b c a g hW123] at hstep

/-- `W₁` spill onto `W₃` produced by `Pi.single (sing5V_aw k) 1` on face `i`. -/
private def cSpillQ (c : Fin 4 → K) (k i : Fin 5) (q : Fin 4) : K :=
  ∑ p : Fin 4, if Fin.insertNth (i.succAbove q) false (singV p) = sing5V_aw k then c p else 0

private def cSpill (c : Fin 4 → K) (k i : Fin 5) : Fin 10 → K :=
  ![0, 0, 0, 0, 0, 0, cSpillQ c k i 0, cSpillQ c k i 1, cSpillQ c k i 2, cSpillQ c k i 3]

private def vc1Vec (g c : Fin 4 → K) (k j i : Fin 5) : Fin 10 → K :=
  cSpill c k i - T10 g i j (cSpill c k j)

private def cSpillIdx (k i : Fin 5) (q : Fin 4) : Option (Fin 4) :=
  if Fin.insertNth (i.succAbove q) false (singV 0) = sing5V_aw k then some 0
  else if Fin.insertNth (i.succAbove q) false (singV 1) = sing5V_aw k then some 1
  else if Fin.insertNth (i.succAbove q) false (singV 2) = sing5V_aw k then some 2
  else if Fin.insertNth (i.succAbove q) false (singV 3) = sing5V_aw k then some 3
  else none

private theorem cSpillIdx_iff (k i : Fin 5) (q : Fin 4) (p : Fin 4) :
    Fin.insertNth (i.succAbove q) false (singV p) = sing5V_aw k ↔ cSpillIdx k i q = some p := by
  revert k i q p; decide

private theorem cSpillQ_eq_idx (c : Fin 4 → K) (k i : Fin 5) (q : Fin 4) :
    cSpillQ c k i q = (cSpillIdx k i q).elim 0 c := by
  unfold cSpillQ
  cases h : cSpillIdx k i q with
  | none =>
    refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun heq ↦ ?_
    have := (cSpillIdx_iff k i q p).mp heq; rw [h] at this; cases this
  | some p₀ =>
    rw [Finset.sum_eq_single p₀]
    · exact ite_eq_left ((cSpillIdx_iff k i q p₀).mpr h)
    · intro p _ hp; exact ite_eq_right fun heq ↦
        hp (Option.some.inj (((cSpillIdx_iff k i q p).mp heq).symm.trans h))
    · intro hm; exact absurd (Finset.mem_univ p₀) hm

private theorem cSpill_eq_aw (c : Fin 4 → K) (k i : Fin 5) (o0 o1 o2 o3 : Option (Fin 4))
    (h0 : cSpillIdx k i 0 = o0) (h1 : cSpillIdx k i 1 = o1)
    (h2 : cSpillIdx k i 2 = o2) (h3 : cSpillIdx k i 3 = o3) :
    cSpill c k i = ![0, 0, 0, 0, 0, 0, o0.elim 0 c, o1.elim 0 c, o2.elim 0 c, o3.elim 0 c] := by
  funext t; fin_cases t <;> simp [cSpill, cSpillQ_eq_idx, h0, h1, h2, h3]

private def w3SpillIdx (u₅ : Vertex 5) (i : Fin 5) (q : Fin 4) : Option (Fin 6) :=
  if Fin.insertNth (i.succAbove q) false (w2V 0) = u₅ then some 0
  else if Fin.insertNth (i.succAbove q) false (w2V 1) = u₅ then some 1
  else if Fin.insertNth (i.succAbove q) false (w2V 2) = u₅ then some 2
  else if Fin.insertNth (i.succAbove q) false (w2V 3) = u₅ then some 3
  else if Fin.insertNth (i.succAbove q) false (w2V 4) = u₅ then some 4
  else if Fin.insertNth (i.succAbove q) false (w2V 5) = u₅ then some 5
  else none

private theorem w3SpillIdx_iff (u₅ : Vertex 5) (i : Fin 5) (q : Fin 4) (r : Fin 6) :
    Fin.insertNth (i.succAbove q) false (w2V r) = u₅ ↔ w3SpillIdx u₅ i q = some r := by
  revert u₅ i q r; decide

private theorem w3SpillQ_eq_idx (a : Fin 6 → K) (u₅ : Vertex 5) (i : Fin 5) (q : Fin 4) :
    w3SpillQ a u₅ i q = (w3SpillIdx u₅ i q).elim 0 a := by
  unfold w3SpillQ
  cases h : w3SpillIdx u₅ i q with
  | none =>
    refine Finset.sum_eq_zero fun r _ ↦ by
      simp only [decide_eq_true_eq]
      exact ite_eq_right fun heq ↦ by
        have := (w3SpillIdx_iff u₅ i q r).mp heq; rw [h] at this; cases this
  | some r₀ =>
    rw [Finset.sum_eq_single r₀]
    · simp only [decide_eq_true_eq]; exact ite_eq_left ((w3SpillIdx_iff u₅ i q r₀).mpr h)
    · intro r _ hr; simp only [decide_eq_true_eq]
      exact ite_eq_right fun heq ↦
        hr (Option.some.inj (((w3SpillIdx_iff u₅ i q r).mp heq).symm.trans h))
    · intro hm; exact absurd (Finset.mem_univ r₀) hm

private theorem w3Spill_eq_aw (a : Fin 6 → K) (u₅ : Vertex 5) (i : Fin 5)
    (o0 o1 o2 o3 : Option (Fin 6))
    (h0 : w3SpillIdx u₅ i 0 = o0) (h1 : w3SpillIdx u₅ i 1 = o1)
    (h2 : w3SpillIdx u₅ i 2 = o2) (h3 : w3SpillIdx u₅ i 3 = o3) :
    w3Spill a u₅ i = ![0, 0, 0, 0, 0, 0, o0.elim 0 a, o1.elim 0 a, o2.elim 0 a, o3.elim 0 a] := by
  funext t; fin_cases t <;> simp [w3Spill, w3SpillQ_eq_idx, h0, h1, h2, h3]

private theorem tauUp_sing5V_eq_w123 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (k m : Fin 5) :
    tauUp R b (Pi.single (sing5V_aw k) (1 : K)) m =
      (if m = k then (Pi.single bot4V (1 : K) : Vertex 4 → K) else 0) + embed10 (cSpill c k m) := by
  funext v
  by_cases hvt : v = top4V
  · subst hvt
    rw [tauUp_top, Pi.add_apply, embed10_apply_of_not_w23 _ top4V_not_w23_aw, add_zero]
    split_ifs <;> simp [show top4V ≠ bot4V by decide]
  · rcases v4_cases_ne_top_aw v hvt with rfl | ⟨p, rfl⟩ | ⟨t, rfl⟩
    · rw [tauUp_of_wt_lt_three (by decide), ins_true_bot4V_aw, Pi.add_apply,
        embed10_apply_of_not_w23 _ bot4V_not_w23_aw, add_zero]
      by_cases hmk : m = k
      · subst hmk; simp
      · rw [ite_eq_right hmk, Pi.zero_apply,
          Pi.single_eq_of_ne (fun h ↦ hmk (sing5V_inj_aw h))]
    · rw [tauUp_of_wt_lt_three (wt_singV_lt3_aw p), Pi.add_apply,
        embed10_apply_of_not_w23 _ (singV_not_w23_aw p), add_zero]
      rw [Pi.single_eq_of_ne (ins_true_ne_sing5V_aw m (singV p) (bot4V_ne_singV_aw p).symm k)]
      split_ifs <;> simp [Ne.symm (bot4V_ne_singV_aw p)]
    · rw [Pi.add_apply, embed10_apply_w23V]
      have h0b : (if m = k then (Pi.single bot4V (1 : K) : Vertex 4 → K) else 0) (w23V t) = 0 := by
        split_ifs <;> simp [Ne.symm (bot4V_ne_w23V_aw t)]
      rw [h0b, zero_add]
      have hlag (q : Fin 4) : tauUp R b (Pi.single (sing5V_aw k) (1 : K)) m (lagW3 q) = cSpillQ c k m q := by
        rw [hW123]
        have h0a : ∑ r : Fin 6, a r * (Pi.single (sing5V_aw k) (1 : K) : Vertex 5 → K)
            (Fin.insertNth (m.succAbove q) false (w2V r)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            rw [Pi.single_eq_of_ne (fun h ↦ by
              have := congrArg Cube.weight h; rw [ins_false_w2V_wt_aw, wt_sing5V_aw] at this; omega),
              mul_zero]
        have h0g : ∑ p : Fin 4, g p * (Pi.single (sing5V_aw k) (1 : K) : Vertex 5 → K)
            (Fin.insertNth (m.succAbove q) false (lagW3 p)) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            rw [Pi.single_eq_of_ne (fun h ↦ by
              have := congrArg Cube.weight h; rw [ins_false_lagW3_wt_aw, wt_sing5V_aw] at this; omega),
              mul_zero]
        rw [h0a, h0g, add_zero, add_zero]
        unfold cSpillQ
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases heq : Fin.insertNth (m.succAbove q) false (singV p) = sing5V_aw k
        · rw [heq, Pi.single_eq_same, mul_one, ite_eq_left rfl]
        · rw [Pi.single_eq_of_ne heq, mul_zero, ite_eq_right heq]
      fin_cases t
      all_goals
        first
        | (dsimp only [w23V, cSpill]; rw [tauUp_of_wt_lt_three (by decide)]
           rw [Pi.single_eq_of_ne (ins_true_ne_sing5V_aw m _ (by decide) k)]; rfl)
        | (dsimp only [w23V, cSpill, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; exact hlag _)

private theorem vc1Vec_mem_of_w123 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {k j i : Fin 5} (hjk : j ≠ k) (hik : i ≠ k) :
    embed10 (vc1Vec g c k j i) ∈ kerImgClosure Finset.univ R b := by
  let η : Vertex 5 → K := Pi.single (sing5V_aw k) (1 : K) - embedEdge (A10MatInv g j (cSpill c k j))
  have hker : tauUp R b η j = 0 := by
    have hsub := (tauUpLin R b j).map_sub (Pi.single (sing5V_aw k) (1 : K))
      (embedEdge (A10MatInv g j (cSpill c k j)))
    change tauUp R b η j = tauUp R b (Pi.single (sing5V_aw k) (1 : K)) j -
      tauUp R b (embedEdge (A10MatInv g j (cSpill c k j))) j at hsub
    rw [hsub, tauUp_sing5V_eq_w123 R b c a g hW123, ite_eq_right hjk, zero_add,
      tauUp_embedEdge_eq_w123 R b c a g hW123, A10Mat_A10MatInv hg j, sub_self]
  have him : tauUp R b η i = embed10 (vc1Vec g c k j i) := by
    have hsub := (tauUpLin R b i).map_sub (Pi.single (sing5V_aw k) (1 : K))
      (embedEdge (A10MatInv g j (cSpill c k j)))
    change tauUp R b η i = tauUp R b (Pi.single (sing5V_aw k) (1 : K)) i -
      tauUp R b (embedEdge (A10MatInv g j (cSpill c k j))) i at hsub
    rw [hsub, tauUp_sing5V_eq_w123 R b c a g hW123, ite_eq_right hik, zero_add,
      tauUp_embedEdge_eq_w123 R b c a g hW123, ← embed10_sub]; rfl
  rw [← him]
  exact kerImgClosure_step_mem (Finset.mem_univ j) (Finset.mem_univ i) η
    (by rw [hker]; exact Submodule.zero_mem _)

private theorem bot4VLift_mem_of_w123 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    (Pi.single bot4V (1 : K) : Vertex 4 → K) + embed10 (vc1Vec g c 0 1 0) ∈
      kerImgClosure Finset.univ R b := by
  let η : Vertex 5 → K := Pi.single (sing5V_aw 0) (1 : K) - embedEdge (A10MatInv g 1 (cSpill c 0 1))
  have hker : tauUp R b η 1 = 0 := by
    have hsub := (tauUpLin R b 1).map_sub (Pi.single (sing5V_aw 0) (1 : K))
      (embedEdge (A10MatInv g 1 (cSpill c 0 1)))
    change tauUp R b η 1 = tauUp R b (Pi.single (sing5V_aw 0) (1 : K)) 1 -
      tauUp R b (embedEdge (A10MatInv g 1 (cSpill c 0 1))) 1 at hsub
    rw [hsub, tauUp_sing5V_eq_w123 R b c a g hW123, ite_eq_right (by decide : (1 : Fin 5) ≠ 0),
      zero_add, tauUp_embedEdge_eq_w123 R b c a g hW123, A10Mat_A10MatInv hg 1, sub_self]
  have him : tauUp R b η 0 = (Pi.single bot4V (1 : K) : Vertex 4 → K) + embed10 (vc1Vec g c 0 1 0) := by
    have hsub := (tauUpLin R b 0).map_sub (Pi.single (sing5V_aw 0) (1 : K))
      (embedEdge (A10MatInv g 1 (cSpill c 0 1)))
    change tauUp R b η 0 = tauUp R b (Pi.single (sing5V_aw 0) (1 : K)) 0 -
      tauUp R b (embedEdge (A10MatInv g 1 (cSpill c 0 1))) 0 at hsub
    rw [hsub, tauUp_sing5V_eq_w123 R b c a g hW123, ite_eq_left rfl,
      tauUp_embedEdge_eq_w123 R b c a g hW123, add_sub_assoc, ← embed10_sub]; rfl
  rw [← him]
  exact kerImgClosure_step_mem (Finset.mem_univ 1) (Finset.mem_univ 0) η
    (by rw [hker]; exact Submodule.zero_mem _)

/-- `W₂` spill and `vw2Vec`/`w1Lift` also hold identically for arbitrary `(c, a, g)`! -/
private theorem tauUp_w2_eq_w123 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {u₅ : Vertex 5} (hu2 : Cube.weight u₅ = 2) (m : Fin 5) :
    tauUp R b (Pi.single u₅ (1 : K)) m =
      (if u₅ m = true then (Pi.single (Fin.removeNth m u₅) (1 : K) : Vertex 4 → K) else 0) +
      embed10 (w3Spill a u₅ m) := by
  funext v
  by_cases hvt : v = top4V
  · subst hvt
    rw [tauUp_top, Pi.add_apply, embed10_apply_of_not_w23 _ top4V_not_w23_aw, add_zero]
    split_ifs with h
    · have hne : top4V ≠ Fin.removeNth m u₅ := fun heq ↦ by
        have hwt : Cube.weight (Fin.insertNth m true (Fin.removeNth m u₅)) = 5 := by
          rw [← heq, ins_true_wt_aw]; decide
        rw [insertNth_removeNth_of_eq_aw h] at hwt; omega
      simp [Pi.single_eq_of_ne hne]
    · rfl
  · rcases v4_cases_ne_top_aw v hvt with rfl | ⟨p, rfl⟩ | ⟨t, rfl⟩
    · rw [tauUp_of_wt_lt_three (by decide), Pi.add_apply,
        embed10_apply_of_not_w23 _ bot4V_not_w23_aw, add_zero]
      rw [Pi.single_eq_of_ne (fun h ↦ by
        have := congrArg Cube.weight h; rw [ins_true_wt_aw, hu2] at this; simp [show Cube.weight bot4V = 0 by decide] at this)]
      split_ifs with h
      · have hne : bot4V ≠ Fin.removeNth m u₅ := fun heq ↦ by
          have hwt : Cube.weight (Fin.insertNth m true (Fin.removeNth m u₅)) = 1 := by
            rw [← heq, ins_true_wt_aw]; decide
          rw [insertNth_removeNth_of_eq_aw h] at hwt; omega
        simp [Pi.single_eq_of_ne hne]
      · rfl
    · rw [tauUp_of_wt_lt_three (wt_singV_lt3_aw p), Pi.add_apply,
        embed10_apply_of_not_w23 _ (singV_not_w23_aw p), add_zero]
      by_cases hm : u₅ m = true
      · rw [ite_eq_left hm]
        by_cases heq : singV p = Fin.removeNth m u₅
        · rw [heq, insertNth_removeNth_of_eq_aw hm, Pi.single_eq_same, Pi.single_eq_same]
        · have hne : Fin.insertNth m true (singV p) ≠ u₅ := fun h ↦ heq (by
            have := congrArg (Fin.removeNth m) h; rwa [Fin.removeNth_insertNth] at this)
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne heq]
      · rw [ite_eq_right hm, Pi.zero_apply]
        have hne : Fin.insertNth m true (singV p) ≠ u₅ := fun h ↦ hm (by
          have := congrFun h m; rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at this; exact this.symm)
        simp [Pi.single_eq_of_ne hne]
    · rw [Pi.add_apply, embed10_apply_w23V]
      have h0b : (if u₅ m = true then (Pi.single (Fin.removeNth m u₅) (1 : K) : Vertex 4 → K) else 0) (w23V t) = 0 := by
        split_ifs with h
        · have hne : w23V t ≠ Fin.removeNth m u₅ := fun heq ↦ by
            have hwt : Cube.weight (Fin.insertNth m true (Fin.removeNth m u₅)) = Cube.weight (w23V t) + 1 := by
              rw [← heq, ins_true_wt_aw]
            rw [insertNth_removeNth_of_eq_aw h, hu2] at hwt
            rcases wt_w23V t with h2 | h3 <;> omega
          simp [Pi.single_eq_of_ne hne]
        · rfl
      rw [h0b, zero_add]
      have hlag (q : Fin 4) : tauUp R b (Pi.single u₅ (1 : K)) m (lagW3 q) = w3SpillQ a u₅ m q := by
        rw [hW123]
        have h0c : ∑ p : Fin 4, c p * (Pi.single u₅ (1 : K) : Vertex 5 → K)
            (Fin.insertNth (m.succAbove q) false (singV p)) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            rw [Pi.single_eq_of_ne (fun h ↦ by
              have := congrArg Cube.weight h; rw [ins_false_singV_wt_aw, hu2] at this; omega),
              mul_zero]
        have h0g : ∑ p : Fin 4, g p * (Pi.single u₅ (1 : K) : Vertex 5 → K)
            (Fin.insertNth (m.succAbove q) false (lagW3 p)) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by
            rw [Pi.single_eq_of_ne (fun h ↦ by
              have := congrArg Cube.weight h; rw [ins_false_lagW3_wt_aw, hu2] at this; omega),
              mul_zero]
        rw [h0c, h0g, zero_add, add_zero]
        unfold w3SpillQ
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases heq : Fin.insertNth (m.succAbove q) false (w2V r) = u₅
        · rw [heq, Pi.single_eq_same, mul_one]; simp
        · rw [Pi.single_eq_of_ne heq, mul_zero]; simp [heq]
      fin_cases t
      all_goals
        first
        | (dsimp only [w23V, w3Spill]; rw [tauUp_of_wt_lt_three (by decide)]
           rw [Pi.single_eq_of_ne (fun h ↦ by
             have := congrArg Cube.weight h; rw [ins_true_wt_aw, hu2, wt_w2V_eq2_aw] at this; omega)]; rfl)
        | (dsimp only [w23V, w3Spill, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; exact hlag _)

private theorem vw2Vec_mem_of_w123 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {u₅ : Vertex 5} (hu2 : Cube.weight u₅ = 2) {j i : Fin 5}
    (hj : u₅ j = false) (hi : u₅ i = false) :
    embed10 (vw2Vec g a u₅ j i) ∈ kerImgClosure Finset.univ R b := by
  let η : Vertex 5 → K := Pi.single u₅ (1 : K) - embedEdge (A10MatInv g j (w3Spill a u₅ j))
  have hker : tauUp R b η j = 0 := by
    have hsub := (tauUpLin R b j).map_sub (Pi.single u₅ (1 : K))
      (embedEdge (A10MatInv g j (w3Spill a u₅ j)))
    change tauUp R b η j = tauUp R b (Pi.single u₅ (1 : K)) j -
      tauUp R b (embedEdge (A10MatInv g j (w3Spill a u₅ j))) j at hsub
    rw [hsub, tauUp_w2_eq_w123 R b c a g hW123 hu2, if_neg (by simp [hj]), zero_add,
      tauUp_embedEdge_eq_w123 R b c a g hW123, A10Mat_A10MatInv hg j, sub_self]
  have him : tauUp R b η i = embed10 (vw2Vec g a u₅ j i) := by
    have hsub := (tauUpLin R b i).map_sub (Pi.single u₅ (1 : K))
      (embedEdge (A10MatInv g j (w3Spill a u₅ j)))
    change tauUp R b η i = tauUp R b (Pi.single u₅ (1 : K)) i -
      tauUp R b (embedEdge (A10MatInv g j (w3Spill a u₅ j))) i at hsub
    rw [hsub, tauUp_w2_eq_w123 R b c a g hW123 hu2, if_neg (by simp [hi]), zero_add,
      tauUp_embedEdge_eq_w123 R b c a g hW123, ← embed10_sub]; rfl
  rw [← him]
  exact kerImgClosure_step_mem (Finset.mem_univ j) (Finset.mem_univ i) η
    (by rw [hker]; exact Submodule.zero_mem _)

private theorem w1Lift_mem_of_w123 (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {u₅ : Vertex 5} (hu2 : Cube.weight u₅ = 2) {j i : Fin 5}
    (hj : u₅ j = false) (hi : u₅ i = true) :
    (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K) + embed10 (vw2Vec g a u₅ j i) ∈
      kerImgClosure Finset.univ R b := by
  let η : Vertex 5 → K := Pi.single u₅ (1 : K) - embedEdge (A10MatInv g j (w3Spill a u₅ j))
  have hker : tauUp R b η j = 0 := by
    have hsub := (tauUpLin R b j).map_sub (Pi.single u₅ (1 : K))
      (embedEdge (A10MatInv g j (w3Spill a u₅ j)))
    change tauUp R b η j = tauUp R b (Pi.single u₅ (1 : K)) j -
      tauUp R b (embedEdge (A10MatInv g j (w3Spill a u₅ j))) j at hsub
    rw [hsub, tauUp_w2_eq_w123 R b c a g hW123 hu2, if_neg (by simp [hj]), zero_add,
      tauUp_embedEdge_eq_w123 R b c a g hW123, A10Mat_A10MatInv hg j, sub_self]
  have him : tauUp R b η i = (Pi.single (Fin.removeNth i u₅) (1 : K) : Vertex 4 → K) +
      embed10 (vw2Vec g a u₅ j i) := by
    have hsub := (tauUpLin R b i).map_sub (Pi.single u₅ (1 : K))
      (embedEdge (A10MatInv g j (w3Spill a u₅ j)))
    change tauUp R b η i = tauUp R b (Pi.single u₅ (1 : K)) i -
      tauUp R b (embedEdge (A10MatInv g j (w3Spill a u₅ j))) i at hsub
    rw [hsub, tauUp_w2_eq_w123 R b c a g hW123 hu2, if_pos hi,
      tauUp_embedEdge_eq_w123 R b c a g hW123, add_sub_assoc, ← embed10_sub]; rfl
  rw [← him]
  exact kerImgClosure_step_mem (Finset.mem_univ j) (Finset.mem_univ i) η
    (by rw [hker]; exact Submodule.zero_mem _)

/-! ### 2. Exact Symbolic `sC0` / `sC5` → `seedS31` or Alternating `g` Classification -/

private def sC0 (g : Fin 4 → K) : Fin 10 → K := ![1, 1, 0, 0, 0, 0, g 1 + g 2, 0, 0, 0]
private def sC5 (g : Fin 4 → K) : Fin 10 → K := ![0, 0, 0, 0, 1, 1, 0, 0, 0, g 1 + g 2]
private def sC1Aux (g : Fin 4 → K) : Fin 10 → K := ![0, 0, 1, 0, 1, 0, 0, 0, 0, g 0 + g 1]
private def sC2Aux (g : Fin 4 → K) : Fin 10 → K := ![0, 1, 1, 0, 0, 0, g 2 + g 3, 0, 0, 0]

private theorem sC0_or_sC5_of_c_ne_zero {g c : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (U : Submodule K (Fin 10 → K))
    (hT : ∀ i j : Fin 5, ∀ v ∈ U, T10 g i j v ∈ U)
    (hvc : ∀ (k j i : Fin 5), j ≠ k → i ≠ k → vc1Vec g c k j i ∈ U)
    (hc_ne : ∃ p : Fin 4, c p ≠ 0) :
    sC0 g ∈ U ∨ sC5 g ∈ U := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  obtain ⟨p, hp⟩ := hc_ne
  fin_cases p
  · have hp0 : c 0 ≠ 0 := hp
    right
    have heq : vc1Vec g c 0 3 4 = -(c 0 / g 2) • sC5 g := by
      unfold vc1Vec
      rw [cSpill_eq_aw c 0 4 none (some 0) (some 0) (some 0) (by decide) (by decide) (by decide) (by decide),
        cSpill_eq_aw c 0 3 none (some 0) (some 0) (some 0) (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;>
        (dsimp [T10, A10Mat, A10MatInv, sC5]; (try field_simp [h0, h1, h2, h3]); try ring)
    have hmem : -(c 0 / g 2) • sC5 g ∈ U := heq ▸ hvc 0 3 4 (by decide) (by decide)
    have hsc : (-(c 0 / g 2))⁻¹ • (-(c 0 / g 2) • sC5 g) ∈ U := U.smul_mem _ hmem
    rwa [inv_smul_smul₀ (neg_ne_zero.mpr (div_ne_zero hp0 h2))] at hsc
  · have hp1 : c 1 ≠ 0 := hp
    left
    have heq1 : vc1Vec g c 2 3 4 = -(c 1 / g 2) • sC1Aux g := by
      unfold vc1Vec
      rw [cSpill_eq_aw c 2 4 (some 1) (some 1) none (some 2) (by decide) (by decide) (by decide) (by decide),
        cSpill_eq_aw c 2 3 (some 1) (some 1) none (some 2) (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;>
        (dsimp [T10, A10Mat, A10MatInv, sC1Aux]; (try field_simp [h0, h1, h2, h3]); try ring)
    have hs1 : sC1Aux g ∈ U := by
      have hmem : -(c 1 / g 2) • sC1Aux g ∈ U := heq1 ▸ hvc 2 3 4 (by decide) (by decide)
      have hsc : (-(c 1 / g 2))⁻¹ • (-(c 1 / g 2) • sC1Aux g) ∈ U := U.smul_mem _ hmem
      rwa [inv_smul_smul₀ (neg_ne_zero.mpr (div_ne_zero hp1 h2))] at hsc
    have heq2 : T10 g 4 0 (sC1Aux g) = -(g 3 / g 0) • sC0 g := by
      funext k; fin_cases k <;>
        (dsimp [T10, A10Mat, A10MatInv, sC1Aux, sC0]; (try field_simp [h0, h1, h2, h3]); try ring)
    have hmem2 : -(g 3 / g 0) • sC0 g ∈ U := heq2 ▸ hT 4 0 _ hs1
    have hsc2 : (-(g 3 / g 0))⁻¹ • (-(g 3 / g 0) • sC0 g) ∈ U := U.smul_mem _ hmem2
    rwa [inv_smul_smul₀ (neg_ne_zero.mpr (div_ne_zero h3 h0))] at hsc2
  · have hp2 : c 2 ≠ 0 := hp
    right
    have heq1 : vc1Vec g c 2 0 1 = -(c 2 / g 0) • sC2Aux g := by
      unfold vc1Vec
      rw [cSpill_eq_aw c 2 1 (some 1) none (some 2) (some 2) (by decide) (by decide) (by decide) (by decide),
        cSpill_eq_aw c 2 0 (some 1) none (some 2) (some 2) (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;>
        (dsimp [T10, A10Mat, A10MatInv, sC2Aux]; (try field_simp [h0, h1, h2, h3]); try ring)
    have hs2 : sC2Aux g ∈ U := by
      have hmem : -(c 2 / g 0) • sC2Aux g ∈ U := heq1 ▸ hvc 2 0 1 (by decide) (by decide)
      have hsc : (-(c 2 / g 0))⁻¹ • (-(c 2 / g 0) • sC2Aux g) ∈ U := U.smul_mem _ hmem
      rwa [inv_smul_smul₀ (neg_ne_zero.mpr (div_ne_zero hp2 h0))] at hsc
    have heq2 : T10 g 0 4 (sC2Aux g) = -(g 0 / g 3) • sC5 g := by
      funext k; fin_cases k <;>
        (dsimp [T10, A10Mat, A10MatInv, sC2Aux, sC5]; (try field_simp [h0, h1, h2, h3]); try ring)
    have hmem2 : -(g 0 / g 3) • sC5 g ∈ U := heq2 ▸ hT 0 4 _ hs2
    have hsc2 : (-(g 0 / g 3))⁻¹ • (-(g 0 / g 3) • sC5 g) ∈ U := U.smul_mem _ hmem2
    rwa [inv_smul_smul₀ (neg_ne_zero.mpr (div_ne_zero h0 h3))] at hsc2
  · have hp3 : c 3 ≠ 0 := hp
    left
    have heq : vc1Vec g c 4 0 1 = -(c 3 / g 0) • sC0 g := by
      unfold vc1Vec
      rw [cSpill_eq_aw c 4 1 (some 3) (some 3) (some 3) none (by decide) (by decide) (by decide) (by decide),
        cSpill_eq_aw c 4 0 (some 3) (some 3) (some 3) none (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;>
        (dsimp [T10, A10Mat, A10MatInv, sC0]; (try field_simp [h0, h1, h2, h3]); try ring)
    have hmem : -(c 3 / g 0) • sC0 g ∈ U := heq ▸ hvc 4 0 1 (by decide) (by decide)
    have hsc : (-(c 3 / g 0))⁻¹ • (-(c 3 / g 0) • sC0 g) ∈ U := U.smul_mem _ hmem
    rwa [inv_smul_smul₀ (neg_ne_zero.mpr (div_ne_zero hp3 h0))] at hsc

set_option maxHeartbeats 1200000 in
private theorem seedS31_or_altW2Ker_of_sC0 {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (U : Submodule K (Fin 10 → K))
    (hT : ∀ i j : Fin 5, ∀ v ∈ U, T10 g i j v ∈ U)
    (hsC0 : sC0 g ∈ U) :
    seedS31 g ∈ U ∨
    ((g 1 = -g 0 ∧ g 2 = g 0 ∧ g 3 = -g 0) ∧ e10 1 + e10 2 ∈ U) := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  by_cases hdet : g 0 * g 2 - g 1 ^ 2 ≠ 0
  · left
    have heq : sC0 g - T10 g 2 1 (sC0 g) + (g 1 / g 0) • T10 g 0 2 (sC0 g) =
        ((g 0 * g 2 - g 1 ^ 2) / (g 1 * g 2)) • seedS30 g := by
      funext k; fin_cases k <;>
        (dsimp [sC0, T10, A10Mat, A10MatInv, seedS30]; (try field_simp [h0, h1, h2, h3]); try ring)
    have hmem : ((g 0 * g 2 - g 1 ^ 2) / (g 1 * g 2)) • seedS30 g ∈ U :=
      heq ▸ U.add_mem (U.sub_mem hsC0 (hT 2 1 _ hsC0)) (U.smul_mem _ (hT 0 2 _ hsC0))
    have h30 : seedS30 g ∈ U := by
      have hsc := U.smul_mem (((g 0 * g 2 - g 1 ^ 2) / (g 1 * g 2))⁻¹) hmem
      rwa [inv_smul_smul₀ (div_ne_zero hdet (mul_ne_zero h1 h2))] at hsc
    exact seedS31_mem_of_seedS30 hg U hT h30
  · push Not at hdet
    have hg2 : g 2 = g 1 ^ 2 / g 0 := by field_simp [h0]; linear_combination hdet
    let v12 : Fin 10 → K := sC0 g + T10 g 0 4 (sC0 g) - T10 g 1 4 (sC0 g)
    have hv12_mem : v12 ∈ U := U.sub_mem (U.add_mem hsC0 (hT 0 4 _ hsC0)) (hT 1 4 _ hsC0)
    have hv12_eq : v12 = ![0, 1, -(g 1 ^ 2 / (g 0 * g 3)), 0, 0, 0, 0, 0, 0, 0] := by
      funext k; fin_cases k <;>
        (dsimp [v12, sC0, T10, A10Mat, A10MatInv]; (try simp only [hg2]); (try field_simp [h0, h1, h2, h3]); try ring)
    by_cases h01 : g 0 + g 1 ≠ 0
    · left
      let v01 : Fin 10 → K := T10 g 1 4 v12 - T10 g 0 4 v12
      have hv01_mem : v01 ∈ U := U.sub_mem (hT 1 4 _ hv12_mem) (hT 0 4 _ hv12_mem)
      have heq : sC0 g + (g 1 / g 0) • v01 - ((g 0 ^ 2 * g 3 - g 1 ^ 3) / (g 0 ^ 2 * g 3)) • v12 =
          ((g 0 + g 1) / g 0) • seedS0 g := by
        funext k; fin_cases k <;>
          (dsimp [v01]; rw [hv12_eq]; dsimp [sC0, T10, A10Mat, A10MatInv, seedS0];
           (try simp only [hg2]); (try field_simp [h0, h1, h2, h3]); try ring)
      have hmem : ((g 0 + g 1) / g 0) • seedS0 g ∈ U :=
        heq ▸ U.sub_mem (U.add_mem hsC0 (U.smul_mem _ hv01_mem)) (U.smul_mem _ hv12_mem)
      have hs0 : seedS0 g ∈ U := by
        have hsc := U.smul_mem (((g 0 + g 1) / g 0)⁻¹) hmem
        rwa [inv_smul_smul₀ (div_ne_zero h01 h0)] at hsc
      exact seedS31_mem_of_seedS0 hg U hT hs0
    · push Not at h01
      have hg1 : g 1 = -g 0 := by linear_combination h01
      have hg2' : g 2 = g 0 := by rw [hg2, hg1]; field_simp [h0]
      by_cases h03 : g 0 + g 3 ≠ 0
      · left
        let v35 : Fin 10 → K := T10 g 0 2 v12 - (g 0 / g 3) • (T10 g 4 0 v12 - T10 g 4 2 v12)
        have hv35_mem : v35 ∈ U :=
          U.sub_mem (hT 0 2 _ hv12_mem) (U.smul_mem _ (U.sub_mem (hT 4 0 _ hv12_mem) (hT 4 2 _ hv12_mem)))
        have heq : (g 0 / g 3) • v35 + T10 g 0 3 v12 = -((g 0 + g 3) / g 3) • seedS31 g := by
          funext k; fin_cases k <;>
            (dsimp [v35]; rw [hv12_eq]; dsimp [T10, A10Mat, A10MatInv, seedS31];
             (try simp only [hg1, hg2']); (try field_simp [h0, h1, h2, h3]); try ring)
        have hmem : -((g 0 + g 3) / g 3) • seedS31 g ∈ U :=
          heq ▸ U.add_mem (U.smul_mem _ hv35_mem) (hT 0 3 _ hv12_mem)
        have hsc := U.smul_mem ((-((g 0 + g 3) / g 3))⁻¹) hmem
        rwa [inv_smul_smul₀ (neg_ne_zero.mpr (div_ne_zero h03 h3))] at hsc
      · push Not at h03
        have hg3 : g 3 = -g 0 := by linear_combination h03
        refine Or.inr ⟨⟨hg1, hg2', hg3⟩, ?_⟩
        have he12 : v12 = e10 1 + e10 2 := by
          rw [hv12_eq]
          funext k; fin_cases k <;>
            (dsimp [e10]; (try simp only [hg1, hg3]); (try field_simp [h0]); try ring)
        rwa [← he12]

set_option maxHeartbeats 1200000 in
private theorem seedS31_or_altW2Ker_of_sC5 {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (U : Submodule K (Fin 10 → K))
    (hT : ∀ i j : Fin 5, ∀ v ∈ U, T10 g i j v ∈ U)
    (hsC5 : sC5 g ∈ U) :
    seedS31 g ∈ U ∨
    ((g 1 = -g 0 ∧ g 2 = g 0 ∧ g 3 = -g 0) ∧ e10 1 + e10 2 ∈ U) := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  by_cases hdet : g 1 * g 3 - g 2 ^ 2 ≠ 0
  · left
    have heq : sC5 g - T10 g 2 3 (sC5 g) + (g 2 / g 3) • T10 g 4 2 (sC5 g) =
        ((g 1 * g 3 - g 2 ^ 2) / (g 1 * g 2)) • seedS31 g := by
      funext k; fin_cases k <;>
        (dsimp [sC5, T10, A10Mat, A10MatInv, seedS31]; (try field_simp [h0, h1, h2, h3]); try ring)
    have hmem : ((g 1 * g 3 - g 2 ^ 2) / (g 1 * g 2)) • seedS31 g ∈ U :=
      heq ▸ U.add_mem (U.sub_mem hsC5 (hT 2 3 _ hsC5)) (U.smul_mem _ (hT 4 2 _ hsC5))
    have hsc := U.smul_mem (((g 1 * g 3 - g 2 ^ 2) / (g 1 * g 2))⁻¹) hmem
    rwa [inv_smul_smul₀ (div_ne_zero hdet (mul_ne_zero h1 h2))] at hsc
  · push Not at hdet
    have hg1 : g 1 = g 2 ^ 2 / g 3 := by field_simp [h3]; linear_combination hdet
    let w34 : Fin 10 → K := sC5 g + T10 g 4 0 (sC5 g) - T10 g 3 0 (sC5 g)
    have hw34_mem : w34 ∈ U := U.sub_mem (U.add_mem hsC5 (hT 4 0 _ hsC5)) (hT 3 0 _ hsC5)
    have hw34_eq : w34 = ![0, 0, -(g 2 ^ 2 / (g 0 * g 3)), 0, 1, 0, 0, 0, 0, 0] := by
      funext k; fin_cases k <;>
        (dsimp [w34, sC5, T10, A10Mat, A10MatInv]; (try simp only [hg1]); (try field_simp [h0, h1, h2, h3]); try ring)
    by_cases h23 : g 2 + g 3 ≠ 0
    · left
      let w45 : Fin 10 → K := T10 g 3 0 w34 - T10 g 4 0 w34
      have hw45_mem : w45 ∈ U := U.sub_mem (hT 3 0 _ hw34_mem) (hT 4 0 _ hw34_mem)
      have heq : sC5 g + (g 2 / g 3) • w45 - ((g 0 * g 3 ^ 2 - g 2 ^ 3) / (g 0 * g 3 ^ 2)) • w34 =
          ((g 2 + g 3) / g 3) • seedS51 g := by
        funext k; fin_cases k <;>
          (dsimp [w45]; rw [hw34_eq]; dsimp [sC5, T10, A10Mat, A10MatInv, seedS51];
           (try simp only [hg1]); (try field_simp [h0, h1, h2, h3]); try ring)
      have hmem : ((g 2 + g 3) / g 3) • seedS51 g ∈ U :=
        heq ▸ U.sub_mem (U.add_mem hsC5 (U.smul_mem _ hw45_mem)) (U.smul_mem _ hw34_mem)
      have hs51 : seedS51 g ∈ U := by
        have hsc := U.smul_mem (((g 2 + g 3) / g 3)⁻¹) hmem
        rwa [inv_smul_smul₀ (div_ne_zero h23 h3)] at hsc
      exact seedS31_mem_of_seedS51 hg U hT hs51
    · push Not at h23
      have hg3 : g 3 = -g 2 := by linear_combination h23
      have hg1' : g 1 = -g 2 := by rw [hg1, hg3]; field_simp [h2]
      by_cases h02 : g 0 - g 2 ≠ 0
      · left
        let u03 : Fin 10 → K := (g 2 / g 0) • (T10 g 0 4 w34 - T10 g 0 2 w34) + T10 g 4 2 w34
        have hu03_mem : u03 ∈ U :=
          U.add_mem (U.smul_mem _ (U.sub_mem (hT 0 4 _ hw34_mem) (hT 0 2 _ hw34_mem))) (hT 4 2 _ hw34_mem)
        have heq : T10 g 4 1 w34 - (g 2 / g 0) • u03 = -((g 0 - g 2) / g 0) • seedS30 g := by
          funext k; fin_cases k <;>
            (dsimp [u03]; rw [hw34_eq]; dsimp [T10, A10Mat, A10MatInv, seedS30];
             (try simp only [hg1', hg3]); (try field_simp [h0, h1, h2, h3]); try ring)
        have hmem : -((g 0 - g 2) / g 0) • seedS30 g ∈ U :=
          heq ▸ U.sub_mem (hT 4 1 _ hw34_mem) (U.smul_mem _ hu03_mem)
        have h30 : seedS30 g ∈ U := by
          have hsc := U.smul_mem ((-((g 0 - g 2) / g 0))⁻¹) hmem
          rwa [inv_smul_smul₀ (neg_ne_zero.mpr (div_ne_zero h02 h0))] at hsc
        exact seedS31_mem_of_seedS30 hg U hT h30
      · push Not at h02
        have hg2' : g 2 = g 0 := by linear_combination -h02
        have hg1'' : g 1 = -g 0 := by rw [hg1', hg2']
        have hg3'' : g 3 = -g 0 := by rw [hg3, hg2']
        refine Or.inr ⟨⟨hg1'', hg2', hg3''⟩, ?_⟩
        have he24 : w34 = e10 2 + e10 4 := by
          rw [hw34_eq]
          funext k; fin_cases k <;>
            (dsimp [e10]; (try simp only [hg2', hg3'']); (try field_simp [h0]); try ring)
        have he12 : T10 g 0 3 w34 = e10 1 + e10 2 := by
          rw [he24]
          funext k; fin_cases k <;>
            (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1'', hg2', hg3'']); (try field_simp [h0]); try ring)
        exact he12 ▸ hT 0 3 _ hw34_mem

set_option maxHeartbeats 1200000 in
/-- At the alternating point `g = (g₀, -g₀, g₀, -g₀)`, `e10 1 + e10 2 ∈ U` generates all 5
basis vectors of `span{e10 0..5} ∩ ker(uCov10)`, and any `e10 6 ∈ U` yields `seedS31 g ∈ U`. -/
private theorem altW2Ker_basis {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (hg1 : g 1 = -g 0) (hg2 : g 2 = g 0) (hg3 : g 3 = -g 0)
    (U : Submodule K (Fin 10 → K))
    (hT : ∀ i j : Fin 5, ∀ v ∈ U, T10 g i j v ∈ U)
    (he12 : e10 1 + e10 2 ∈ U) :
    e10 0 + e10 1 ∈ U ∧ e10 2 + e10 4 ∈ U ∧ e10 3 + e10 4 ∈ U ∧ -e10 3 + e10 5 ∈ U := by
  have h0 := hg 0
  have h01 : T10 g 1 4 (e10 1 + e10 2) - T10 g 0 4 (e10 1 + e10 2) = e10 0 + e10 1 := by
    funext k; fin_cases k <;>
      (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
  have h24 : T10 g 3 0 (e10 1 + e10 2) = e10 2 + e10 4 := by
    funext k; fin_cases k <;>
      (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
  have h34 : -T10 g 0 2 (e10 1 + e10 2) = e10 3 + e10 4 := by
    funext k; fin_cases k <;>
      (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
  have h35 : T10 g 0 3 (e10 1 + e10 2) = -e10 3 + e10 5 := by
    funext k; fin_cases k <;>
      (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
  exact ⟨h01 ▸ U.sub_mem (hT 1 4 _ he12) (hT 0 4 _ he12),
    h24 ▸ hT 3 0 _ he12, h34 ▸ U.neg_mem (hT 0 2 _ he12), h35 ▸ hT 0 3 _ he12⟩

set_option maxHeartbeats 1200000 in
private theorem seedS31_of_e10_6_alt {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (hg1 : g 1 = -g 0) (hg2 : g 2 = g 0) (hg3 : g 3 = -g 0)
    (U : Submodule K (Fin 10 → K))
    (hT : ∀ i j : Fin 5, ∀ v ∈ U, T10 g i j v ∈ U)
    (he12 : e10 1 + e10 2 ∈ U) (he6 : e10 6 ∈ U) :
    seedS31 g ∈ U := by
  have h0 := hg 0
  obtain ⟨h01, h24, h34, _⟩ := altW2Ker_basis hg hg1 hg2 hg3 U hT he12
  have heq : g 0 • (T10 g 2 0 (e10 6) - e10 6) -
      ((e10 0 + e10 1) - (e10 1 + e10 2) + (e10 2 + e10 4) - (e10 3 + e10 4)) = seedS30 g := by
    funext k; fin_cases k <;>
      (dsimp [T10, A10Mat, A10MatInv, e10, seedS30]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
  have h30 : seedS30 g ∈ U :=
    heq ▸ U.sub_mem (U.smul_mem _ (U.sub_mem (hT 2 0 _ he6) he6))
      (U.sub_mem (U.add_mem (U.sub_mem h01 he12) h24) h34)
  exact seedS31_mem_of_seedS30 hg U hT h30

set_option maxHeartbeats 1500000 in
/-- **Complete 4-Outcome `kerImgClosure` Classification for `|W₃| = 4, W₁ ≠ 0`:**
For ANY `c ≠ 0, a, g` (`∀ q, g q ≠ 0`), `kerImgClosure Finset.univ R b` falls into one of:
1. `Full`: all 15D (`e top4V = 0 → e ∈ kerImgClosure`), OR
2. `Cov`: `∃ d₀ d, ker(w3Cov15_bot g d₀ d) ⊆ kerImgClosure`, OR
3. `WtLe2`: all 11 weight-`≤ 2` vectors lie in `kerImgClosure`, OR
4. `AltExact`: `g = (g₀, -g₀, g₀, -g₀)`, `a = 0`, `c = (c₀, -c₀, c₀, -c₀)` (`c₀ ≠ 0`), with
   `Pi.single (singV p) 1 ∈ kerImgClosure`, `embed10 (e10 0 + e10 1) ∈ kerImgClosure`, and
   `Pi.single bot4V 1 + (c 0 / g 0) • Pi.single (w2V 0) 1 ∈ kerImgClosure`! -/
theorem kerImgClosure_allW3_w1NeZero_classify (R : MvPolynomial (Vertex 4) K)
    (b : InitialData 4 K) (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K)
    (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hc_ne : ∃ p : Fin 4, c p ≠ 0) :
    (∀ e : Vertex 4 → K, e top4V = 0 → e ∈ kerImgClosure Finset.univ R b) ∨
    (∃ (d₀ : K) (d : Fin 4 → K), ∀ e : Vertex 4 → K, e top4V = 0 →
      (∑ r : Vertex 4, w3Cov15_bot g d₀ d r * e r = 0) → e ∈ kerImgClosure Finset.univ R b) ∨
    (∀ e : Vertex 4 → K, e top4V = 0 → (∀ q : Fin 4, e (lagW3 q) = 0) →
      e ∈ kerImgClosure Finset.univ R b) ∨
    ((g 1 = -g 0 ∧ g 2 = g 0 ∧ g 3 = -g 0) ∧ (∀ r : Fin 6, a r = 0) ∧
      (c 0 ≠ 0 ∧ c 1 = -c 0 ∧ c 2 = c 0 ∧ c 3 = -c 0) ∧
      (∀ p : Fin 4, (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈ kerImgClosure Finset.univ R b) ∧
      embed10 (e10 0 + e10 1) ∈ kerImgClosure Finset.univ R b ∧
      ((Pi.single bot4V (1 : K) : Vertex 4 → K) +
        (c 0 / g 0) • (Pi.single (w2V 0) (1 : K) : Vertex 4 → K)) ∈ kerImgClosure Finset.univ R b) := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  let U : Submodule K (Fin 10 → K) :=
    { carrier := {v | embed10 v ∈ kerImgClosure Finset.univ R b}
      add_mem' := fun {u v} hu hv ↦ by
        show embed10 (u + v) ∈ kerImgClosure Finset.univ R b
        rw [embed10_add]; exact Submodule.add_mem _ hu hv
      zero_mem' := by
        show embed10 (0 : Fin 10 → K) ∈ kerImgClosure Finset.univ R b
        rw [embed10_zero]; exact Submodule.zero_mem _
      smul_mem' := fun s {v} hv ↦ by
        show embed10 (s • v) ∈ kerImgClosure Finset.univ R b
        rw [embed10_smul]; exact Submodule.smul_mem _ s hv }
  have hT : ∀ i j : Fin 5, ∀ v ∈ U, T10 g i j v ∈ U := fun i j v hv ↦
    T10_mem_of_w123 R b c a g hg hW123 hv i j
  have hvc : ∀ (k j i : Fin 5), j ≠ k → i ≠ k → vc1Vec g c k j i ∈ U := fun k j i hj hi ↦
    vc1Vec_mem_of_w123 R b c a g hg hW123 hj hi
  have hvw2 (u₅ : Vertex 5) (hu2 : Cube.weight u₅ = 2) (j i : Fin 5)
      (hj : u₅ j = false) (hi : u₅ i = false) : vw2Vec g a u₅ j i ∈ U :=
    vw2Vec_mem_of_w123 R b c a g hg hW123 hu2 hj hi
  have hbotL : (Pi.single bot4V (1 : K) : Vertex 4 → K) + embed10 (vc1Vec g c 0 1 0) ∈
      kerImgClosure Finset.univ R b := bot4VLift_mem_of_w123 R b c a g hg hW123
  let uL0 : Vertex 5 := ![true, true, false, false, false]
  let uL1 : Vertex 5 := ![true, false, true, false, false]
  let uL2 : Vertex 5 := ![true, false, false, true, false]
  let uL3 : Vertex 5 := ![true, false, false, false, true]
  let vL : Fin 4 → (Fin 10 → K) :=
    ![vw2Vec g a uL0 2 0, vw2Vec g a uL1 1 0, vw2Vec g a uL2 1 0, vw2Vec g a uL3 1 0]
  have hLp (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) +
      embed10 (vL p) ∈ kerImgClosure Finset.univ R b := by
    fin_cases p
    · change (Pi.single (singV 0) (1 : K) : Vertex 4 → K) + embed10 (vL 0) ∈ _
      have hr : Fin.removeNth (0 : Fin 5) uL0 = singV 0 := by dsimp only [uL0]; decide
      rw [← hr]; exact w1Lift_mem_of_w123 R b c a g hg hW123 (u₅ := uL0) (j := 2) (i := 0)
        (by dsimp only [uL0]; decide) (by dsimp only [uL0]; decide) (by dsimp only [uL0]; decide)
    · change (Pi.single (singV 1) (1 : K) : Vertex 4 → K) + embed10 (vL 1) ∈ _
      have hr : Fin.removeNth (0 : Fin 5) uL1 = singV 1 := by dsimp only [uL1]; decide
      rw [← hr]; exact w1Lift_mem_of_w123 R b c a g hg hW123 (u₅ := uL1) (j := 1) (i := 0)
        (by dsimp only [uL1]; decide) (by dsimp only [uL1]; decide) (by dsimp only [uL1]; decide)
    · change (Pi.single (singV 2) (1 : K) : Vertex 4 → K) + embed10 (vL 2) ∈ _
      have hr : Fin.removeNth (0 : Fin 5) uL2 = singV 2 := by dsimp only [uL2]; decide
      rw [← hr]; exact w1Lift_mem_of_w123 R b c a g hg hW123 (u₅ := uL2) (j := 1) (i := 0)
        (by dsimp only [uL2]; decide) (by dsimp only [uL2]; decide) (by dsimp only [uL2]; decide)
    · change (Pi.single (singV 3) (1 : K) : Vertex 4 → K) + embed10 (vL 3) ∈ _
      have hr : Fin.removeNth (0 : Fin 5) uL3 = singV 3 := by dsimp only [uL3]; decide
      rw [← hr]; exact w1Lift_mem_of_w123 R b c a g hg hW123 (u₅ := uL3) (j := 1) (i := 0)
        (by dsimp only [uL3]; decide) (by dsimp only [uL3]; decide) (by dsimp only [uL3]; decide)
  -- Helper A: `seedS31 g ∈ U` → Outcome 2 (`Cov`)!
  have hcov_of_s31 (hs31 : seedS31 g ∈ U) :
      ∃ (d₀ : K) (d : Fin 4 → K), ∀ e : Vertex 4 → K, e top4V = 0 →
        (∑ r : Vertex 4, w3Cov15_bot g d₀ d r * e r = 0) → e ∈ kerImgClosure Finset.univ R b := by
    have hH9 : ∀ v : Fin 10 → K, (∑ k : Fin 10, uCov10 g k * v k = 0) →
        embed10 v ∈ kerImgClosure Finset.univ R b := H9_sub_of_seedS31 hg U hT hs31
    let d₀ : K := -(∑ k : Fin 10, uCov10 g k * vc1Vec g c 0 1 0 k)
    let d : Fin 4 → K := fun p ↦ -(∑ k : Fin 10, uCov10 g k * vL p k)
    refine ⟨d₀, d, fun e he_top hdot ↦ ?_⟩
    rw [sum_w3Cov15_bot_eq] at hdot
    let w10 : Fin 10 → K := (fun k ↦ e (w23V k)) - e bot4V • vc1Vec g c 0 1 0 -
      ∑ p : Fin 4, e (singV p) • vL p
    have hw10_dot : ∑ k : Fin 10, uCov10 g k * w10 k = 0 := by
      simp only [w10, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      have hsc : ∑ k : Fin 10, uCov10 g k * (e bot4V * vc1Vec g c 0 1 0 k) =
          e bot4V * ∑ k : Fin 10, uCov10 g k * vc1Vec g c 0 1 0 k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsm : ∑ k : Fin 10, ∑ p : Fin 4, uCov10 g k * (e (singV p) * vL p k) =
          ∑ p : Fin 4, e (singV p) * ∑ k : Fin 10, uCov10 g k * vL p k := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsc, hsm]
      dsimp only [d₀, d] at hdot
      simp only [neg_mul, Finset.sum_neg_distrib] at hdot
      have hcomm : ∑ p : Fin 4, (∑ k : Fin 10, uCov10 g k * vL p k) * e (singV p) =
          ∑ p : Fin 4, e (singV p) * ∑ k : Fin 10, uCov10 g k * vL p k :=
        Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      rw [hcomm] at hdot
      linear_combination hdot
    have he_eq : e = e bot4V • ((Pi.single bot4V (1 : K) : Vertex 4 → K) + embed10 (vc1Vec g c 0 1 0)) +
        (∑ p : Fin 4, e (singV p) • ((Pi.single (singV p) (1 : K) : Vertex 4 → K) + embed10 (vL p))) +
        embed10 w10 := by
      funext v
      by_cases hvt : v = top4V
      · subst hvt
        simp only [he_top, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          embed10_apply_of_not_w23 _ top4V_not_w23_aw, add_zero]
        rw [Pi.single_eq_of_ne (by decide : top4V ≠ bot4V), mul_zero, zero_add]
        exact (Finset.sum_eq_zero fun p _ ↦ by
          rw [Pi.single_eq_of_ne (show top4V ≠ singV p by revert p; decide), mul_zero]).symm
      · rcases v4_cases_ne_top_aw v hvt with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_eq_same,
            embed10_apply_of_not_w23 _ bot4V_not_w23_aw, add_zero, mul_one]
          have h0 : ∑ p : Fin 4, e (singV p) * (Pi.single (singV p) (1 : K) : Vertex 4 → K) bot4V = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by rw [Pi.single_eq_of_ne (bot4V_ne_singV_aw p), mul_zero]
          rw [h0, add_zero]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            embed10_apply_of_not_w23 _ (singV_not_w23_aw p), add_zero]
          rw [Pi.single_eq_of_ne (bot4V_ne_singV_aw p).symm, mul_zero, zero_add,
            Finset.sum_eq_single p]
          · simp
          · intro q _ hqp
            rw [Pi.single_eq_of_ne (fun h ↦ hqp (singV_inj_aw h.symm)), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ p) hm
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, embed10_apply_w23V]
          rw [Pi.single_eq_of_ne (bot4V_ne_w23V_aw k).symm, zero_add]
          have hsm : ∑ p : Fin 4, e (singV p) *
              ((Pi.single (singV p) (1 : K) : Vertex 4 → K) (w23V k) + vL p k) =
              ∑ p : Fin 4, e (singV p) * vL p k :=
            Finset.sum_congr rfl fun p _ ↦ by
              rw [Pi.single_eq_of_ne (singV_ne_w23V_aw p k).symm, zero_add]
          rw [hsm]; dsimp only [w10]; simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; ring
    rw [he_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hbotL)
      (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (hLp p))) (hH9 w10 hw10_dot)
  -- Helper B: at `g = (g₀, -g₀, g₀, -g₀)` with `e10 1 + e10 2 ∈ U` and `e10 k₀ ∈ U` (`k₀ ∈ {1,2,4}`),
  -- ALL 6 `e10 0..5 ∈ U`, and if `a 0 = a 3 = a 5 = 0` and `a 1 + a 2 + a 4 = 0`, ALL 11 weight-`≤ 2`
  -- vectors lie in `kerImgClosure`!
  have hwtLe2_of_e05 (hg1 : g 1 = -g 0) (hg2 : g 2 = g 0) (hg3 : g 3 = -g 0)
      (he12 : e10 1 + e10 2 ∈ U) (he2 : e10 2 ∈ U)
      (ha0 : a 0 = 0) (ha3 : a 3 = 0) (ha5 : a 5 = 0) (ha124 : a 1 + a 2 + a 4 = 0) :
      ∀ e : Vertex 4 → K, e top4V = 0 → (∀ q : Fin 4, e (lagW3 q) = 0) →
        e ∈ kerImgClosure Finset.univ R b := by
    obtain ⟨h01, h24, h34, h35⟩ := altW2Ker_basis hg hg1 hg2 hg3 U hT he12
    have he1 : e10 1 ∈ U := by
      have : (e10 1 : Fin 10 → K) = (e10 1 + e10 2) - e10 2 := by funext k; simp
      exact this ▸ U.sub_mem he12 he2
    have he0 : e10 0 ∈ U := by
      have : (e10 0 : Fin 10 → K) = (e10 0 + e10 1) - e10 1 := by funext k; simp
      exact this ▸ U.sub_mem h01 he1
    have he4 : e10 4 ∈ U := by
      have : (e10 4 : Fin 10 → K) = (e10 2 + e10 4) - e10 2 := by funext k; simp
      exact this ▸ U.sub_mem h24 he2
    have he3 : e10 3 ∈ U := by
      have : (e10 3 : Fin 10 → K) = (e10 3 + e10 4) - e10 4 := by funext k; simp
      exact this ▸ U.sub_mem h34 he4
    have he5 : e10 5 ∈ U := by
      have : (e10 5 : Fin 10 → K) = (-e10 3 + e10 5) + e10 3 := by funext k; simp
      exact this ▸ U.add_mem h35 he3
    have he05 (r : Fin 6) : e10 ⟨r.1, by omega⟩ ∈ U := by
      fin_cases r; exact he0; exact he1; exact he2; exact he3; exact he4; exact he5
    have hspan05 (v : Fin 10 → K) (hv : ∀ q : Fin 4, v ⟨q.1 + 6, by omega⟩ = 0) : v ∈ U := by
      have hdec : v = ∑ r : Fin 6, v ⟨r.1, by omega⟩ • e10 ⟨r.1, by omega⟩ := by
        funext k; fin_cases k <;> dsimp only
        · simp [Fin.sum_univ_six, e10]
        · simp [Fin.sum_univ_six, e10]
        · simp [Fin.sum_univ_six, e10]
        · simp [Fin.sum_univ_six, e10]
        · simp [Fin.sum_univ_six, e10]
        · simp [Fin.sum_univ_six, e10]
        · simp [Fin.sum_univ_six, e10]; exact hv 0
        · simp [Fin.sum_univ_six, e10]; exact hv 1
        · simp [Fin.sum_univ_six, e10]; exact hv 2
        · simp [Fin.sum_univ_six, e10]; exact hv 3
      rw [hdec]; exact U.sum_mem fun r _ ↦ U.smul_mem _ (he05 r)
    have hbot_mem : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure Finset.univ R b := by
      have hvc_0 : vc1Vec g c 0 1 0 ∈ U := hspan05 _ fun q ↦ by
        unfold vc1Vec
        rw [cSpill_eq_aw c 0 0 (some 0) (some 0) (some 0) (some 0) (by decide) (by decide) (by decide) (by decide),
          cSpill_eq_aw c 0 1 none (some 0) (some 0) (some 0) (by decide) (by decide) (by decide) (by decide)]
        fin_cases q <;> (simp only [Pi.sub_apply]; dsimp [T10, A10Mat, A10MatInv]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
      have : (Pi.single bot4V (1 : K) : Vertex 4 → K) =
          ((Pi.single bot4V (1 : K) : Vertex 4 → K) + embed10 (vc1Vec g c 0 1 0)) -
          embed10 (vc1Vec g c 0 1 0) := by funext u; simp
      exact this ▸ Submodule.sub_mem _ hbotL hvc_0
    have hsing_mem (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈
        kerImgClosure Finset.univ R b := by
      have ha4 : a 4 = -(a 1 + a 2) := by linear_combination ha124
      have hvL_mem : vL p ∈ U := hspan05 _ fun q ↦ by
        fin_cases p <;> dsimp [vL, vw2Vec]
        · rw [w3Spill_eq_aw a uL0 0 none (some 5) (some 5) (some 5) (by decide) (by decide) (by decide) (by decide),
            w3Spill_eq_aw a uL0 2 none none (some 5) (some 5) (by decide) (by decide) (by decide) (by decide)]
          fin_cases q <;> (dsimp [T10, A10Mat, A10MatInv]; (try simp only [Pi.sub_apply]); (try dsimp); (try simp only [hg1, hg2, hg3, ha5]); (try field_simp [h0]); try ring)
        · rw [w3Spill_eq_aw a uL1 0 (some 5) none (some 4) (some 4) (by decide) (by decide) (by decide) (by decide),
            w3Spill_eq_aw a uL1 1 none none (some 4) (some 4) (by decide) (by decide) (by decide) (by decide)]
          fin_cases q <;> (dsimp [T10, A10Mat, A10MatInv]; (try simp only [Pi.sub_apply]); (try dsimp); (try simp only [hg1, hg2, hg3, ha5, ha4]); (try field_simp [h0]); try ring)
        · rw [w3Spill_eq_aw a uL2 0 (some 4) (some 4) none (some 3) (by decide) (by decide) (by decide) (by decide),
            w3Spill_eq_aw a uL2 1 none (some 4) none (some 3) (by decide) (by decide) (by decide) (by decide)]
          fin_cases q <;> (dsimp [T10, A10Mat, A10MatInv]; (try simp only [Pi.sub_apply]); (try dsimp); (try simp only [hg1, hg2, hg3, ha3, ha4]); (try field_simp [h0]); try ring)
        · rw [w3Spill_eq_aw a uL3 0 (some 3) (some 3) (some 3) none (by decide) (by decide) (by decide) (by decide),
            w3Spill_eq_aw a uL3 1 none (some 3) (some 3) none (by decide) (by decide) (by decide) (by decide)]
          fin_cases q <;> (dsimp [T10, A10Mat, A10MatInv]; (try simp only [Pi.sub_apply]); (try dsimp); (try simp only [hg1, hg2, hg3, ha3]); (try field_simp [h0]); try ring)
      have : (Pi.single (singV p) (1 : K) : Vertex 4 → K) =
          ((Pi.single (singV p) (1 : K) : Vertex 4 → K) + embed10 (vL p)) - embed10 (vL p) := by
        funext u; simp
      exact this ▸ Submodule.sub_mem _ (hLp p) hvL_mem
    intro e he_top he_w3
    let v10 : Fin 10 → K := fun k ↦ e (w23V k)
    have hv10_mem : embed10 v10 ∈ kerImgClosure Finset.univ R b :=
      hspan05 v10 fun q ↦ by dsimp only [v10]; rw [← lagW3_eq_w23V_aw q]; exact he_w3 q
    have he_eq : e = e bot4V • (Pi.single bot4V (1 : K) : Vertex 4 → K) +
        (∑ p : Fin 4, e (singV p) • (Pi.single (singV p) (1 : K) : Vertex 4 → K)) + embed10 v10 := by
      funext v
      by_cases hvt : v = top4V
      · subst hvt
        simp only [he_top, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          embed10_apply_of_not_w23 _ top4V_not_w23_aw, add_zero]
        rw [Pi.single_eq_of_ne (by decide : top4V ≠ bot4V), mul_zero, zero_add]
        exact (Finset.sum_eq_zero fun p _ ↦ by
          rw [Pi.single_eq_of_ne (show top4V ≠ singV p by revert p; decide), mul_zero]).symm
      · rcases v4_cases_ne_top_aw v hvt with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_eq_same,
            mul_one, embed10_apply_of_not_w23 _ bot4V_not_w23_aw, add_zero]
          have h0' : ∑ p : Fin 4, e (singV p) * (Pi.single (singV p) (1 : K) : Vertex 4 → K) bot4V = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by rw [Pi.single_eq_of_ne (bot4V_ne_singV_aw p), mul_zero]
          rw [h0', add_zero]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            embed10_apply_of_not_w23 _ (singV_not_w23_aw p), add_zero]
          rw [Pi.single_eq_of_ne (bot4V_ne_singV_aw p).symm, mul_zero, zero_add, Finset.sum_eq_single p]
          · simp
          · intro q _ hqp
            rw [Pi.single_eq_of_ne (fun h ↦ hqp (singV_inj_aw h.symm)), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ p) hm
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, embed10_apply_w23V]
          rw [Pi.single_eq_of_ne (bot4V_ne_w23V_aw k).symm, mul_zero, zero_add]
          have h0' : ∑ p : Fin 4, e (singV p) * (Pi.single (singV p) (1 : K) : Vertex 4 → K) (w23V k) = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by rw [Pi.single_eq_of_ne (singV_ne_w23V_aw p k).symm, mul_zero]
          rw [h0', zero_add]
    rw [he_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hbot_mem)
      (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (hsing_mem p))) hv10_mem
  -- Main dispatch from `sC0 ∈ U ∨ sC5 ∈ U`:
  have hmain : seedS31 g ∈ U ∨ ((g 1 = -g 0 ∧ g 2 = g 0 ∧ g 3 = -g 0) ∧ e10 1 + e10 2 ∈ U) := by
    rcases sC0_or_sC5_of_c_ne_zero hg U hT hvc hc_ne with hs0 | hs5
    · exact seedS31_or_altW2Ker_of_sC0 hg U hT hs0
    · exact seedS31_or_altW2Ker_of_sC5 hg U hT hs5
  rcases hmain with hs31 | ⟨⟨hg1, hg2, hg3⟩, he12⟩
  · exact Or.inr (Or.inl (hcov_of_s31 hs31))
  -- Now we are at `g = (g₀, -g₀, g₀, -g₀)` with `e10 1 + e10 2 ∈ U`!
  obtain ⟨h01, h24, h34, h35⟩ := altW2Ker_basis hg hg1 hg2 hg3 U hT he12
  -- Subcase 1: `c 0 + c 1 ≠ 0` → `e10 6 ∈ U` → `seedS31 g ∈ U`!
  by_cases hc01 : c 0 + c 1 ≠ 0
  · have heq : vc1Vec g c 1 0 2 + (c 1 / g 0) • (e10 1 + e10 2) = (c 0 + c 1) • e10 6 := by
      unfold vc1Vec
      rw [cSpill_eq_aw c 1 2 (some 0) none (some 1) (some 1) (by decide) (by decide) (by decide) (by decide),
        cSpill_eq_aw c 1 0 none (some 1) (some 1) (some 1) (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;> (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
    have hmem : (c 0 + c 1) • e10 6 ∈ U :=
      heq ▸ U.add_mem (hvc 1 0 2 (by decide) (by decide)) (U.smul_mem _ he12)
    have he6 : e10 6 ∈ U := by
      have hsc := U.smul_mem ((c 0 + c 1)⁻¹) hmem; rwa [inv_smul_smul₀ hc01] at hsc
    exact Or.inr (Or.inl (hcov_of_s31 (seedS31_of_e10_6_alt hg hg1 hg2 hg3 U hT he12 he6)))
  push Not at hc01
  -- Subcase 2: `c 2 + c 3 ≠ 0` → `e10 6 ∈ U` → `seedS31 g ∈ U`!
  by_cases hc23 : c 2 + c 3 ≠ 0
  · have heq : vc1Vec g c 3 0 4 + (c 2 / g 0) • (e10 0 + e10 1) = (c 2 + c 3) • e10 6 := by
      unfold vc1Vec
      rw [cSpill_eq_aw c 3 4 (some 2) (some 2) (some 2) none (by decide) (by decide) (by decide) (by decide),
        cSpill_eq_aw c 3 0 (some 2) (some 2) none (some 3) (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;> (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
    have hmem : (c 2 + c 3) • e10 6 ∈ U :=
      heq ▸ U.add_mem (hvc 3 0 4 (by decide) (by decide)) (U.smul_mem _ h01)
    have he6 : e10 6 ∈ U := by
      have hsc := U.smul_mem ((c 2 + c 3)⁻¹) hmem; rwa [inv_smul_smul₀ hc23] at hsc
    exact Or.inr (Or.inl (hcov_of_s31 (seedS31_of_e10_6_alt hg hg1 hg2 hg3 U hT he12 he6)))
  push Not at hc23
  -- Subcase 3: `a 0 ≠ 0 ∨ a 3 ≠ 0 ∨ a 5 ≠ 0` → `seedS31 g ∈ U`!
  by_cases ha0 : a 0 ≠ 0
  · have heq : vw2Vec g a ![false, false, false, true, true] 0 1 = -(a 0 / g 0) • seedS0 g := by
      unfold vw2Vec
      rw [w3Spill_eq_aw a ![false, false, false, true, true] 1 (some 0) (some 0) none none (by decide) (by decide) (by decide) (by decide),
        w3Spill_eq_aw a ![false, false, false, true, true] 0 (some 0) (some 0) none none (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;> (dsimp [T10, A10Mat, A10MatInv, seedS0]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
    have hmem : -(a 0 / g 0) • seedS0 g ∈ U :=
      heq ▸ hvw2 ![false, false, false, true, true] (by decide) 0 1 (by decide) (by decide)
    have hs0 : seedS0 g ∈ U := by
      have hsc := U.smul_mem ((-(a 0 / g 0))⁻¹) hmem
      rwa [inv_smul_smul₀ (neg_ne_zero.mpr (div_ne_zero ha0 h0))] at hsc
    exact Or.inr (Or.inl (hcov_of_s31 (seedS31_mem_of_seedS0 hg U hT hs0)))
  push Not at ha0
  by_cases ha3 : a 3 ≠ 0
  · have heq : vw2Vec g a ![true, false, false, false, true] 1 2 = (a 3 / g 0) • seedS30 g := by
      unfold vw2Vec
      rw [w3Spill_eq_aw a ![true, false, false, false, true] 2 none (some 3) (some 3) none (by decide) (by decide) (by decide) (by decide),
        w3Spill_eq_aw a ![true, false, false, false, true] 1 none (some 3) (some 3) none (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;> (dsimp [T10, A10Mat, A10MatInv, seedS30]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
    have hmem : (a 3 / g 0) • seedS30 g ∈ U :=
      heq ▸ hvw2 ![true, false, false, false, true] (by decide) 1 2 (by decide) (by decide)
    have hs30 : seedS30 g ∈ U := by
      have hsc := U.smul_mem ((a 3 / g 0)⁻¹) hmem
      rwa [inv_smul_smul₀ (div_ne_zero ha3 h0)] at hsc
    exact Or.inr (Or.inl (hcov_of_s31 (seedS31_mem_of_seedS30 hg U hT hs30)))
  push Not at ha3
  by_cases ha5 : a 5 ≠ 0
  · have heq : vw2Vec g a ![true, true, false, false, false] 2 3 + (a 5 / g 0) • (-e10 3 + e10 5) =
        -(a 5 / g 0) • seedS31 g := by
      unfold vw2Vec
      rw [w3Spill_eq_aw a ![true, true, false, false, false] 3 none none (some 5) (some 5) (by decide) (by decide) (by decide) (by decide),
        w3Spill_eq_aw a ![true, true, false, false, false] 2 none none (some 5) (some 5) (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;> (dsimp [T10, A10Mat, A10MatInv, seedS31, e10]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
    have hmem : -(a 5 / g 0) • seedS31 g ∈ U :=
      heq ▸ U.add_mem (hvw2 ![true, true, false, false, false] (by decide) 2 3 (by decide) (by decide))
        (U.smul_mem _ h35)
    have hs31 : seedS31 g ∈ U := by
      have hsc := U.smul_mem ((-(a 5 / g 0))⁻¹) hmem
      rwa [inv_smul_smul₀ (neg_ne_zero.mpr (div_ne_zero ha5 h0))] at hsc
    exact Or.inr (Or.inl (hcov_of_s31 hs31))
  push Not at ha5
  -- Now `a 0 = a 3 = a 5 = 0`, `c 1 = -c 0`, `c 3 = -c 2`!
  have hc1 : c 1 = -c 0 := by linear_combination hc01
  have hc3 : c 3 = -c 2 := by linear_combination hc23
  -- Subcase 4: `a 1 + a 2 + a 4 ≠ 0` → `e10 6 ∈ U` → `seedS31 g ∈ U`!
  by_cases ha124 : a 1 + a 2 + a 4 ≠ 0
  · have hvw1 : vw2Vec g a ![false, true, false, false, true] 0 2 = -(a 1 / g 0) • e10 1 := by
      unfold vw2Vec
      rw [w3Spill_eq_aw a ![false, true, false, false, true] 2 (some 3) none (some 1) none (by decide) (by decide) (by decide) (by decide),
        w3Spill_eq_aw a ![false, true, false, false, true] 0 none (some 1) (some 1) none (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;> (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1, hg2, hg3, ha3]); (try field_simp [h0]); try ring)
    have hvw13 : vw2Vec g a ![false, true, false, true, false] 0 2 +
        (a 1 / g 0) • (e10 1 + e10 2) + vw2Vec g a ![false, true, false, false, true] 0 2 =
        (a 1 + a 2 + a 4) • e10 6 := by
      rw [hvw1]; unfold vw2Vec
      rw [w3Spill_eq_aw a ![false, true, false, true, false] 2 (some 4) none none (some 1) (by decide) (by decide) (by decide) (by decide),
        w3Spill_eq_aw a ![false, true, false, true, false] 0 none (some 2) none (some 1) (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;> (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
    have hmem : (a 1 + a 2 + a 4) • e10 6 ∈ U :=
      hvw13 ▸ U.add_mem (U.add_mem
        (hvw2 ![false, true, false, true, false] (by decide) 0 2 (by decide) (by decide))
        (U.smul_mem _ he12))
        (hvw2 ![false, true, false, false, true] (by decide) 0 2 (by decide) (by decide))
    have he6 : e10 6 ∈ U := by
      have hsc := U.smul_mem ((a 1 + a 2 + a 4)⁻¹) hmem; rwa [inv_smul_smul₀ ha124] at hsc
    exact Or.inr (Or.inl (hcov_of_s31 (seedS31_of_e10_6_alt hg hg1 hg2 hg3 U hT he12 he6)))
  push Not at ha124
  -- Subcase 5: `c 0 ≠ c 2` → `e10 2 ∈ U` → Outcome 3 (`WtLe2`)!
  by_cases hc02 : c 0 - c 2 ≠ 0
  · have heq : vc1Vec g c 2 0 3 - (c 0 / g 0) • ((e10 0 + e10 1) - (e10 1 + e10 2)) =
        ((c 0 - c 2) / g 0) • e10 2 := by
      unfold vc1Vec
      rw [cSpill_eq_aw c 2 3 (some 1) (some 1) none (some 2) (by decide) (by decide) (by decide) (by decide),
        cSpill_eq_aw c 2 0 (some 1) none (some 2) (some 2) (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;> (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1, hg2, hg3, hc1]); (try field_simp [h0]); try ring)
    have hmem : ((c 0 - c 2) / g 0) • e10 2 ∈ U :=
      heq ▸ U.sub_mem (hvc 2 0 3 (by decide) (by decide)) (U.smul_mem _ (U.sub_mem h01 he12))
    have he2 : e10 2 ∈ U := by
      have hsc := U.smul_mem (((c 0 - c 2) / g 0)⁻¹) hmem
      rwa [inv_smul_smul₀ (div_ne_zero hc02 h0)] at hsc
    exact Or.inr (Or.inr (Or.inl (hwtLe2_of_e05 hg1 hg2 hg3 he12 he2 ha0 ha3 ha5 ha124)))
  push Not at hc02
  have hc2 : c 2 = c 0 := by linear_combination -hc02
  have hc3' : c 3 = -c 0 := by rw [hc3, hc2]
  have hc0_ne : c 0 ≠ 0 := by
    obtain ⟨p, hp⟩ := hc_ne
    fin_cases p
    · exact hp
    · have hp1 : c 1 ≠ 0 := hp; intro h0'; exact hp1 (by rw [hc1, h0', neg_zero])
    · have hp2 : c 2 ≠ 0 := hp; intro h0'; exact hp2 (by rw [hc2, h0'])
    · have hp3 : c 3 ≠ 0 := hp; intro h0'; exact hp3 (by rw [hc3', h0', neg_zero])
  -- Subcase 6: `a 1 ≠ 0 ∨ a 2 ≠ 0` → `e10 2 ∈ U` → Outcome 3 (`WtLe2`)!
  by_cases ha1 : a 1 ≠ 0
  · have hvw1 : vw2Vec g a ![false, true, false, false, true] 0 2 = -(a 1 / g 0) • e10 1 := by
      unfold vw2Vec
      rw [w3Spill_eq_aw a ![false, true, false, false, true] 2 (some 3) none (some 1) none (by decide) (by decide) (by decide) (by decide),
        w3Spill_eq_aw a ![false, true, false, false, true] 0 none (some 1) (some 1) none (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;> (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1, hg2, hg3, ha3]); (try field_simp [h0]); try ring)
    have he1 : e10 1 ∈ U := by
      have hmem : -(a 1 / g 0) • e10 1 ∈ U :=
        hvw1 ▸ hvw2 ![false, true, false, false, true] (by decide) 0 2 (by decide) (by decide)
      have hsc := U.smul_mem ((-(a 1 / g 0))⁻¹) hmem
      rwa [inv_smul_smul₀ (neg_ne_zero.mpr (div_ne_zero ha1 h0))] at hsc
    have he2 : e10 2 ∈ U := by
      have : (e10 2 : Fin 10 → K) = (e10 1 + e10 2) - e10 1 := by funext k; simp
      exact this ▸ U.sub_mem he12 he1
    exact Or.inr (Or.inr (Or.inl (hwtLe2_of_e05 hg1 hg2 hg3 he12 he2 ha0 ha3 ha5 ha124)))
  push Not at ha1
  by_cases ha2 : a 2 ≠ 0
  · have hvw2' : vw2Vec g a ![false, true, true, false, false] 0 3 = -(a 2 / g 0) • e10 2 := by
      unfold vw2Vec
      rw [w3Spill_eq_aw a ![false, true, true, false, false] 3 (some 5) none none (some 2) (by decide) (by decide) (by decide) (by decide),
        w3Spill_eq_aw a ![false, true, true, false, false] 0 none none (some 2) (some 2) (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;> (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1, hg2, hg3, ha5]); (try field_simp [h0]); try ring)
    have he2 : e10 2 ∈ U := by
      have hmem : -(a 2 / g 0) • e10 2 ∈ U :=
        hvw2' ▸ hvw2 ![false, true, true, false, false] (by decide) 0 3 (by decide) (by decide)
      have hsc := U.smul_mem ((-(a 2 / g 0))⁻¹) hmem
      rwa [inv_smul_smul₀ (neg_ne_zero.mpr (div_ne_zero ha2 h0))] at hsc
    exact Or.inr (Or.inr (Or.inl (hwtLe2_of_e05 hg1 hg2 hg3 he12 he2 ha0 ha3 ha5 ha124)))
  push Not at ha2
  -- Subcase 7 (`AltExact`): `a = 0`, `c = (c₀, -c₀, c₀, -c₀)`, `g = (g₀, -g₀, g₀, -g₀)`!
  have ha4 : a 4 = 0 := by linear_combination ha124 - ha1 - ha2
  have ha_all : ∀ r : Fin 6, a r = 0 := fun r ↦ by
    fin_cases r; exact ha0; exact ha1; exact ha2; exact ha3; exact ha4; exact ha5
  have hsing_all (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure Finset.univ R b := by
    have hvL0 : vL p = 0 := by
      have hsp0 (u : Vertex 5) (m : Fin 5) : w3Spill a u m = 0 := by
        funext t; fin_cases t <;> simp [w3Spill, w3SpillQ, ha_all]
      fin_cases p <;>
        (dsimp [vL, vw2Vec];
         rw [hsp0, hsp0]; funext k; fin_cases k <;> (dsimp [T10, A10Mat, A10MatInv]; (try simp only [Pi.sub_apply]); (try dsimp); try ring))
    have h := hLp p; rwa [hvL0, embed10_zero, add_zero] at h
  have hbot_w20 : (Pi.single bot4V (1 : K) : Vertex 4 → K) +
      (c 0 / g 0) • (Pi.single (w2V 0) (1 : K) : Vertex 4 → K) ∈ kerImgClosure Finset.univ R b := by
    have hvc0 : vc1Vec g c 0 1 0 - (c 0 / g 0) • (e10 1 + e10 2) = (c 0 / g 0) • e10 0 := by
      unfold vc1Vec
      rw [cSpill_eq_aw c 0 0 (some 0) (some 0) (some 0) (some 0) (by decide) (by decide) (by decide) (by decide),
        cSpill_eq_aw c 0 1 none (some 0) (some 0) (some 0) (by decide) (by decide) (by decide) (by decide)]
      funext k; fin_cases k <;> (dsimp [T10, A10Mat, A10MatInv, e10]; (try simp only [hg1, hg2, hg3]); (try field_simp [h0]); try ring)
    have he10_0 : embed10 (e10 (0 : Fin 10)) = (Pi.single (w2V 0) (1 : K) : Vertex 4 → K) := by
      unfold embed10
      rw [Finset.sum_eq_single (0 : Fin 10)]
      · simp [e10, w23V]
      · intro k _ hk; simp [e10]; fin_cases k <;> simp at hk ⊢
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have heq : (Pi.single bot4V (1 : K) : Vertex 4 → K) +
        (c 0 / g 0) • (Pi.single (w2V 0) (1 : K) : Vertex 4 → K) =
        ((Pi.single bot4V (1 : K) : Vertex 4 → K) + embed10 (vc1Vec g c 0 1 0)) -
        (c 0 / g 0) • embed10 (e10 1 + e10 2) := by
      rw [← he10_0, ← embed10_smul, ← embed10_smul, add_sub_assoc, ← embed10_sub, hvc0]
    rw [heq]; exact Submodule.sub_mem _ hbotL (Submodule.smul_mem _ _ he12)
  exact Or.inr (Or.inr (Or.inr ⟨⟨hg1, hg2, hg3⟩, ha_all, ⟨hc0_ne, hc1, hc2, hc3'⟩,
    hsing_all, h01, hbot_w20⟩))

/-! ### 3. Translation-Invariance of Coprime Homogeneous Pairs & Alternating Helpers -/

private theorem eval_aeval_aw {σ τ : Type*} (f : σ → MvPolynomial τ K) (P : MvPolynomial σ K)
    (y : τ → K) : eval y (aeval f P) = eval (fun s ↦ eval y (f s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, aeval_X, eval_X, hp]

private theorem isHomogeneous_of_dvd_aw {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F G : MvPolynomial σ K} {d : ℕ}
    (hF_hom : F.IsHomogeneous d) (hF_ne : F ≠ 0) (hdvd : G ∣ F) :
    ∃ dG : ℕ, G.IsHomogeneous dG := by
  classical
  obtain ⟨H, hGH⟩ := hdvd
  have hG_ne : G ≠ 0 := fun h0 ↦ hF_ne (by rw [hGH, h0, zero_mul])
  have hH_ne : H ≠ 0 := fun h0 ↦ hF_ne (by rw [hGH, h0, mul_zero])
  let degM (s : σ →₀ ℕ) : ℕ := s.sum (fun _ e ↦ e)
  have hex_min (P : MvPolynomial σ K) (hP : P ≠ 0) :
      ∃ m : ℕ, (∃ s ∈ P.support, degM s = m) ∧ ∀ s ∈ P.support, m ≤ degM s := by
    have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
    obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_min_image P.support degM hne
    exact ⟨degM s₀, ⟨s₀, hs₀, rfl⟩, hmin⟩
  obtain ⟨mG, _, hmG_le⟩ := hex_min G hG_ne
  obtain ⟨mH, _, hmH_le⟩ := hex_min H hH_ne
  have hpart_ne (P : MvPolynomial σ K) (m : ℕ) (hex : ∃ s ∈ P.support, degM s = m) :
      P.homogeneousComponent m ≠ 0 := by
    obtain ⟨s, hs, hsm⟩ := hex
    intro h0
    have hc := congrArg (fun Q : MvPolynomial σ K ↦ Q.coeff s) h0
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by
      change degM s = m; exact hsm),
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact mem_support_iff.mp hs hc
  obtain ⟨sGmin, hsGmin, hGmin⟩ :=
    Finset.exists_min_image G.support degM (MvPolynomial.support_nonempty.mpr hG_ne)
  obtain ⟨sGmax, hsGmax, hGmax⟩ :=
    Finset.exists_max_image G.support degM (MvPolynomial.support_nonempty.mpr hG_ne)
  obtain ⟨sHmin, hsHmin, hHmin⟩ :=
    Finset.exists_min_image H.support degM (MvPolynomial.support_nonempty.mpr hH_ne)
  obtain ⟨sHmax, hsHmax, hHmax⟩ :=
    Finset.exists_max_image H.support degM (MvPolynomial.support_nonempty.mpr hH_ne)
  have hmin_eq : degM sGmin + degM sHmin = d := by
    have hprod_ne : G.homogeneousComponent (degM sGmin) * H.homogeneousComponent (degM sHmin) ≠ 0 :=
      mul_ne_zero (hpart_ne G (degM sGmin) ⟨sGmin, hsGmin, rfl⟩)
        (hpart_ne H (degM sHmin) ⟨sHmin, hsHmin, rfl⟩)
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
    have hdeg_s : degM s = degM sGmin + degM sHmin := by
      have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous (degM sGmin) G).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous (degM sHmin) H)
      have h1 := hhom (mem_support_iff.mp hs)
      simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1; exact h1
    have hcoeff_eq : F.coeff s = (G.homogeneousComponent (degM sGmin) *
        H.homogeneousComponent (degM sHmin)).coeff s := by
      rw [hGH, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      have hpqs : pq.1 + pq.2 = s := Finset.mem_antidiagonal.mp hpq
      have hsum_deg : degM pq.1 + degM pq.2 = degM s := by
        dsimp only [degM]; rw [← hpqs, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases h1 : pq.1 ∈ G.support
      · by_cases h2 : pq.2 ∈ H.support
        · have hl1 := hGmin pq.1 h1; have hl2 := hHmin pq.2 h2
          rw [ite_eq_left (by change degM pq.1 = degM sGmin; omega),
            ite_eq_left (by change degM pq.2 = degM sHmin; omega)]
        · rw [notMem_support_iff.mp h2]; split_ifs <;> simp
      · rw [notMem_support_iff.mp h1]; split_ifs <;> simp
    have hFs : F.coeff s ≠ 0 := by rw [hcoeff_eq]; exact mem_support_iff.mp hs
    have hFd : degM s = d := by
      have h1 := hF_hom hFs; simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1; exact h1
    omega
  have hmax_eq : degM sGmax + degM sHmax = d := by
    have hprod_ne : G.homogeneousComponent (degM sGmax) * H.homogeneousComponent (degM sHmax) ≠ 0 :=
      mul_ne_zero (hpart_ne G (degM sGmax) ⟨sGmax, hsGmax, rfl⟩)
        (hpart_ne H (degM sHmax) ⟨sHmax, hsHmax, rfl⟩)
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
    have hdeg_s : degM s = degM sGmax + degM sHmax := by
      have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous (degM sGmax) G).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous (degM sHmax) H)
      have h1 := hhom (mem_support_iff.mp hs)
      simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1; exact h1
    have hcoeff_eq : F.coeff s = (G.homogeneousComponent (degM sGmax) *
        H.homogeneousComponent (degM sHmax)).coeff s := by
      rw [hGH, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      have hpqs : pq.1 + pq.2 = s := Finset.mem_antidiagonal.mp hpq
      have hsum_deg : degM pq.1 + degM pq.2 = degM s := by
        dsimp only [degM]; rw [← hpqs, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases h1 : pq.1 ∈ G.support
      · by_cases h2 : pq.2 ∈ H.support
        · have hl1 := hGmax pq.1 h1; have hl2 := hHmax pq.2 h2
          rw [ite_eq_left (by change degM pq.1 = degM sGmax; omega),
            ite_eq_left (by change degM pq.2 = degM sHmax; omega)]
        · rw [notMem_support_iff.mp h2]; split_ifs <;> simp
      · rw [notMem_support_iff.mp h1]; split_ifs <;> simp
    have hFs : F.coeff s ≠ 0 := by rw [hcoeff_eq]; exact mem_support_iff.mp hs
    have hFd : degM s = d := by
      have h1 := hF_hom hFs; simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1; exact h1
    omega
  refine ⟨degM sGmin, fun s hs ↦ ?_⟩
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]
  have h1 := hGmin s (mem_support_iff.mpr hs)
  have h2 := hGmax s (mem_support_iff.mpr hs)
  have h3 := hHmin sHmax hsHmax
  have h4 := hGmin sGmax hsGmax
  change degM s = degM sGmin; omega

/-- **Individual Translation-Invariance of Coprime Homogeneous Pairs:**
If `H₀, L₀` are nonzero, homogeneous, and coprime, and their ratio is invariant under `w ↦ w + t • v`,
then `H₀` and `L₀` are EACH individually invariant under `w ↦ w + t • v`! -/
private theorem eval_add_smul_of_relPrime_homog_inv [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {H₀ L₀ : MvPolynomial σ K} {dH : ℕ}
    (hH0_ne : H₀ ≠ 0) (hH0_hom : H₀.IsHomogeneous dH) (hRP : IsRelPrime H₀ L₀)
    {v : σ → K}
    (hinv : ∀ (w : σ → K) (t : K),
      eval (w + t • v) H₀ * eval w L₀ = eval w H₀ * eval (w + t • v) L₀) :
    ∀ (w : σ → K) (t : K), eval (w + t • v) H₀ = eval w H₀ := by
  intro w₀ t
  let shiftV : σ → MvPolynomial σ K := fun u ↦ X u + C (t * v u)
  have hev_sh (F : MvPolynomial σ K) (w : σ → K) :
      eval w (aeval shiftV F) = eval (w + t • v) F := by
    rw [eval_aeval_aw]
    exact congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun u ↦ by simp [shiftV])
  have hpoly : aeval shiftV H₀ * L₀ = H₀ * aeval shiftV L₀ :=
    MvPolynomial.funext fun w ↦ by simp only [map_mul, hev_sh]; exact hinv w t
  have hdvd : H₀ ∣ aeval shiftV H₀ := hRP.dvd_of_dvd_mul_right ⟨aeval shiftV L₀, hpoly⟩
  obtain ⟨q, hq⟩ := hdvd
  -- Show `(q - 1) * H₀ = 0` by evaluating along `s ↦ s • w` for every `w` with `eval w H₀ ≠ 0`!
  have hq_one : q = 1 := by
    have hprod0 : (q - 1) * H₀ = 0 := by
      refine MvPolynomial.funext fun w ↦ ?_
      rw [map_zero, map_mul, map_sub, map_one]
      by_cases hw : eval w H₀ = 0
      · rw [hw, mul_zero]
      · let fScale : σ → Polynomial K := fun u ↦ Polynomial.C (w u) * Polynomial.X
        let fShift : σ → Polynomial K := fun u ↦ Polynomial.C (w u) * Polynomial.X + Polynomial.C (t * v u)
        let qP : Polynomial K := aeval fScale q
        let pP : Polynomial K := aeval fShift H₀
        have hev_scale (F : MvPolynomial σ K) (s : K) :
            (aeval fScale F).eval s = eval (s • w) F := by
          induction F using MvPolynomial.induction_on with
          | C a => simp
          | add P₁ P₂ h₁ h₂ => simp only [map_add, Polynomial.eval_add, h₁, h₂]
          | mul_X P₁ u h₁ =>
            simp only [map_mul, Polynomial.eval_mul, aeval_X, eval_X, fScale, Polynomial.eval_C,
              Polynomial.eval_X, Pi.smul_apply, smul_eq_mul, h₁]; ring
        have hev_shiftP (F : MvPolynomial σ K) (s : K) :
            (aeval fShift F).eval s = eval (s • w + t • v) F := by
          induction F using MvPolynomial.induction_on with
          | C a => simp
          | add P₁ P₂ h₁ h₂ => simp only [map_add, Polynomial.eval_add, h₁, h₂]
          | mul_X P₁ u h₁ =>
            rw [map_mul, Polynomial.eval_mul, h₁, aeval_X, map_mul, eval_X]
            simp only [fShift, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hP_eq : pP = Polynomial.C (eval w H₀) * Polynomial.X ^ dH * qP := by
          refine Polynomial.funext fun s ↦ ?_
          rw [show pP.eval s = eval (s • w + t • v) H₀ from hev_shiftP H₀ s,
            Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, hev_scale]
          have h1 := congrArg (MvPolynomial.eval (s • w)) hq
          rw [hev_sh, map_mul] at h1
          have hhom_s : eval (s • w) H₀ = s ^ dH * eval w H₀ := by
            conv_lhs => rw [H₀.as_sum, map_sum]
            conv_rhs => rw [H₀.as_sum, map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
            have hmd : ∑ u ∈ m.support, m u = dH := by
              have h1 := hH0_hom (mem_support_iff.mp hm)
              simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1; exact h1
            have hprod : ∏ u ∈ m.support, (s • w) u ^ m u = s ^ dH * ∏ u ∈ m.support, w u ^ m u := by
              simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
                Finset.prod_pow_eq_pow_sum, hmd]
            rw [hprod]; ring
          rw [h1, hhom_s]; ring
        -- Compute `pP.coeff dH = eval w H₀` and `pP.coeff n = 0` for `n > dH`!
        have hmon_deg (m : σ →₀ ℕ) (hm : m.sum (fun _ e ↦ e) = dH) :
            (∏ u ∈ m.support, fShift u ^ m u).coeff dH = (∏ u ∈ m.support, w u ^ m u) ∧
            ∀ n > dH, (∏ u ∈ m.support, fShift u ^ m u).coeff n = 0 := by
          have hgen : ∀ (S : Finset σ),
              (∏ u ∈ S, fShift u ^ m u).coeff (∑ u ∈ S, m u) = (∏ u ∈ S, w u ^ m u) ∧
              ∀ n > ∑ u ∈ S, m u, (∏ u ∈ S, fShift u ^ m u).coeff n = 0 := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
              refine ⟨by simp, fun n hn ↦ by
                simp only [Finset.sum_empty] at hn; simp [Polynomial.coeff_one, Nat.ne_of_gt hn]⟩
            | @insert u S hu ih =>
              rw [Finset.prod_insert hu, Finset.prod_insert hu, Finset.sum_insert hu]
              have hpow : ∀ k : ℕ, (fShift u ^ k).coeff k = w u ^ k ∧
                  ∀ n > k, (fShift u ^ k).coeff n = 0 := by
                intro k
                induction k with
                | zero =>
                  refine ⟨by simp, fun n hn ↦ by simp [Polynomial.coeff_one, Nat.ne_of_gt hn]⟩
                | succ k ihk =>
                  rw [pow_succ, pow_succ]
                  have hlin (n : ℕ) : (fShift u ^ k * fShift u).coeff n =
                      (if 0 < n then (fShift u ^ k).coeff (n - 1) * w u else 0) +
                      (fShift u ^ k).coeff n * (t * v u) := by
                    dsimp only [fShift]
                    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
                      show fShift u ^ k * (Polynomial.C (w u) * Polynomial.X) =
                        (fShift u ^ k * Polynomial.C (w u)) * Polynomial.X by ring]
                    cases n with
                    | zero => simp
                    | succ n =>
                      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
                        ite_eq_left (Nat.succ_pos n), Nat.add_sub_cancel]
                  refine ⟨?_, ?_⟩
                  · rw [hlin (k + 1), ite_eq_left (Nat.succ_pos k), Nat.add_sub_cancel,
                      ihk.1, ihk.2 (k + 1) (Nat.lt_succ_self k), zero_mul, add_zero]
                  · intro n hn
                    rw [hlin n, ihk.2 n (by omega), zero_mul, add_zero]
                    split_ifs with hpos
                    · rw [ihk.2 (n - 1) (by omega), zero_mul]
                    · rfl
              refine ⟨?_, ?_⟩
              · rw [Polynomial.coeff_mul, Finset.sum_eq_single (m u, ∑ x ∈ S, m x)]
                · rw [(hpow (m u)).1, ih.1]
                · rintro ⟨a₁, a₂⟩ ha hne
                  have hsum := Finset.mem_antidiagonal.mp ha
                  by_cases hlt : m u < a₁
                  · rw [(hpow (m u)).2 a₁ hlt, zero_mul]
                  · have hlt2 : ∑ x ∈ S, m x < a₂ := by
                      simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
                    rw [ih.2 a₂ hlt2, mul_zero]
                · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : m u + ∑ x ∈ S, m x = m u + ∑ x ∈ S, m x)) h
              · intro n hn
                rw [Polynomial.coeff_mul]
                refine Finset.sum_eq_zero fun pq hpq ↦ ?_
                have hsum := Finset.mem_antidiagonal.mp hpq
                by_cases hlt : m u < pq.1
                · rw [(hpow (m u)).2 pq.1 hlt, zero_mul]
                · rw [ih.2 pq.2 (by omega), mul_zero]
          have hsum_eq : ∑ u ∈ m.support, m u = dH := hm
          simpa only [hsum_eq] using hgen m.support
        have hpP_top : pP.coeff dH = eval w H₀ := by
          dsimp only [pP]
          conv_lhs => rw [H₀.as_sum, map_sum, Polynomial.finsetSum_coeff]
          conv_rhs => rw [H₀.as_sum, map_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [aeval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
          have hmd : m.sum (fun _ e ↦ e) = dH := by
            have h1 := hH0_hom (mem_support_iff.mp hm)
            simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1; exact h1
          change (Polynomial.C (H₀.coeff m) * ∏ u ∈ m.support, fShift u ^ m u).coeff dH = _
          rw [Polynomial.coeff_C_mul, (hmon_deg m hmd).1]
        have hpP_gt (n : ℕ) (hn : dH < n) : pP.coeff n = 0 := by
          dsimp only [pP]
          conv_lhs => rw [H₀.as_sum, map_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [aeval_monomial, Finsupp.prod]
          have hmd : m.sum (fun _ e ↦ e) = dH := by
            have h1 := hH0_hom (mem_support_iff.mp hm)
            simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1; exact h1
          change (Polynomial.C (H₀.coeff m) * ∏ u ∈ m.support, fShift u ^ m u).coeff n = 0
          rw [Polynomial.coeff_C_mul, (hmon_deg m hmd).2 n hn, mul_zero]
        have hqP_coeff (k : ℕ) : (Polynomial.C (eval w H₀) * Polynomial.X ^ dH * qP).coeff (dH + k) =
            eval w H₀ * qP.coeff k := by
          rw [add_comm, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul]
        have hqP0 : qP.coeff 0 = 1 := by
          have h := hqP_coeff 0
          rw [add_zero, ← hP_eq, hpP_top] at h
          exact mul_left_cancel₀ hw (by rw [h.symm, mul_one])
        have hqP_gt (k : ℕ) (hk : 0 < k) : qP.coeff k = 0 := by
          have h := hqP_coeff k
          rw [← hP_eq, hpP_gt (dH + k) (by omega)] at h
          exact (mul_eq_zero.mp h.symm).resolve_left hw
        have hqP_one : qP = 1 := by
          ext n; cases n with
          | zero => simp [hqP0]
          | succ k => simp [Polynomial.coeff_one, hqP_gt (k + 1) (Nat.succ_pos k)]
        have hev1 := congrArg (fun P : Polynomial K ↦ P.eval 1) hqP_one
        rw [hev_scale, one_smul, Polynomial.eval_one] at hev1
        rw [hev1, sub_self, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hH0_ne)
  rw [hq_one, mul_one] at hq
  have h := congrArg (MvPolynomial.eval w₀) hq
  rwa [hev_sh] at h

/-- `P2AltPoly g₀` is NOT invariant under translation by `e10 0 + e10 1`. -/
private theorem P2AltPoly_not_inv_e01 {g₀ : K} (hg₀ : g₀ ≠ 0) :
    eval (e10 5 + (1 : K) • (e10 0 + e10 1)) (P2AltPoly g₀) ≠ eval (e10 5) (P2AltPoly g₀) := by
  have h1 : eval (e10 5) (P2AltPoly g₀) = 0 := by
    simp [P2AltPoly, e10]
  have h2 : eval (e10 5 + (1 : K) • (e10 0 + e10 1)) (P2AltPoly g₀) = -(g₀ ^ 2) := by
    simp [P2AltPoly, e10]
  rw [h1, h2]; exact neg_ne_zero.mpr (pow_ne_zero 2 hg₀)

set_option maxHeartbeats 800000 in
/-- At `g = (g₀, -g₀, g₀, -g₀)`, `a = 0`, `c = (c₀, -c₀, c₀, -c₀)`, the covector
`w3Cov15_bot g (-c₀ * g₀) 0` is `tauUp`-invariant across all faces `i, j : Fin 5`! -/
private theorem vBotAlt_tauUp_inv (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg1 : g 1 = -g 0) (hg2 : g 2 = g 0) (hg3 : g 3 = -g 0)
    (ha0 : ∀ r : Fin 6, a r = 0)
    (hc1 : c 1 = -c 0) (hc2 : c 2 = c 0) (hc3 : c 3 = -c 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (i j : Fin 5) (η : Vertex 5 → K) :
    ∑ v : Vertex 4, w3Cov15_bot g (-(c 0 * g 0)) 0 v * tauUp R b η i v =
      ∑ v : Vertex 4, w3Cov15_bot g (-(c 0 * g 0)) 0 v * tauUp R b η j v := by
  have hdot (m : Fin 5) :
      ∑ v : Vertex 4, w3Cov15_bot g (-(c 0 * g 0)) 0 v * tauUp R b η m v =
        -(c 0 * g 0) * (η (sing5V_aw 0) - η (sing5V_aw 1) + η (sing5V_aw 2) - η (sing5V_aw 3) + η (sing5V_aw 4)) +
        g 0 ^ 2 * (η (edgeV 0) - η (edgeV 1) + η (edgeV 2) - η (edgeV 3) + η (edgeV 4) -
          η (edgeV 5) + η (edgeV 6) + η (edgeV 7) - η (edgeV 8) + η (edgeV 9)) := by
    rw [sum_w3Cov15_bot_eq]
    have h0w1 : ∑ p : Fin 4, (0 : Fin 4 → K) p * tauUp R b η m (singV p) = 0 := by simp
    rw [h0w1, add_zero, tauUp_of_wt_lt_three (by decide), ins_true_bot4V_aw]
    have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    rw [Fin.sum_univ_def, hfr10]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    dsimp only [w23V, uCov10]
    rw [tauUp_of_wt_lt_three (by decide), tauUp_of_wt_lt_three (by decide),
      tauUp_of_wt_lt_three (by decide), tauUp_of_wt_lt_three (by decide),
      tauUp_of_wt_lt_three (by decide), tauUp_of_wt_lt_three (by decide),
      hW123, hW123, hW123, hW123]
    simp only [ha0, zero_mul, Finset.sum_const_zero, add_zero, Fin.sum_univ_four]
    rw [hg1, hg2, hg3, hc1, hc2, hc3]
    fin_cases m <;>
      · dsimp only
        simp only [
          show (⟨0, by decide⟩ : Fin 5) = 0 from rfl, show (⟨1, by decide⟩ : Fin 5) = 1 from rfl,
          show (⟨2, by decide⟩ : Fin 5) = 2 from rfl, show (⟨3, by decide⟩ : Fin 5) = 3 from rfl,
          show (⟨4, by decide⟩ : Fin 5) = 4 from rfl,
          show (0 : Fin 5).succAbove (0 : Fin 4) = 1 by decide,
          show (0 : Fin 5).succAbove (1 : Fin 4) = 2 by decide,
          show (0 : Fin 5).succAbove (2 : Fin 4) = 3 by decide,
          show (0 : Fin 5).succAbove (3 : Fin 4) = 4 by decide,
          show (1 : Fin 5).succAbove (0 : Fin 4) = 0 by decide,
          show (1 : Fin 5).succAbove (1 : Fin 4) = 2 by decide,
          show (1 : Fin 5).succAbove (2 : Fin 4) = 3 by decide,
          show (1 : Fin 5).succAbove (3 : Fin 4) = 4 by decide,
          show (2 : Fin 5).succAbove (0 : Fin 4) = 0 by decide,
          show (2 : Fin 5).succAbove (1 : Fin 4) = 1 by decide,
          show (2 : Fin 5).succAbove (2 : Fin 4) = 3 by decide,
          show (2 : Fin 5).succAbove (3 : Fin 4) = 4 by decide,
          show (3 : Fin 5).succAbove (0 : Fin 4) = 0 by decide,
          show (3 : Fin 5).succAbove (1 : Fin 4) = 1 by decide,
          show (3 : Fin 5).succAbove (2 : Fin 4) = 2 by decide,
          show (3 : Fin 5).succAbove (3 : Fin 4) = 4 by decide,
          show (4 : Fin 5).succAbove (0 : Fin 4) = 0 by decide,
          show (4 : Fin 5).succAbove (1 : Fin 4) = 1 by decide,
          show (4 : Fin 5).succAbove (2 : Fin 4) = 2 by decide,
          show (4 : Fin 5).succAbove (3 : Fin 4) = 3 by decide]
        -- Rewrite concrete `Fin.insertNth` applications via `decide` on `Vertex 5`:
        simp only [
          show (Fin.insertNth (0 : Fin 5) true (w2V 0)) = edgeV 4 by decide,
          show (Fin.insertNth (0 : Fin 5) true (w2V 1)) = edgeV 5 by decide,
          show (Fin.insertNth (0 : Fin 5) true (w2V 2)) = edgeV 6 by decide,
          show (Fin.insertNth (0 : Fin 5) true (w2V 3)) = edgeV 7 by decide,
          show (Fin.insertNth (0 : Fin 5) true (w2V 4)) = edgeV 8 by decide,
          show (Fin.insertNth (0 : Fin 5) true (w2V 5)) = edgeV 9 by decide,
          show (Fin.insertNth (1 : Fin 5) true (w2V 0)) = edgeV 1 by decide,
          show (Fin.insertNth (1 : Fin 5) true (w2V 1)) = edgeV 2 by decide,
          show (Fin.insertNth (1 : Fin 5) true (w2V 2)) = edgeV 3 by decide,
          show (Fin.insertNth (1 : Fin 5) true (w2V 3)) = edgeV 7 by decide,
          show (Fin.insertNth (1 : Fin 5) true (w2V 4)) = edgeV 8 by decide,
          show (Fin.insertNth (1 : Fin 5) true (w2V 5)) = edgeV 9 by decide,
          show (Fin.insertNth (2 : Fin 5) true (w2V 0)) = edgeV 0 by decide,
          show (Fin.insertNth (2 : Fin 5) true (w2V 1)) = edgeV 2 by decide,
          show (Fin.insertNth (2 : Fin 5) true (w2V 2)) = edgeV 3 by decide,
          show (Fin.insertNth (2 : Fin 5) true (w2V 3)) = edgeV 5 by decide,
          show (Fin.insertNth (2 : Fin 5) true (w2V 4)) = edgeV 6 by decide,
          show (Fin.insertNth (2 : Fin 5) true (w2V 5)) = edgeV 9 by decide,
          show (Fin.insertNth (3 : Fin 5) true (w2V 0)) = edgeV 0 by decide,
          show (Fin.insertNth (3 : Fin 5) true (w2V 1)) = edgeV 1 by decide,
          show (Fin.insertNth (3 : Fin 5) true (w2V 2)) = edgeV 3 by decide,
          show (Fin.insertNth (3 : Fin 5) true (w2V 3)) = edgeV 4 by decide,
          show (Fin.insertNth (3 : Fin 5) true (w2V 4)) = edgeV 6 by decide,
          show (Fin.insertNth (3 : Fin 5) true (w2V 5)) = edgeV 8 by decide,
          show (Fin.insertNth (4 : Fin 5) true (w2V 0)) = edgeV 0 by decide,
          show (Fin.insertNth (4 : Fin 5) true (w2V 1)) = edgeV 1 by decide,
          show (Fin.insertNth (4 : Fin 5) true (w2V 2)) = edgeV 2 by decide,
          show (Fin.insertNth (4 : Fin 5) true (w2V 3)) = edgeV 4 by decide,
          show (Fin.insertNth (4 : Fin 5) true (w2V 4)) = edgeV 5 by decide,
          show (Fin.insertNth (4 : Fin 5) true (w2V 5)) = edgeV 7 by decide,
          show (Fin.insertNth (0 : Fin 5) false (singV 0)) = sing5V_aw 1 by decide,
          show (Fin.insertNth (0 : Fin 5) false (singV 1)) = sing5V_aw 2 by decide,
          show (Fin.insertNth (0 : Fin 5) false (singV 2)) = sing5V_aw 3 by decide,
          show (Fin.insertNth (0 : Fin 5) false (singV 3)) = sing5V_aw 4 by decide,
          show (Fin.insertNth (1 : Fin 5) false (singV 0)) = sing5V_aw 0 by decide,
          show (Fin.insertNth (1 : Fin 5) false (singV 1)) = sing5V_aw 2 by decide,
          show (Fin.insertNth (1 : Fin 5) false (singV 2)) = sing5V_aw 3 by decide,
          show (Fin.insertNth (1 : Fin 5) false (singV 3)) = sing5V_aw 4 by decide,
          show (Fin.insertNth (2 : Fin 5) false (singV 0)) = sing5V_aw 0 by decide,
          show (Fin.insertNth (2 : Fin 5) false (singV 1)) = sing5V_aw 1 by decide,
          show (Fin.insertNth (2 : Fin 5) false (singV 2)) = sing5V_aw 3 by decide,
          show (Fin.insertNth (2 : Fin 5) false (singV 3)) = sing5V_aw 4 by decide,
          show (Fin.insertNth (3 : Fin 5) false (singV 0)) = sing5V_aw 0 by decide,
          show (Fin.insertNth (3 : Fin 5) false (singV 1)) = sing5V_aw 1 by decide,
          show (Fin.insertNth (3 : Fin 5) false (singV 2)) = sing5V_aw 2 by decide,
          show (Fin.insertNth (3 : Fin 5) false (singV 3)) = sing5V_aw 4 by decide,
          show (Fin.insertNth (4 : Fin 5) false (singV 0)) = sing5V_aw 0 by decide,
          show (Fin.insertNth (4 : Fin 5) false (singV 1)) = sing5V_aw 1 by decide,
          show (Fin.insertNth (4 : Fin 5) false (singV 2)) = sing5V_aw 2 by decide,
          show (Fin.insertNth (4 : Fin 5) false (singV 3)) = sing5V_aw 3 by decide,
          show (Fin.insertNth (0 : Fin 5) false (lagW3 0)) = edgeV 0 by decide,
          show (Fin.insertNth (0 : Fin 5) false (lagW3 1)) = edgeV 1 by decide,
          show (Fin.insertNth (0 : Fin 5) false (lagW3 2)) = edgeV 2 by decide,
          show (Fin.insertNth (0 : Fin 5) false (lagW3 3)) = edgeV 3 by decide,
          show (Fin.insertNth (1 : Fin 5) false (lagW3 0)) = edgeV 0 by decide,
          show (Fin.insertNth (1 : Fin 5) false (lagW3 1)) = edgeV 4 by decide,
          show (Fin.insertNth (1 : Fin 5) false (lagW3 2)) = edgeV 5 by decide,
          show (Fin.insertNth (1 : Fin 5) false (lagW3 3)) = edgeV 6 by decide,
          show (Fin.insertNth (2 : Fin 5) false (lagW3 0)) = edgeV 1 by decide,
          show (Fin.insertNth (2 : Fin 5) false (lagW3 1)) = edgeV 4 by decide,
          show (Fin.insertNth (2 : Fin 5) false (lagW3 2)) = edgeV 7 by decide,
          show (Fin.insertNth (2 : Fin 5) false (lagW3 3)) = edgeV 8 by decide,
          show (Fin.insertNth (3 : Fin 5) false (lagW3 0)) = edgeV 2 by decide,
          show (Fin.insertNth (3 : Fin 5) false (lagW3 1)) = edgeV 5 by decide,
          show (Fin.insertNth (3 : Fin 5) false (lagW3 2)) = edgeV 7 by decide,
          show (Fin.insertNth (3 : Fin 5) false (lagW3 3)) = edgeV 9 by decide,
          show (Fin.insertNth (4 : Fin 5) false (lagW3 0)) = edgeV 3 by decide,
          show (Fin.insertNth (4 : Fin 5) false (lagW3 1)) = edgeV 6 by decide,
          show (Fin.insertNth (4 : Fin 5) false (lagW3 2)) = edgeV 8 by decide,
          show (Fin.insertNth (4 : Fin 5) false (lagW3 3)) = edgeV 9 by decide]
        ring
  rw [hdot i, hdot j]

/-! ### 4. Auxiliary `MvPolynomial` & Layered Helpers for `AllW3` -/

private theorem eval_allDegA_aw (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA Q) =
      eval ![x₁, x₂, t] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, t] (allDegGamma Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem eval_allDegB_aw (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB Q) =
      eval ![x₁, x₂, t] (allDegBeta Q) * x₀ + eval ![x₁, x₂, t] (allDegDelta Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem eval_layer_A_aw {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ x₃ t : K) :
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t) (pderiv top4V Q) =
      eval ![x₀, x₁, x₂, x₃] (allDegA Q) := by
  have h0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t) (pderiv top4V Q) =
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) := by
    have hpd0 : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    rw [(pderiv top4V Q).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun v hv ↦ ?_
    have hne : v ≠ top4V := fun heq ↦ by
      subst heq; exact Finsupp.mem_support_iff.mp hv
        (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hpd0))
    have hle := wt_v4_le4_aw v
    have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ hne (eq_top4V_of_wt4_aw v h4)
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with
      h | h | h | h <;> simp [topProfile, h]
  rw [h0, ← eval_topA]
  exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1

private theorem eval_layer_B_aw {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ x₃ t : K) :
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t) (killVarBT top4V Q) =
      eval ![x₀, x₁, x₂, x₃] (allDegB Q) := by
  rw [eval_killVarBT]
  have hu0 : update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) t) top4V 0 = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
    · have hle := wt_v4_le4_aw v
      have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_aw v h4)
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with
        h | h | h | h <;> simp [hv, topProfile, h]
  rw [hu0, ← eval_topB]
  exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).2

private theorem s2_layered_setup_aw
    {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    {x₀ x₁ x₂ x₃ : K}
    (hαm : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hAx : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0) :
    (∀ m : Fin 5, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0) ∧
    (∀ i : Fin 5, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i = layU Q x₀ x₁ x₂ x₃) ∧
    eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 ∧
    eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
  have hMA := hC.multiAffine
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
  set φ := x4Val Q x
  have hmid : midTriple x = ![x₁, x₂, x₃] := by funext i; fin_cases i <;> rfl
  have hlow (m : Fin 5) : lower4 (layB x₀ x₁ x₂ x₃) m = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      simp [lower4, ext0, wt_ins_false_top4V_aw m, topProfile, show Cube.weight top4V = 4 by decide]
    · simp only [lower4, ext0, layB, w3PerturbInit, wt_ins_false_eq_aw m v]
      have hle := wt_v4_le4_aw v
      have hw4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (eq_top4V_of_wt4_aw v h4)
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 by omega) with h | h | h | h <;> simp [topProfile, h]
  have hreg (m : Fin 5) : eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0 := by
    rw [hlow m, eval_layer_A_aw hMA]; exact hAx
  have hφ : lowVal Q (layB x₀ x₁ x₂ x₃) = fun _ ↦ φ := by
    funext m; unfold lowVal
    rw [hlow m, eval_layer_A_aw hMA, eval_layer_B_aw hMA]
    have hN' := hAx; rw [eval_allDegA_aw] at hN' ⊢; rw [eval_allDegB_aw]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    have hφ_eq : φ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q) := by
      dsimp only [φ, x4Val]; rw [hmid]
    rw [hφ_eq, div_eq_div_iff hN' hαm]; linear_combination (-1 : K) * hd
  have hU (i : Fin 5) : upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i =
      layU Q x₀ x₁ x₂ x₃ := by
    rw [hφ]
    funext v
    have hw := ins_true_wt_aw i v
    have hle := wt_v4_le4_aw v
    unfold upLimB layU topProfile
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · rw [dite_eq_left (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4)]
      simp [layB, w3PerturbInit, hw, h]
    · rw [dite_eq_left (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4)]
      simp [layB, w3PerturbInit, hw, h]
    · rw [dite_eq_left (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4)]
      simp [layB, w3PerturbInit, hw, h]
    · rw [dite_eq_right (by omega : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4),
        ite_eq_left (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4)]
      simp [h, φ, x]
    · rw [dite_eq_right (by omega : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4),
        ite_eq_right (by omega : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 4)]
      simp [h]
  have hshift : shift4Val Q x = ![x₁, x₂, x₃, φ] := rfl
  have hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hαm
  have hAU : eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαx
    rw [hA1, map_zero, hshift] at h
    unfold layU; rw [eval_layer_A_aw hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαx)
  have hBU : eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαx
    rw [hB1, map_zero, hshift] at h
    unfold layU; rw [eval_layer_B_aw hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαx)
  exact ⟨hreg, hU, hAU, hBU⟩

private theorem botTopDisc_deg_zero_aw {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (m : Fin 3 → K) (rBT : ℕ) :
    (homogPartBT rBT (shiftPolyBT (midProf m) (botTopDisc Q))).degreeOf bot4V = 0 ∧
    (homogPartBT rBT (shiftPolyBT (midProf m) (botTopDisc Q))).degreeOf top4V = 0 := by
  have hdeg_sh (v : Vertex 4) (h0 : (botTopDisc Q).degreeOf v = 0) :
      (homogPartBT rBT (shiftPolyBT (midProf m) (botTopDisc Q))).degreeOf v = 0 := by
    apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro s hs
    rw [mem_support_iff, coeff_homogPartBT] at hs
    split_ifs at hs with h
    · have hle_sh : (shiftPolyBT (midProf m) (botTopDisc Q)).degreeOf v ≤ 0 := by
        unfold shiftPolyBT; conv_lhs => rw [(botTopDisc Q).as_sum]; rw [eval₂_sum]
        refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun t ht ↦ ?_)
        rw [eval₂_monomial]; refine (degreeOf_mul_le v _ _).trans ?_
        rw [degreeOf_C, zero_add, Finsupp.prod]
        have ht0 : t v = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v ht).trans_eq h0)
        refine (degreeOf_prod_le v _ _).trans (Finset.sum_nonpos fun u hu ↦ ?_)
        have hne_u : u ≠ v := fun heq ↦ by subst heq; exact Finsupp.mem_support_iff.mp hu ht0
        have hle1 := degreeOf_pow_le v (X u + C (midProf m u)) (t u)
        have h0u : (X u + C (midProf m u)).degreeOf v = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
          · rw [degreeOf_X, ite_eq_right hne_u.symm]
          · rw [degreeOf_C]
        rw [h0u, mul_zero] at hle1; omega
      exact (monomial_le_degreeOf v (mem_support_iff.mpr hs)).trans hle_sh
    · exact absurd rfl hs
  refine ⟨hdeg_sh bot4V ?_, hdeg_sh top4V ?_⟩
  · unfold botTopDisc botTopC11 botTopC00 botTopC10 botTopC01
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le bot4V _ _).trans (max_le ?_ ?_))
    · exact (degreeOf_mul_le bot4V _ _).trans (by
        rw [degreeOf_pderiv_self_eq_zero_bt ((pderiv_degreeOf_le_bt top4V bot4V Q).trans (hMA bot4V)),
          degreeOf_killVarBT_self])
    · exact (degreeOf_mul_le bot4V _ _).trans (by
        rw [degreeOf_pderiv_self_eq_zero_bt ((degreeOf_killVarBT_le top4V bot4V Q).trans (hMA bot4V)),
          degreeOf_killVarBT_self])
  · have hpt : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    have hkt : (killVarBT top4V Q).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V Q
    unfold botTopDisc botTopC11 botTopC00 botTopC10 botTopC01
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
    · exact (degreeOf_mul_le top4V _ _).trans (by
        rw [Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt bot4V top4V _).trans_eq hpt),
          Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le bot4V top4V _).trans_eq hkt)])
    · exact (degreeOf_mul_le top4V _ _).trans (by
        rw [Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt bot4V top4V _).trans_eq hkt),
          Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le bot4V top4V _).trans_eq hpt)])

private theorem eval_A10Poly_aw (g : Fin 4 → K) (i : Fin 5) (e : Fin 10 → K) :
    (fun k : Fin 10 ↦ eval e (A10Poly g i k)) = A10Mat g i e := by
  funext k
  have h := eval_aeval_A10Poly g i (X k) e
  simpa only [aeval_X, eval_X] using h

private theorem isHomogeneous_aeval_A10Poly_aw {g : Fin 4 → K} (i : Fin 5)
    {P : MvPolynomial (Fin 10) K} {d : ℕ} (hP : P.IsHomogeneous d) :
    (aeval (A10Poly g i) P).IsHomogeneous d := by
  have hlin (k : Fin 10) : (A10Poly g i k).IsHomogeneous 1 := by
    unfold A10Poly linPoly10
    refine IsHomogeneous.sum _ _ _ fun r _ ↦ ?_
    simpa only [zero_add] using (isHomogeneous_C (σ := Fin 10) (A10Mat g i (e10 r) k)).mul (isHomogeneous_X K r)
  conv_lhs => rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  rw [aeval_monomial, Finsupp.prod]
  have hprod : (∏ k ∈ m.support, A10Poly g i k ^ m k).IsHomogeneous (∑ k ∈ m.support, m k) := by
    induction m.support using Finset.induction_on with
    | empty => simp [isHomogeneous_one (Fin 10) K]
    | @insert k s hks ih =>
      rw [Finset.prod_insert hks, Finset.sum_insert hks]
      simpa only [one_mul] using ((hlin k).pow (m k)).mul ih
  have hm_sum : ∑ k ∈ m.support, m k = d := by
    have h1 := hP (mem_support_iff.mp hm)
    simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1; exact h1
  rw [hm_sum] at hprod
  rw [algebraMap_eq]
  simpa only [zero_add] using (isHomogeneous_C (σ := Fin 10) (P.coeff m)).mul hprod

private theorem isHomogeneous_zero_eq_C_aw {σ : Type*} {F : MvPolynomial σ K}
    (hF : F.IsHomogeneous 0) : F = C (F.coeff 0) := by
  classical
  ext s; rw [coeff_C]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
    have h0 : s.sum (fun _ e ↦ e) = 0 := by
      have h1 := hF hne
      simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1; exact h1
    apply hs; ext v
    by_cases hv : v ∈ s.support
    · have hle : s v ≤ ∑ u ∈ s.support, s u :=
        Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hv
      change ∑ u ∈ s.support, s u = 0 at h0; rw [Finsupp.zero_apply]; omega
    · exact Finsupp.notMem_support_iff.mp hv

private theorem eq_C_mul_of_dvd_same_deg_aw {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P R : MvPolynomial σ K} {d : ℕ}
    (hP_ne : P ≠ 0) (hR_ne : R ≠ 0) (hP_hom : P.IsHomogeneous d) (hR_hom : R.IsHomogeneous d)
    (hdvd : P ∣ R) : ∃ c : K, c ≠ 0 ∧ R = C c * P := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := fun h0 ↦ hR_ne (by rw [hq, h0, mul_zero])
  obtain ⟨dq, hq_hom⟩ := isHomogeneous_of_dvd_aw hR_hom hR_ne ⟨P, by rw [hq, mul_comm]⟩
  have hdq0 : dq = 0 := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hR_ne
    have h1 := hR_hom (mem_support_iff.mp hs)
    have h2 := (hP_hom.mul hq_hom) (by rw [← hq]; exact mem_support_iff.mp hs)
    have : d + dq = d := h2.symm.trans h1
    omega
  rw [hdq0] at hq_hom
  set c : K := q.coeff 0
  have hqC : q = C c := isHomogeneous_zero_eq_C_aw hq_hom
  have hc_ne : c ≠ 0 := fun h0 ↦ hq_ne (by rw [hqC, h0, map_zero])
  exact ⟨c, hc_ne, by rw [hq, hqC, mul_comm]⟩

set_option maxHeartbeats 600000 in
private theorem isRelPrime_aeval_A10Poly_aw [Infinite K] {g : Fin 4 → K}
    (hg : ∀ q : Fin 4, g q ≠ 0) (i : Fin 5)
    {p r : MvPolynomial (Fin 10) K} (hRP : IsRelPrime p r) :
    IsRelPrime (aeval (A10Poly g i) p) (aeval (A10Poly g i) r) := by
  let invP : Fin 10 → MvPolynomial (Fin 10) K := fun k ↦
    ∑ s : Fin 10, C (A10MatInv g i (e10 s) k) * X s
  have heval_inv (y : Fin 10 → K) (k : Fin 10) : eval y (invP k) = A10MatInv g i y k := by
    dsimp only [invP]; rw [map_sum]
    have hlin : A10MatInv g i y k = ∑ s : Fin 10, A10MatInv g i (e10 s) k * y s := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      fin_cases i <;> fin_cases k <;> dsimp [A10MatInv, e10] <;> ring
    rw [hlin]; refine Finset.sum_congr rfl fun s _ ↦ by simp [eval_C, eval_X]
  have hinv_comp (f : MvPolynomial (Fin 10) K) : aeval invP (aeval (A10Poly g i) f) = f := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [eval_aeval_aw, eval_aeval_aw]
    have h1 : (fun t ↦ eval y (invP t)) = A10MatInv g i y := funext (heval_inv y)
    rw [h1, eval_A10Poly_aw g i (A10MatInv g i y), A10Mat_A10MatInv hg i y]
  have hfwd_comp (f : MvPolynomial (Fin 10) K) : aeval (A10Poly g i) (aeval invP f) = f := by
    refine MvPolynomial.funext fun e ↦ ?_
    rw [eval_aeval_aw, eval_aeval_aw, eval_A10Poly_aw]
    have h1 : (fun k ↦ eval (A10Mat g i e) (invP k)) = e := by
      funext k; rw [heval_inv, A10MatInv_A10Mat hg i e]
    rw [h1]
  intro d hdP hdR
  obtain ⟨u, hu⟩ := hdP; obtain ⟨v, hv⟩ := hdR
  have hd_u : IsUnit (aeval invP d) := hRP
    ⟨aeval invP u, by rw [← map_mul, ← hu, hinv_comp]⟩
    ⟨aeval invP v, by rw [← map_mul, ← hv, hinv_comp]⟩
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hd_u
  refine isUnit_iff_exists_inv.mpr ⟨aeval (A10Poly g i) w, ?_⟩
  have h := congrArg (aeval (A10Poly g i)) hw
  rwa [map_mul, map_one, hfwd_comp] at h

private theorem exists_rename_w23V_aw {P : MvPolynomial (Vertex 4) K}
    (h0 : ∀ v : Vertex 4, (v = top4V ∨ v = bot4V ∨ ∃ p : Fin 4, v = singV p) → P.degreeOf v = 0) :
    ∃ p : MvPolynomial (Fin 10) K, rename w23V p = P := by
  let proj : Vertex 4 → MvPolynomial (Fin 10) K := fun v ↦
    if v = w23V 0 then X 0 else if v = w23V 1 then X 1 else if v = w23V 2 then X 2
    else if v = w23V 3 then X 3 else if v = w23V 4 then X 4 else if v = w23V 5 then X 5
    else if v = w23V 6 then X 6 else if v = w23V 7 then X 7 else if v = w23V 8 then X 8
    else if v = w23V 9 then X 9 else 0
  have hproj_w23 (k : Fin 10) : proj (w23V k) = X k := by
    fin_cases k <;> simp [proj, w23V_injective.eq_iff]
  refine ⟨aeval proj P, ?_⟩
  conv_lhs => arg 2; rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [aeval_monomial, algebraMap_eq, map_mul, rename_C, Finsupp.prod, map_prod,
    monomial_eq, Finsupp.prod]
  congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hpos : s v ≠ 0 := Finsupp.mem_support_iff.mp hv
  by_cases hvt : v = top4V
  · exfalso; exact hpos (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hs).trans_eq (h0 v (Or.inl hvt))))
  · rcases v4_cases_ne_top_aw v hvt with rfl | ⟨q, rfl⟩ | ⟨k, rfl⟩
    · exfalso; exact hpos (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hs).trans_eq (h0 bot4V (Or.inr (Or.inl rfl)))))
    · exfalso; exact hpos (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (singV q) hs).trans_eq (h0 (singV q) (Or.inr (Or.inr ⟨q, rfl⟩)))))
    · rw [map_pow, hproj_w23 k, rename_X]

private theorem isHomogeneous_of_rename_w23V_aw {p : MvPolynomial (Fin 10) K} {d : ℕ}
    (h : (rename w23V p).IsHomogeneous d) : p.IsHomogeneous d := by
  intro s hs
  have hs' : (rename w23V p).coeff (Finsupp.mapDomain w23V s) ≠ 0 := by
    rw [coeff_rename_mapDomain w23V w23V_injective]; exact hs
  have h1 := h hs'
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1 ⊢
  rwa [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at h1

private theorem degreeOf_of_rename_w23V_aw {p : MvPolynomial (Fin 10) K} (k : Fin 10) :
    p.degreeOf k ≤ (rename w23V p).degreeOf (w23V k) := by
  rw [degreeOf_le_iff]; intro s hs
  have hs' : Finsupp.mapDomain w23V s ∈ (rename w23V p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain w23V w23V_injective]; exact mem_support_iff.mp hs
  have hle := monomial_le_degreeOf (w23V k) hs'
  have heq : (Finsupp.mapDomain w23V s) (w23V k) = s k := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_eq_single k]
    · simp
    · intro b _ hb; rw [Finsupp.single_apply]; exact ite_eq_right fun h ↦ absurd (w23V_injective h) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rwa [heq] at hle

private theorem isRelPrime_of_rename_w23V_aw {p r : MvPolynomial (Fin 10) K}
    (hRP : IsRelPrime (rename w23V p) (rename w23V r)) : IsRelPrime p r := by
  let proj : Vertex 4 → MvPolynomial (Fin 10) K := fun v ↦
    if v = w23V 0 then X 0 else if v = w23V 1 then X 1 else if v = w23V 2 then X 2
    else if v = w23V 3 then X 3 else if v = w23V 4 then X 4 else if v = w23V 5 then X 5
    else if v = w23V 6 then X 6 else if v = w23V 7 then X 7 else if v = w23V 8 then X 8
    else if v = w23V 9 then X 9 else 0
  have hleft (f : MvPolynomial (Fin 10) K) : aeval proj (rename w23V f) = f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X f₁ k h₁ =>
      have hk : proj (w23V k) = X k := by
        fin_cases k <;> simp [proj, w23V_injective.eq_iff]
      simp only [map_mul, rename_X, aeval_X, h₁, hk]
  intro d hdP hdR
  obtain ⟨u, hu⟩ := hdP; obtain ⟨v, hv⟩ := hdR
  have hdu : IsUnit (rename w23V d) := hRP
    ⟨rename w23V u, by rw [← map_mul, ← hu]⟩
    ⟨rename w23V v, by rw [← map_mul, ← hv]⟩
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hdu
  refine isUnit_iff_exists_inv.mpr ⟨aeval proj w, ?_⟩
  have h := congrArg (aeval proj) hw
  rwa [map_mul, map_one, hleft] at h

private theorem degreeOf_eq_zero_of_relPrime_inv_aw [Infinite K]
    {P R : MvPolynomial (Vertex 4) K} (hP_ne : P ≠ 0)
    (hRP : IsRelPrime P R) {v : Vertex 4} (hP_deg : P.degreeOf v ≤ 1) (hR_deg : R.degreeOf v ≤ 1)
    (hinv : ∀ (w : Vertex 4 → K) (t : K),
      eval (w + t • Pi.single v 1) P * eval w R = eval w P * eval (w + t • Pi.single v 1) R) :
    P.degreeOf v = 0 ∧ R.degreeOf v = 0 := by
  have hstep (w : Vertex 4 → K) :
      eval w (pderiv v P) * eval w R = eval w P * eval w (pderiv v R) := by
    have h1 := hinv w 1
    have hupd : w + (1 : K) • Pi.single v 1 = update w v (w v + 1) := by
      funext u
      by_cases hu : u = v
      · subst hu; simp
      · simp [hu]
    rw [hupd] at h1
    have hlin (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf v ≤ 1) :
        eval (update w v (w v + 1)) F = eval w F + eval w (pderiv v F) := by
      have hdecomp := eq_killVarBT_add_X_mul_pderiv (v := v) hF
      have hkv (a : K) : eval (update w v a) (killVarBT v F) = eval w (killVarBT v F) := by
        rw [(killVarBT v F).as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [eval_monomial, eval_monomial]; congr 1
        refine Finsupp.prod_congr fun u hu ↦ ?_
        have hne : u ≠ v := fun heq ↦ by
          subst u; exact Finsupp.mem_support_iff.mp hu
            (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hs).trans_eq (degreeOf_killVarBT_self v F)))
        rw [update_of_ne hne]
      have hpd (a : K) : eval (update w v a) (pderiv v F) = eval w (pderiv v F) := by
        have hpd0 : (pderiv v F).degreeOf v = 0 := degreeOf_pderiv_self_eq_zero_bt hF
        rw [(pderiv v F).as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [eval_monomial, eval_monomial]; congr 1
        refine Finsupp.prod_congr fun u hu ↦ ?_
        have hne : u ≠ v := fun heq ↦ by
          subst u; exact Finsupp.mem_support_iff.mp hu
            (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hs).trans_eq hpd0))
        rw [update_of_ne hne]
      conv_lhs => rw [hdecomp]
      conv_rhs => arg 1; rw [hdecomp]
      simp only [map_add, map_mul, eval_X, update_self, hkv, hpd]; ring
    rw [hlin P hP_deg, hlin R hR_deg] at h1; linear_combination h1
  have hpoly : pderiv v P * R = P * pderiv v R :=
    MvPolynomial.funext fun w ↦ by simp only [map_mul]; exact hstep w
  have hdvd : P ∣ pderiv v P := hRP.dvd_of_dvd_mul_right ⟨pderiv v R, hpoly⟩
  have hpdP0 : pderiv v P = 0 := by
    by_contra hne
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := fun h0 ↦ hne (by rw [hq, h0, mul_zero])
    have hdeg_sum := MvPolynomial.degreeOf_mul_eq (n := v) hP_ne hq_ne
    rw [← hq, degreeOf_pderiv_self_eq_zero_bt hP_deg] at hdeg_sum
    have hPv0 : P.degreeOf v = 0 := by omega
    apply hne; ext s; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv]
    have hc0 : P.coeff (s + Finsupp.single v 1) = 0 := by
      by_contra hnz
      have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hnz)).trans_eq hPv0
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    simp [hc0]
  have hpdR0 : pderiv v R = 0 := by
    rw [hpdP0, zero_mul] at hpoly
    exact (mul_eq_zero.mp hpoly.symm).resolve_left hP_ne
  have hdeg_of_pd {F : MvPolynomial (Vertex 4) K} (hF : F.degreeOf v ≤ 1) (hpd : pderiv v F = 0) :
      F.degreeOf v = 0 := by
    have hdec := eq_killVarBT_add_X_mul_pderiv (v := v) hF
    rw [hpd, mul_zero, add_zero] at hdec
    rw [hdec]; exact degreeOf_killVarBT_self v F
  exact ⟨hdeg_of_pd hP_deg hpdP0, hdeg_of_pd hR_deg hpdR0⟩

private theorem P1Poly_ne_w2Free_aw {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0) :
    (P1Poly g).degreeOf 0 ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval (e10 0)) (show pderiv 0 (P1Poly g) = 0 by
    ext m; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv]
    have hc : (P1Poly g).coeff (m + Finsupp.single 0 1) = 0 := by
      by_contra hne
      have hle := (monomial_le_degreeOf 0 (mem_support_iff.mpr hne)).trans_eq h0
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    simp [hc])
  rw [map_zero] at h1
  have hv : eval (e10 0) (pderiv 0 (P1Poly g)) = -(g 0 * g 1) := by
    unfold P1Poly
    rw [map_sum, Finset.sum_eq_single (0 : Fin 10)]
    · simp [uCov10, Derivation.leibniz]
    · intro k _ hk; simp [Derivation.leibniz, pderiv_X_of_ne hk.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hv] at h1
  exact neg_ne_zero.mpr (mul_ne_zero (hg 0) (hg 1)) h1

private theorem P2Poly_ne_w2Free_aw {g₀ : K} (hg₀ : g₀ ≠ 0) :
    (P2Poly g₀).degreeOf 0 ≠ 0 := by
  intro h0
  have hcongr : eval (fun k : Fin 10 ↦ if k = 0 ∨ k = 9 then (1 : K) else 0) (P2Poly g₀) =
      eval (fun k : Fin 10 ↦ if k = 9 then (1 : K) else 0) (P2Poly g₀) := by
    rw [(P2Poly g₀).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun k hk ↦ ?_
    have hk0 : k ≠ 0 := fun heq ↦ by
      subst heq
      have hle := (monomial_le_degreeOf 0 hs).trans_eq h0
      exact Finsupp.mem_support_iff.mp hk (Nat.eq_zero_of_le_zero hle)
    simp [hk0]
  have h1 : eval (fun k : Fin 10 ↦ if k = 0 ∨ k = 9 then (1 : K) else 0) (P2Poly g₀) = -g₀ := by
    simp [P2Poly]
  have h2 : eval (fun k : Fin 10 ↦ if k = 9 then (1 : K) else 0) (P2Poly g₀) = 0 := by
    simp [P2Poly]
  rw [h1, h2] at hcongr
  exact neg_ne_zero.mpr hg₀ hcongr

private theorem P2AltPoly_ne_w2Free_aw {g₀ : K} (hg₀ : g₀ ≠ 0) :
    (P2AltPoly g₀).degreeOf 0 ≠ 0 := by
  intro h0
  have hcongr : eval (fun k : Fin 10 ↦ if k = 0 ∨ k = 9 then (1 : K) else 0) (P2AltPoly g₀) =
      eval (fun k : Fin 10 ↦ if k = 9 then (1 : K) else 0) (P2AltPoly g₀) := by
    rw [(P2AltPoly g₀).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun k hk ↦ ?_
    have hk0 : k ≠ 0 := fun heq ↦ by
      subst heq
      have hle := (monomial_le_degreeOf 0 hs).trans_eq h0
      exact Finsupp.mem_support_iff.mp hk (Nat.eq_zero_of_le_zero hle)
    simp [hk0]
  have h1 : eval (fun k : Fin 10 ↦ if k = 0 ∨ k = 9 then (1 : K) else 0) (P2AltPoly g₀) = g₀ := by
    simp [P2AltPoly]
  have h2 : eval (fun k : Fin 10 ↦ if k = 9 then (1 : K) else 0) (P2AltPoly g₀) = 0 := by
    simp [P2AltPoly]
  rw [h1, h2] at hcongr
  exact hg₀ hcongr

private theorem degreeOf_shift_homog_le_aw {F : MvPolynomial (Vertex 4) K}
    (hMA : ∀ u : Vertex 4, F.degreeOf u ≤ 1) (U : Vertex 4 → K) (k : ℕ) (u : Vertex 4) :
    (homogPartBT k (shiftPolyBT U F)).degreeOf u ≤ 1 := by
  rw [degreeOf_le_iff]; intro s hs
  rw [mem_support_iff, coeff_homogPartBT] at hs
  split_ifs at hs with h
  · refine (monomial_le_degreeOf u (mem_support_iff.mpr hs)).trans ?_
    unfold shiftPolyBT; conv_lhs => rw [F.as_sum]; rw [eval₂_sum]
    refine (degreeOf_sum_le u _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [eval₂_monomial]; refine (degreeOf_mul_le u _ _).trans ?_
    rw [degreeOf_C, zero_add, Finsupp.prod]
    refine (degreeOf_prod_le u _ _).trans ?_
    have hm1 : m u ≤ 1 := (monomial_le_degreeOf u hm).trans (hMA u)
    calc ∑ v ∈ m.support, ((X v + C (U v) : MvPolynomial (Vertex 4) K) ^ m v).degreeOf u
        ≤ ∑ v ∈ m.support, m v * (X v + C (U v) : MvPolynomial (Vertex 4) K).degreeOf u :=
          Finset.sum_le_sum fun v _ ↦ degreeOf_pow_le u (X v + C (U v)) (m v)
      _ ≤ ∑ v ∈ m.support, if v = u then m u else 0 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          by_cases hvu : v = u
          · subst hvu; rw [ite_eq_left rfl]
            have h1 : (X v + C (U v)).degreeOf v ≤ 1 :=
              (degreeOf_add_le v _ _).trans (max_le (by rw [degreeOf_X, ite_eq_left rfl]) (by rw [degreeOf_C]; omega))
            exact (Nat.mul_le_mul_left _ h1).trans_eq (mul_one _)
          · rw [ite_eq_right hvu]
            have h0 : (X v + C (U v)).degreeOf u = 0 := by
              apply Nat.eq_zero_of_le_zero
              refine (degreeOf_add_le u _ _).trans (max_le ?_ ?_)
              · rw [degreeOf_X, ite_eq_right (Ne.symm hvu)]
              · rw [degreeOf_C]
            rw [h0, mul_zero]
      _ ≤ m u := by
          by_cases hmem : u ∈ m.support
          · rw [Finset.sum_ite_eq' m.support u (fun _ ↦ m u), ite_eq_left hmem]
          · rw [Finset.sum_ite_eq' m.support u (fun _ ↦ m u), ite_eq_right hmem]; omega
      _ ≤ 1 := hm1
  · exact absurd rfl hs

private theorem degreeOf_shift_homog_zero_aw {F : MvPolynomial (Vertex 4) K} {v : Vertex 4}
    (hF : F.degreeOf v = 0) (U : Vertex 4 → K) (k : ℕ) :
    (homogPartBT k (shiftPolyBT U F)).degreeOf v = 0 := by
  apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro s hs
  rw [mem_support_iff, coeff_homogPartBT] at hs
  split_ifs at hs with h
  · have hle_sh : (shiftPolyBT U F).degreeOf v ≤ 0 := by
      unfold shiftPolyBT; conv_lhs => rw [F.as_sum]; rw [eval₂_sum]
      refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun m hm ↦ ?_)
      rw [eval₂_monomial]; refine (degreeOf_mul_le v _ _).trans ?_
      rw [degreeOf_C, zero_add, Finsupp.prod]
      have hm0 : m v = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hm).trans_eq hF)
      refine (degreeOf_prod_le v _ _).trans (Finset.sum_nonpos fun u hu ↦ ?_)
      have hne_u : u ≠ v := fun heq ↦ by subst heq; exact Finsupp.mem_support_iff.mp hu hm0
      have hle1 := degreeOf_pow_le v (X u + C (U u)) (m u)
      have h0u : (X u + C (U u)).degreeOf v = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
        · rw [degreeOf_X, ite_eq_right hne_u.symm]
        · rw [degreeOf_C]
      rw [h0u, mul_zero] at hle1; omega
    exact (monomial_le_degreeOf v (mem_support_iff.mpr hs)).trans hle_sh
  · exact absurd rfl hs

/-! ### 5. Main Unconditional Exclusion of ALL 1,024 `|W₃| = 4` Supports Inside `Sing` -/

set_option maxHeartbeats 2500000 in
/-- **Main Unconditional Exclusion of ALL 1,024 All-`W₃` (`|W₃| = 4`) Supports Inside `Sing`:**
Eliminates EVERY support with `∀ q : Fin 4, g q ≠ 0` (arbitrary `c : Fin 4 → K`, arbitrary
`a : Fin 6 → K`, BOTH `∑ g ≠ 0` and `∑ g = 0`!) inside `Sing`, with ZERO `FlatBot` dependency! -/
theorem false_of_allW3_of_sing [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    False := by
  classical
  by_cases hc_ne : ∃ p : Fin 4, c p ≠ 0
  · have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
    have hMA : IsMultiAffine Q := hC.multiAffine
    have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
      crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
    set b := layB (x 0) (x 1) (x 2) (x 3) with hb_def
    set U := layU Q (x 0) (x 1) (x 2) (x 3) with hU_def
    have hx' : ![x 0, x 1, x 2, x 3] = x := by funext l; fin_cases l <;> rfl
    have hmid : ![x 1, x 2, x 3] = midTriple x := by funext l; fin_cases l <;> rfl
    obtain ⟨hreg, hU_all, hAU, hBU⟩ := s2_layered_setup_aw hC hΔ hA1 hB1
      (by rwa [hmid]) (by rwa [hx'])
    have hsurj_all : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ w : Vertex 4 → K,
        ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v :=
      fun i _ w ↦ surj_all_of_allW3_w123 Q b c a g hg hW123 i w
    have hsurj : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ w : Vertex 4 → K, w top4V = 0 →
        ∃ η : Vertex 5 → K, tauUp Q b η i = w := fun i hi w hw ↦ by
      obtain ⟨η, hη⟩ := hsurj_all i hi w
      refine ⟨η, funext fun v ↦ ?_⟩
      by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, hw]
      · exact hη v hv
    -- Shared `(a_ord, L, H, hpair_of)` + order-induction killer `hkill_of_hclass`:
    have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 :=
      exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (fun h0 ↦
        hAx (by rw [← hx', ← eval_layer_A_aw hMA (x 0) (x 1) (x 2) (x 3) 0, h0, map_zero])))
    set a_ord : ℕ := Nat.find hexA
    have hLa_ne : homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
    have hAmin : ∀ m < a_ord, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 := fun m hm ↦ by
      by_contra hne; exact Nat.find_min hexA hm hne
    have ha1 : 1 ≤ a_ord := by
      by_contra h0; have ha0 : a_ord = 0 := by omega
      rw [ha0] at hLa_ne; exact hLa_ne (homogPart_zero_shift_eq_zero _ U hAU)
    set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) with hL_def
    set H : K → ℕ → MvPolynomial (Vertex 4) K := fun c' k ↦ homogPartBT k (shiftPolyBT U (topAt c' Q))
    have hH0 (c' : K) : H c' 0 = 0 := by
      apply homogPart_zero_shift_eq_zero; rw [hU_def]
      simp only [topAt, map_add, map_mul, eval_C, hAU, hBU, mul_zero, add_zero]
    have hpd_top_deg (u : Vertex 4) : (pderiv top4V Q).degreeOf u ≤ 1 := by
      rw [degreeOf_le_iff]; intro t ht
      rw [mem_support_iff, MvPolynomial.coeff_pderiv] at ht
      have hne : Q.coeff (t + Finsupp.single top4V 1) ≠ 0 := fun h0 ↦ ht (by simp [h0])
      exact (le_add_of_nonneg_right (Nat.zero_le _)).trans
        ((monomial_le_degreeOf u (mem_support_iff.mpr hne)).trans (hMA u))
    have hpd_top_zero : (pderiv top4V Q).degreeOf top4V = 0 := by
      apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro t ht
      rw [mem_support_iff, MvPolynomial.coeff_pderiv] at ht
      have hne : Q.coeff (t + Finsupp.single top4V 1) ≠ 0 := fun h0 ↦ ht (by simp [h0])
      have hle := (monomial_le_degreeOf top4V (mem_support_iff.mpr hne)).trans (hMA top4V)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    have hL_deg0 : L.degreeOf top4V = 0 := degreeOf_shift_homog_zero_aw hpd_top_zero U a_ord
    have hL_top_upd (w : Vertex 4 → K) : eval w L = eval (update w top4V 0) L := by
      rw [L.as_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1; refine Finsupp.prod_congr fun u hu ↦ ?_
      have hne : u ≠ top4V := fun heq ↦ by
        subst heq; exact Finsupp.mem_support_iff.mp hu
          (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hL_deg0))
      rw [update_of_ne hne]
    have hL_deg (u : Vertex 4) : L.degreeOf u ≤ 1 := degreeOf_shift_homog_le_aw hpd_top_deg U a_ord u
    have hH_deg (c' : K) (k : ℕ) (u : Vertex 4) : (H c' k).degreeOf u ≤ 1 := by
      refine degreeOf_shift_homog_le_aw (fun v ↦ ?_) U k u
      unfold topAt
      refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
      refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]; exact hpd_top_deg v
    have hL_nz : ∀ j : Fin 5, ∃ η : Vertex 5 → K, eval (tauUp Q b η j) L ≠ 0 := by
      intro j
      obtain ⟨w, hw⟩ : ∃ w : Vertex 4 → K, eval w L ≠ 0 := by
        by_contra hall; push Not at hall
        exact hLa_ne (MvPolynomial.funext fun w ↦ by rw [map_zero]; exact hall w)
      obtain ⟨η, hη⟩ := hsurj j (Finset.mem_univ j) (update w top4V 0) (update_self top4V 0 w)
      exact ⟨η, by rw [hη, ← hL_top_upd w]; exact hw⟩
    set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
      fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i
    have hlim (η : Vertex 5 → K) : offLim Q b η = lowVal Q b := by
      funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
    have hf0 (η : Vertex 5 → K) (i : Fin 5) (w : Vertex 4) : PowerSeries.coeff 0 (f η i w) = U w := by
      have h := congrFun (coeff_zero_offUpSer Q b η i) w; dsimp only [f]; rw [h, hlim, hU_all i]
    have hf1 (η : Vertex 5 → K) (i : Fin 5) : (fun w ↦ PowerSeries.coeff 1 (f η i w)) = tauUp Q b η i :=
      funext fun w ↦ coeff_one_upSer Q b hreg η i w
    have hser (η : Vertex 5 → K) (i j : Fin 5) :
        eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (f η j) (pderiv top4V Q) =
        eval₂ PowerSeries.C (f η j) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (f η i) (pderiv top4V Q) :=
      off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
        (fun m hm ↦ absurd hm (hreg m)) i j
    have hpair_of (c' : K) (k : ℕ) (hk : ∀ m < k, H c' m = 0) :
        ∀ i j : Fin 5, ∀ η : Vertex 5 → K,
          eval (tauUp Q b η i) (H c' k) * eval (tauUp Q b η j) L =
            eval (tauUp Q b η j) (H c' k) * eval (tauUp Q b η i) L := by
      intro i j η
      have h := lowestPart_degSlope_order Q c' U k a_ord hk hAmin (f η i) (f η j)
        (hf0 η i) (hf0 η j) (hser η i j)
      rw [hf1, hf1] at h; exact h
    have hkill_of_hclass
        (hclass : ∀ (c' : K) (k : ℕ), (∀ m < k, H c' m = 0) → H c' k ≠ 0 →
          k = a_ord ∧ ∃ ρ : K, ρ ≠ 0 ∧ H c' k = C ρ * L) : False := by
      have hbelow : ∀ m < a_ord, H 0 m = 0 := by
        intro m; induction m using Nat.strong_induction_on with
        | ind m ih => intro hma; by_contra hne; have hka := (hclass 0 m (fun j hj ↦ ih j hj (hj.trans hma)) hne).1; omega
      have hshift_add (P₁ P₂ : MvPolynomial (Vertex 4) K) :
          shiftPolyBT U (P₁ + P₂) = shiftPolyBT U P₁ + shiftPolyBT U P₂ := by
        unfold shiftPolyBT; rw [eval₂_add]
      have hshift_C_mul (c₁ : K) (P₁ : MvPolynomial (Vertex 4) K) :
          shiftPolyBT U (C c₁ * P₁) = C c₁ * shiftPolyBT U P₁ := by
        unfold shiftPolyBT; rw [eval₂_mul, eval₂_C]
      have hhom_add (m : ℕ) (P₁ P₂ : MvPolynomial (Vertex 4) K) :
          homogPartBT m (P₁ + P₂) = homogPartBT m P₁ + homogPartBT m P₂ := by
        ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_homogPartBT, coeff_homogPartBT]
        split_ifs <;> ring
      have hhom_C_mul (m : ℕ) (c₁ : K) (P₁ : MvPolynomial (Vertex 4) K) :
          homogPartBT m (C c₁ * P₁) = C c₁ * homogPartBT m P₁ := by
        ext s; rw [coeff_homogPartBT, coeff_C_mul, coeff_C_mul, coeff_homogPartBT]
        split_ifs <;> ring
      obtain ⟨c', hc'_eq⟩ : ∃ c' : K, H c' a_ord = 0 := by
        by_cases hH0a : H 0 a_ord = 0
        · exact ⟨0, hH0a⟩
        · obtain ⟨_, ρ, _, hHeq⟩ := hclass 0 a_ord hbelow hH0a
          refine ⟨-ρ, ?_⟩
          have hlin : H (-ρ) a_ord = H 0 a_ord + C (-ρ) * L := by
            dsimp only [H, L]
            have htop : topAt (-ρ) Q = topAt 0 Q + C (-ρ) * pderiv top4V Q := by unfold topAt; simp
            rw [htop, hshift_add, hshift_C_mul, hhom_add, hhom_C_mul]
          rw [hlin, hHeq, map_neg]; ring
      have hbelow_c' : ∀ m < a_ord, H c' m = 0 := by
        intro m hm
        have hlin : H c' m = H 0 m + C c' * homogPartBT m (shiftPolyBT U (pderiv top4V Q)) := by
          dsimp only [H]; have htop : topAt c' Q = topAt 0 Q + C c' * pderiv top4V Q := by unfold topAt; simp
          rw [htop, hshift_add, hshift_C_mul, hhom_add, hhom_C_mul]
        rw [hlin, hbelow m hm, hAmin m hm, mul_zero, add_zero]
      have hall_c' : ∀ m : ℕ, H c' m = 0 := by
        intro m; induction m using Nat.strong_induction_on with
        | ind m ih =>
          rcases lt_trichotomy m a_ord with hlt | rfl | hgt
          · exact hbelow_c' m hlt
          · exact hc'_eq
          · by_contra hne; have hma := (hclass c' m ih hne).1; omega
      have htop_zero : topAt c' Q = 0 := by
        have hsh0 : shiftPolyBT U (topAt c' Q) = 0 := by
          by_contra hne; obtain ⟨m, hm⟩ := exists_homogPartBT_ne_zero hne; exact hm (hall_c' m)
        by_contra hne; exact shiftPolyBT_ne_zero U hne hsh0
      have hQ_fac : Q = (X top4V - C c') * pderiv top4V Q := by
        have hdecomp := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
        have hB : killVarBT top4V Q = -(C c' * pderiv top4V Q) := by unfold topAt at htop_zero; linear_combination htop_zero
        rw [hB] at hdecomp; linear_combination hdecomp
      rcases hC.irreducible.isUnit_or_isUnit hQ_fac with hu1 | hu2
      · obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu1
        have h0 := congrArg (MvPolynomial.eval (fun _ ↦ c')) hu_eq; simp [map_mul, eval_X, eval_C] at h0
      · obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu2
        have h0 := congrArg (MvPolynomial.eval U) hu_eq; rw [map_mul, map_one, hU_def, hAU, zero_mul] at h0
        exact zero_ne_one h0
    -- Reusable `tauUp` polynomial evaluation helper `τP`:
    let τP : Fin 5 → Vertex 4 → MvPolynomial (Vertex 5) K := fun m v ↦
      ∑ S : Vertex 5, C (tauUp Q b (Pi.single S 1) m v) * X S
    have hev_τP (m : Fin 5) (η : Vertex 5 → K) (F : MvPolynomial (Vertex 4) K) :
        eval η (aeval (τP m) F) = eval (tauUp Q b η m) F := by
      rw [eval_aeval_aw]
      refine congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun v ↦ ?_)
      dsimp only [τP]; rw [map_sum]
      have hdec : η = ∑ S : Vertex 5, η S • Pi.single S (1 : K) := by
        funext T; simp [Finset.sum_apply, Pi.single_apply]
      have hlin := congrFun (_root_.map_sum (tauUpLin Q b m)
        (fun S : Vertex 5 ↦ η S • Pi.single S (1 : K)) Finset.univ) v
      rw [← hdec, Finset.sum_apply] at hlin
      change tauUp Q b η m v = _ at hlin
      rw [hlin]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [map_mul, eval_C, eval_X, (tauUpLin Q b m).map_smul]
      change tauUp Q b (Pi.single S 1) m v * η S = η S * tauUp Q b (Pi.single S 1) m v; ring
    have hsemi_of {P₁ P₂ : MvPolynomial (Fin 10) K} {d₁ : ℕ}
        (hP₁_ne : P₁ ≠ 0) (hP₁_hom : P₁.IsHomogeneous d₁) (hRP12 : IsRelPrime P₁ P₂)
        (hpr : ∀ i : Fin 5, aeval (A10Poly g i) P₁ * aeval (A10Poly g 0) P₂ =
          aeval (A10Poly g 0) P₁ * aeval (A10Poly g i) P₂) :
        ∃ c₁ : Fin 5 → K, (∀ i, c₁ i ≠ 0) ∧
          ∀ i : Fin 5, aeval (A10Poly g i) P₁ = C (c₁ i) * aeval (A10Poly g 0) P₁ := by
      have hne_i (m : Fin 5) : aeval (A10Poly g m) P₁ ≠ 0 := fun h0 ↦ hP₁_ne (MvPolynomial.funext fun y ↦ by
        rw [map_zero]
        have h1 := congrArg (MvPolynomial.eval (A10MatInv g m y)) h0
        rw [eval_aeval_aw, eval_A10Poly_aw, A10Mat_A10MatInv hg m y, map_zero] at h1; exact h1)
      have hex (i : Fin 5) : ∃ ci : K, ci ≠ 0 ∧ aeval (A10Poly g i) P₁ = C ci * aeval (A10Poly g 0) P₁ := by
        have hRP0 := isRelPrime_aeval_A10Poly_aw hg 0 hRP12
        have hdvd : aeval (A10Poly g 0) P₁ ∣ aeval (A10Poly g i) P₁ :=
          hRP0.dvd_of_dvd_mul_right ⟨aeval (A10Poly g i) P₂, hpr i⟩
        exact eq_C_mul_of_dvd_same_deg_aw (hne_i 0) (hne_i i)
          (isHomogeneous_aeval_A10Poly_aw 0 hP₁_hom) (isHomogeneous_aeval_A10Poly_aw i hP₁_hom) hdvd
      choose c₁ hc₁ hceq using hex; exact ⟨c₁, hc₁, hceq⟩
    -- Dispatch on the 4-outcome classification of `kerImgClosure Finset.univ Q b`!
    rcases kerImgClosure_allW3_w1NeZero_classify Q b c a g hg hW123 hc_ne with
        hFull | ⟨d₀, d, hCov⟩ | hWtLe2 | ⟨⟨hg1, hg2, hg3⟩, ha0, ⟨hc0_ne, hc1, hc2, hc3⟩, hsing_mem, he01_mem, hbot_w20⟩
    · -- Outcome 1 (`Full`): 15D `kerImgClosure`!
      exact false_of_kerImgClosure_full_on hC b hreg U (fun i _ ↦ hU_all i) hAU hBU hsurj_all hFull
    · -- Outcome 2 (`Cov`): `ker(w3Cov15_bot g d₀ d) ⊆ kerImgClosure`!
      by_cases hdot_eq : ∀ (i j : Fin 5) (η : Vertex 5 → K),
          ∑ r : Vertex 4, w3Cov15_bot g d₀ d r * tauUp Q b η i r =
            ∑ r : Vertex 4, w3Cov15_bot g d₀ d r * tauUp Q b η j r
      · refine false_of_invHyperplane_of_dr_w3_ge3 hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx hDr_ne
          (w3Cov15_bot g d₀ d) (w3Cov15_bot_top g d₀ d)
          ⟨0, fun q _ ↦ by rw [w3Cov15_bot_lagW3]; exact hg q⟩
          hdot_eq ?_ ?_
        · intro a' hLa' _ j
          obtain ⟨w, hw⟩ : ∃ w : Vertex 4 → K, eval w (homogPartBT a' (shiftPolyBT U (pderiv top4V Q))) ≠ 0 := by
            by_contra hall; push Not at hall
            exact hLa' (MvPolynomial.funext fun w ↦ by rw [map_zero]; exact hall w)
          obtain ⟨η, hη⟩ := hsurj j (Finset.mem_univ j) (update w top4V 0) (update_self top4V 0 w)
          have hdeg0 := degreeOf_shift_homog_zero_aw hpd_top_zero U a'
          have hupd : eval (update w top4V 0) (homogPartBT a' (shiftPolyBT U (pderiv top4V Q))) =
              eval w (homogPartBT a' (shiftPolyBT U (pderiv top4V Q))) := by
            rw [(homogPartBT a' (shiftPolyBT U (pderiv top4V Q))).as_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [eval_monomial, eval_monomial]; congr 1; refine Finsupp.prod_congr fun u hu ↦ ?_
            have hne : u ≠ top4V := fun heq ↦ by
              subst heq; exact Finsupp.mem_support_iff.mp hu
                (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hdeg0))
            rw [update_of_ne hne]
          exact ⟨η, by rw [hη, hupd]; exact hw⟩
        · intro H_p L_p hL_ne _ hH_top hL_top hpair e he_top he_ker
          exact invariant_of_mem_kerImgClosure b hL_ne hH_top hL_top hsurj_all
            (fun i _ j _ η ↦ hpair i j η) (hCov e he_top he_ker)
      · push Not at hdot_eq
        obtain ⟨i, j, η, hne⟩ := hdot_eq
        let x₀ : Fin 10 → K := A10MatInv g 0 (e10 6)
        have hdot_x₀ (m : Fin 5) :
            ∑ r : Vertex 4, w3Cov15_bot g d₀ d r * tauUp Q b (embedEdge x₀) m r = g 0 := by
          rw [sum_w3Cov15_bot_eq]
          have h0b : d₀ * tauUp Q b (embedEdge x₀) m bot4V = 0 := by
            rw [tauUp_embedEdge_eq_w123 Q b c a g hW123 x₀ m,
              embed10_apply_of_not_w23 _ bot4V_not_w23_aw, mul_zero]
          have h0w1 : ∑ p : Fin 4, d p * tauUp Q b (embedEdge x₀) m (singV p) = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by
              rw [tauUp_embedEdge_eq_w123 Q b c a g hW123 x₀ m,
                embed10_apply_of_not_w23 _ (singV_not_w23_aw p), mul_zero]
          rw [h0b, h0w1, zero_add, zero_add]
          have h10 : ∑ k : Fin 10, uCov10 g k * tauUp Q b (embedEdge x₀) m (w23V k) =
              ∑ k : Fin 10, uCov10 g k * A10Mat g m x₀ k :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [tauUp_embedEdge_eq_w123 Q b c a g hW123 x₀ m, embed10_apply_w23V]
          rw [h10, uCov10_dot_A10Mat g m x₀, ← uCov10_dot_A10Mat g 0 x₀, A10Mat_A10MatInv hg 0 (e10 6)]
          rw [Finset.sum_eq_single (6 : Fin 10)]
          · simp [uCov10, e10]
          · intro k _ hk
            have he0 : (e10 (6 : Fin 10) : Fin 10 → K) k = 0 := by
              fin_cases k <;> (dsimp only [e10]; first | exact absurd rfl hk | rfl)
            rw [he0, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        set s : K := (∑ r : Vertex 4, w3Cov15_bot g d₀ d r * tauUp Q b η j r) / g 0
        let η₀ : Vertex 5 → K := η - s • embedEdge x₀
        have hdot_lin (m : Fin 5) :
            ∑ r : Vertex 4, w3Cov15_bot g d₀ d r * tauUp Q b η₀ m r =
              (∑ r : Vertex 4, w3Cov15_bot g d₀ d r * tauUp Q b η m r) - s * g 0 := by
          have hmap : tauUp Q b η₀ m = tauUp Q b η m - s • tauUp Q b (embedEdge x₀) m := by
            change tauUpLin Q b m (η - s • embedEdge x₀) = _
            rw [(tauUpLin Q b m).map_sub, (tauUpLin Q b m).map_smul]; rfl
          simp only [hmap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
            Finset.sum_sub_distrib, show ∀ r, w3Cov15_bot g d₀ d r * (s * tauUp Q b (embedEdge x₀) m r) =
              s * (w3Cov15_bot g d₀ d r * tauUp Q b (embedEdge x₀) m r) from fun _ ↦ by ring,
            ← Finset.mul_sum, hdot_x₀ m]
        have hj0 : ∑ r : Vertex 4, w3Cov15_bot g d₀ d r * tauUp Q b η₀ j r = 0 := by
          rw [hdot_lin j]; dsimp only [s]; field_simp [hg 0]; ring
        have hi_ne : ∑ r : Vertex 4, w3Cov15_bot g d₀ d r * tauUp Q b η₀ i r ≠ 0 := by
          rw [hdot_lin i]; intro h0; apply hne
          dsimp only [s] at h0; rw [div_mul_cancel₀ _ (hg 0)] at h0
          exact sub_eq_zero.mp h0
        have hτj_mem : tauUp Q b η₀ j ∈ kerImgClosure Finset.univ Q b :=
          hCov (tauUp Q b η₀ j) (tauUp_top Q b η₀ j) hj0
        have hτi_mem : tauUp Q b η₀ i ∈ kerImgClosure Finset.univ Q b :=
          kerImgClosure_step_mem (Finset.mem_univ j) (Finset.mem_univ i) η₀ hτj_mem
        have hFull' : ∀ e : Vertex 4 → K, e top4V = 0 → e ∈ kerImgClosure Finset.univ Q b := by
          intro e he_top
          set t : K := (∑ r : Vertex 4, w3Cov15_bot g d₀ d r * e r) /
            (∑ r : Vertex 4, w3Cov15_bot g d₀ d r * tauUp Q b η₀ i r)
          have hsub_top : (e - t • tauUp Q b η₀ i) top4V = 0 := by simp [he_top, tauUp_top]
          have hsub_ker : ∑ r : Vertex 4, w3Cov15_bot g d₀ d r * (e - t • tauUp Q b η₀ i) r = 0 := by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
              show ∀ r, w3Cov15_bot g d₀ d r * (t * tauUp Q b η₀ i r) = t * (w3Cov15_bot g d₀ d r * tauUp Q b η₀ i r)
                from fun _ ↦ by ring, ← Finset.mul_sum]
            dsimp only [t]; field_simp [hi_ne]; ring
          have heq : e = (e - t • tauUp Q b η₀ i) + t • tauUp Q b η₀ i := by ext r; simp
          rw [heq]
          exact Submodule.add_mem _ (hCov _ hsub_top hsub_ker) (Submodule.smul_mem _ t hτi_mem)
        exact false_of_kerImgClosure_full_on hC b hreg U (fun i _ ↦ hU_all i) hAU hBU hsurj_all hFull'
    · -- Outcome 3 (`WtLe2`): ALL 11 weight-`≤ 2` vectors lie in `kerImgClosure`!
      refine hkill_of_hclass fun c' k hk hHk_ne ↦ ?_
      have hpair := hpair_of c' k hk
      let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
      obtain ⟨H₀, L₀, hH_fac, hL_fac, hgcd_u⟩ := extract_gcd (H c' k) L
      set D : MvPolynomial (Vertex 4) K := gcd (H c' k) L
      have hD_ne : D ≠ 0 := fun h0 ↦ hLa_ne (by rw [hL_fac, h0, zero_mul])
      have hH0_ne : H₀ ≠ 0 := fun h0 ↦ hHk_ne (by rw [hH_fac, h0, mul_zero])
      have hL0_ne : L₀ ≠ 0 := fun h0 ↦ hLa_ne (by rw [hL_fac, h0, mul_zero])
      have hRP : IsRelPrime H₀ L₀ := gcd_isUnit_iff_isRelPrime.mp hgcd_u
      have hH_hom : (H c' k).IsHomogeneous k := homogPartBT_isHomogeneous k _
      have hL_hom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
      obtain ⟨dH, hH0_hom⟩ := isHomogeneous_of_dvd_aw hH_hom hHk_ne ⟨D, by rw [hH_fac, mul_comm]⟩
      obtain ⟨dL, hL0_hom⟩ := isHomogeneous_of_dvd_aw hL_hom hLa_ne ⟨D, by rw [hL_fac, mul_comm]⟩
      have hH0_deg (u : Vertex 4) : H₀.degreeOf u ≤ 1 := by
        have heq := MvPolynomial.degreeOf_mul_eq (n := u) hD_ne hH0_ne
        rw [← hH_fac] at heq; have hle := hH_deg c' k u; omega
      have hL0_deg (u : Vertex 4) : L₀.degreeOf u ≤ 1 := by
        have heq := MvPolynomial.degreeOf_mul_eq (n := u) hD_ne hL0_ne
        rw [← hL_fac] at heq; have hle := hL_deg u; omega
      have hinv_e (v : Vertex 4) (hv : v = top4V ∨ ∀ q : Fin 4, v ≠ lagW3 q) :
          ∀ (w : Vertex 4 → K) (t : K),
            eval (w + t • Pi.single v 1) H₀ * eval w L₀ =
              eval w H₀ * eval (w + t • Pi.single v 1) L₀ := by
        have hinv_HL : ∀ (w : Vertex 4 → K) (t : K),
            eval (w + t • Pi.single v 1) (H c' k) * eval w L =
              eval w (H c' k) * eval (w + t • Pi.single v 1) L := by
          by_cases hvt : v = top4V
          · subst hvt; intro w t
            have hupd (F : MvPolynomial (Vertex 4) K) (hF : ∀ u, eval u F = eval (update u top4V 0) F) :
                eval (w + t • Pi.single top4V 1) F = eval w F := by
              rw [hF (w + t • Pi.single top4V 1), hF w]
              refine congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun u ↦ ?_)
              by_cases hu : u = top4V
              · subst hu; simp
              · simp [hu]
            rw [hupd (H c' k) (fun u ↦ eval_homogPart_topAt_update hMA c' U u k), hupd L hL_top_upd]
          · intro w t
            have hnw3 : ∀ q : Fin 4, v ≠ lagW3 q := hv.resolve_left hvt
            have hmem : t • Pi.single v (1 : K) ∈ kerImgClosure Finset.univ Q b :=
              hWtLe2 _ (by simp [Ne.symm hvt]) (fun q ↦ by simp [Ne.symm (hnw3 q)])
            exact invariant_of_mem_kerImgClosure b hLa_ne
              (fun u ↦ eval_homogPart_topAt_update hMA c' U u k) hL_top_upd
              hsurj_all (fun i _ j _ η ↦ hpair i j η) hmem w
        intro w t
        let shiftT : Vertex 4 → MvPolynomial (Vertex 4) K :=
          fun u ↦ X u + C (t * (Pi.single v (1 : K) : Vertex 4 → K) u)
        have hev_shift (F : MvPolynomial (Vertex 4) K) (u : Vertex 4 → K) :
            eval u (aeval shiftT F) = eval (u + t • Pi.single v 1) F := by
          rw [eval_aeval_aw]
          exact congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun r ↦ by simp [shiftT])
        have hpoly_HL : aeval shiftT (H c' k) * L = H c' k * aeval shiftT L :=
          MvPolynomial.funext fun u ↦ by simp only [map_mul, hev_shift]; exact hinv_HL u t
        rw [hH_fac, hL_fac, map_mul, map_mul] at hpoly_HL
        have hshD_ne : aeval shiftT D ≠ 0 := fun h0 ↦ hD_ne (MvPolynomial.funext fun u ↦ by
          rw [map_zero]; have h := congrArg (MvPolynomial.eval (u - t • Pi.single v 1)) h0
          rw [hev_shift, sub_add_cancel, map_zero] at h; exact h)
        have hpoly_0 : aeval shiftT H₀ * L₀ = H₀ * aeval shiftT L₀ :=
          mul_left_cancel₀ (mul_ne_zero hshD_ne hD_ne) (by linear_combination hpoly_HL)
        simpa only [map_mul, hev_shift] using congrArg (MvPolynomial.eval w) hpoly_0
      have hdeg_zero (v : Vertex 4) (hv : v = top4V ∨ ∀ q : Fin 4, v ≠ lagW3 q) :
          H₀.degreeOf v = 0 ∧ L₀.degreeOf v = 0 :=
        degreeOf_eq_zero_of_relPrime_inv_aw hH0_ne hRP (hH0_deg v) (hL0_deg v) (hinv_e v hv)
      obtain ⟨p, hp_eq⟩ := exists_rename_w23V_aw fun v hv ↦ (hdeg_zero v (by
        rcases hv with rfl | rfl | ⟨q, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr bot4V_ne_lagW3_aw
        · exact Or.inr (singV_ne_lagW3_aw q))).1
      obtain ⟨r, hr_eq⟩ := exists_rename_w23V_aw fun v hv ↦ (hdeg_zero v (by
        rcases hv with rfl | rfl | ⟨q, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr bot4V_ne_lagW3_aw
        · exact Or.inr (singV_ne_lagW3_aw q))).2
      have hp_ne : p ≠ 0 := fun h0 ↦ hH0_ne (by rw [← hp_eq, h0, map_zero])
      have hr_ne : r ≠ 0 := fun h0 ↦ hL0_ne (by rw [← hr_eq, h0, map_zero])
      have hp_hom : p.IsHomogeneous dH := isHomogeneous_of_rename_w23V_aw (by rwa [hp_eq])
      have hr_hom : r.IsHomogeneous dL := isHomogeneous_of_rename_w23V_aw (by rwa [hr_eq])
      have hp_MA (m : Fin 10) : p.degreeOf m ≤ 1 := (degreeOf_of_rename_w23V_aw m).trans (by rw [hp_eq]; exact hH0_deg _)
      have hr_MA (m : Fin 10) : r.degreeOf m ≤ 1 := (degreeOf_of_rename_w23V_aw m).trans (by rw [hr_eq]; exact hL0_deg _)
      have hRP_pr : IsRelPrime p r := isRelPrime_of_rename_w23V_aw (by rw [hp_eq, hr_eq]; exact hRP)
      have hp_deg0 : p.degreeOf 0 = 0 := Nat.eq_zero_of_le_zero <|
        (degreeOf_of_rename_w23V_aw 0).trans_eq (by rw [hp_eq]; exact (hdeg_zero (w23V 0) (Or.inr w23V_zero_ne_lagW3_aw)).1)
      have hr_deg0 : r.degreeOf 0 = 0 := Nat.eq_zero_of_le_zero <|
        (degreeOf_of_rename_w23V_aw 0).trans_eq (by rw [hr_eq]; exact (hdeg_zero (w23V 0) (Or.inr w23V_zero_ne_lagW3_aw)).2)
      have hpair_10 (i : Fin 5) :
          aeval (A10Poly g i) p * aeval (A10Poly g 0) r =
            aeval (A10Poly g 0) p * aeval (A10Poly g i) r := by
        have hD_τ_ne (m : Fin 5) : aeval (τP m) D ≠ 0 := by
          obtain ⟨η, hη⟩ := hL_nz m; intro h0
          have h1 := congrArg (MvPolynomial.eval η) h0; rw [hev_τP, map_zero] at h1
          exact hη (by rw [hL_fac, map_mul, h1, zero_mul])
        have hpoly_5 : aeval (τP i) (H c' k) * aeval (τP 0) L = aeval (τP 0) (H c' k) * aeval (τP i) L :=
          MvPolynomial.funext fun η ↦ by simp only [map_mul, hev_τP]; exact hpair i 0 η
        rw [hH_fac, hL_fac, map_mul, map_mul, map_mul, map_mul] at hpoly_5
        have hpoly_50 : aeval (τP i) H₀ * aeval (τP 0) L₀ = aeval (τP 0) H₀ * aeval (τP i) L₀ :=
          mul_left_cancel₀ (mul_ne_zero (hD_τ_ne i) (hD_τ_ne 0)) (by linear_combination hpoly_5)
        refine MvPolynomial.funext fun e ↦ ?_
        have h := congrArg (MvPolynomial.eval (embedEdge e)) hpoly_50; simp only [map_mul, hev_τP] at h
        have hev_p (m : Fin 5) : eval (tauUp Q b (embedEdge e) m) H₀ = eval (A10Mat g m e) p := by
          rw [← hp_eq, eval_rename]
          exact congrArg (fun f ↦ MvPolynomial.eval f p) (funext fun t ↦ by
            dsimp only [Function.comp_apply]
            rw [tauUp_embedEdge_eq_w123 Q b c a g hW123 e m, embed10_apply_w23V])
        have hev_r (m : Fin 5) : eval (tauUp Q b (embedEdge e) m) L₀ = eval (A10Mat g m e) r := by
          rw [← hr_eq, eval_rename]
          exact congrArg (fun f ↦ MvPolynomial.eval f r) (funext fun t ↦ by
            dsimp only [Function.comp_apply]
            rw [tauUp_embedEdge_eq_w123 Q b c a g hW123 e m, embed10_apply_w23V])
        rw [hev_p i, hev_r 0, hev_p 0, hev_r i] at h
        simpa only [map_mul, eval_aeval_aw, eval_A10Poly_aw] using h
      obtain ⟨cp, hcp_ne, hcp_eq⟩ := hsemi_of hp_ne hp_hom hRP_pr hpair_10
      obtain ⟨cr, hcr_ne, hcr_eq⟩ := hsemi_of hr_ne hr_hom hRP_pr.symm
        (fun i ↦ by linear_combination -(hpair_10 i))
      have hconst_of {P₁ : MvPolynomial (Fin 10) K} {d₁ : ℕ} (hP₁_ne : P₁ ≠ 0)
          (hP₁_hom : P₁.IsHomogeneous d₁) (hP₁_MA : ∀ m, P₁.degreeOf m ≤ 1)
          (hP₁_d0 : P₁.degreeOf 0 = 0) {c₁ : Fin 5 → K} (hc₁ : ∀ i, c₁ i ≠ 0)
          (heq₁ : ∀ i, aeval (A10Poly g i) P₁ = C (c₁ i) * aeval (A10Poly g 0) P₁) :
          ∃ α₁ : K, α₁ ≠ 0 ∧ P₁ = C α₁ := by
        rcases multiaffine_gamma_semiInv_classify_all hg hP₁_ne hP₁_hom hP₁_MA hc₁ heq₁ with
          ⟨_, α₁, hα1, hP⟩ | ⟨_, α₁, hα1, hP⟩ | ⟨_, _, _, _, α₁, hα1, hP⟩ | ⟨_, _, _, _, α₁, hα1, hP⟩
        · exact ⟨α₁, hα1, hP⟩
        · exfalso; rw [hP, MvPolynomial.degreeOf_mul_eq (C_ne_zero.mpr hα1)
            (fun h0 ↦ P1Poly_ne_w2Free_aw hg (by rw [h0, degreeOf_zero])), degreeOf_C, zero_add] at hP₁_d0
          exact P1Poly_ne_w2Free_aw hg hP₁_d0
        · exfalso; rw [hP, MvPolynomial.degreeOf_mul_eq (C_ne_zero.mpr hα1)
            (fun h0 ↦ P2Poly_ne_w2Free_aw (hg 0) (by rw [h0, degreeOf_zero])), degreeOf_C, zero_add] at hP₁_d0
          exact P2Poly_ne_w2Free_aw (hg 0) hP₁_d0
        · exfalso; rw [hP, MvPolynomial.degreeOf_mul_eq (C_ne_zero.mpr hα1)
            (fun h0 ↦ P2AltPoly_ne_w2Free_aw (hg 0) (by rw [h0, degreeOf_zero])), degreeOf_C, zero_add] at hP₁_d0
          exact P2AltPoly_ne_w2Free_aw (hg 0) hP₁_d0
      obtain ⟨αp, hαp, hpv⟩ := hconst_of hp_ne hp_hom hp_MA hp_deg0 hcp_ne hcp_eq
      obtain ⟨αr, hαr, hrv⟩ := hconst_of hr_ne hr_hom hr_MA hr_deg0 hcr_ne hcr_eq
      have hH_eq : H c' k = C (αp / αr) * L := by
        have hC' : (C (αp / αr) : MvPolynomial (Vertex 4) K) * C αr = C αp := by
          rw [← map_mul, div_mul_cancel₀ _ hαr]
        rw [hH_fac, hL_fac, ← hp_eq, ← hr_eq, hpv, hrv, rename_C, rename_C]
        calc D * C αp = D * (C (αp / αr) * C αr) := by rw [hC']
          _ = C (αp / αr) * (D * C αr) := by ring
      have hka : k = a_ord := by
        obtain ⟨s, hs⟩ : ∃ s, L.coeff s ≠ 0 := by
          by_contra hall; push Not at hall
          exact hLa_ne (by ext t; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact hall t)
        have h1 := hL_hom hs
        have hs' : (H c' k).coeff s ≠ 0 := by rw [hH_eq, coeff_C_mul]; exact mul_ne_zero (div_ne_zero hαp hαr) hs
        exact (hH_hom hs').symm.trans h1
      exact ⟨hka, αp / αr, div_ne_zero hαp hαr, hH_eq⟩
    · -- Outcome 4 (`AltExact`): `g = (g₀, -g₀, g₀, -g₀)`, `a = 0`, `c = (c₀, -c₀, c₀, -c₀)` (`c₀ ≠ 0`)!
      -- Pull `(H₀, L₀)` back along `φ : X 0 ↦ X (w2V 0) - C (c₀/g₀) * X bot4V, X k ↦ X (w23V k)`!
      set rBT := globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1
      set DrBT := homogPartBT rBT (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
      have hr2 : 2 ≤ rBT := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
      have hDr_bt := botTopDisc_deg_zero_aw hMA (midTriple x) rBT
      have hDr_bot : DrBT.degreeOf bot4V = 0 := hDr_bt.1
      have hDr_top : DrBT.degreeOf top4V = 0 := hDr_bt.2
      let vBot : Vertex 4 → K := w3Cov15_bot g (-(c 0 * g 0)) 0
      have hvBot_inv : ∀ (i j : Fin 5) (η : Vertex 5 → K),
          ∑ r : Vertex 4, vBot r * tauUp Q b η i r = ∑ r : Vertex 4, vBot r * tauUp Q b η j r :=
        vBotAlt_tauUp_inv Q b hg1 hg2 hg3 ha0 hc1 hc2 hc3 hW123
      let φMap : Fin 10 → MvPolynomial (Vertex 4) K := fun k ↦
        if k = 0 then X (w2V 0) - C (c 0 / g 0) * X bot4V else X (w23V k)
      let ψMap : Vertex 4 → MvPolynomial (Fin 10) K := fun v ↦
        if v = w23V 0 then X 0 else if v = w23V 1 then X 1 else if v = w23V 2 then X 2
        else if v = w23V 3 then X 3 else if v = w23V 4 then X 4 else if v = w23V 5 then X 5
        else if v = w23V 6 then X 6 else if v = w23V 7 then X 7 else if v = w23V 8 then X 8
        else if v = w23V 9 then X 9 else 0
      have hψ_w23 (k : Fin 10) : ψMap (w23V k) = X k := by
        fin_cases k <;> simp [ψMap, w23V_injective.eq_iff]
      have hψ_bot : ψMap bot4V = 0 := by
        simp [ψMap, bot4V_ne_w23V_aw]
      have hψ_top : ψMap top4V = 0 := by
        have hnt : ∀ k : Fin 10, top4V ≠ w23V k := by decide
        simp [ψMap, hnt]
      have hψ_sing (p : Fin 4) : ψMap (singV p) = 0 := by
        simp [ψMap, singV_ne_w23V_aw p]
      have hψ_φ (f : MvPolynomial (Fin 10) K) : aeval ψMap (aeval φMap f) = f := by
        induction f using MvPolynomial.induction_on with
        | C a' => simp
        | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X f₁ k h₁ =>
          rw [map_mul, map_mul, h₁, aeval_X]
          by_cases hk : k = 0
          · subst hk; simp only [φMap, ↓reduceIte, map_sub, map_mul, aeval_X, aeval_C, hψ_bot, mul_zero, sub_zero]
            have hw0 : w2V 0 = w23V 0 := rfl
            rw [hw0, hψ_w23 0]
          · simp only [φMap, hk, ↓reduceIte, aeval_X, hψ_w23 k]
      have heval_ψ (F : MvPolynomial (Vertex 4) K) (y : Fin 10 → K) :
          eval y (aeval ψMap F) = eval (embed10 y) F := by
        rw [eval_aeval_aw]
        refine congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun v ↦ ?_)
        by_cases hvt : v = top4V
        · subst hvt; rw [embed10_apply_of_not_w23 _ top4V_not_w23_aw, hψ_top, map_zero]
        · rcases v4_cases_ne_top_aw v hvt with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
          · rw [embed10_apply_of_not_w23 _ bot4V_not_w23_aw, hψ_bot, map_zero]
          · rw [embed10_apply_of_not_w23 _ (singV_not_w23_aw p), hψ_sing p, map_zero]
          · rw [embed10_apply_w23V, hψ_w23 k, eval_X]
      have hφ_P1 : aeval φMap (P1Poly g) = linFormV vBot := by
        refine MvPolynomial.funext fun w ↦ ?_
        rw [eval_aeval_aw, eval_linFormV, sum_w3Cov15_bot_eq]
        have h0w1 : ∑ p : Fin 4, (0 : Fin 4 → K) p * w (singV p) = 0 := by simp
        rw [h0w1, add_zero]
        unfold P1Poly; rw [map_sum]
        have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
        rw [Fin.sum_univ_def, Fin.sum_univ_def, hfr10]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          map_mul, eval_C, eval_X, φMap, map_sub, Fin.isValue]
        dsimp only [uCov10, w23V]
        simp only [↓reduceIte,
          ite_eq_right (by decide : (1 : Fin 10) ≠ 0), ite_eq_right (by decide : (2 : Fin 10) ≠ 0),
          ite_eq_right (by decide : (3 : Fin 10) ≠ 0), ite_eq_right (by decide : (4 : Fin 10) ≠ 0),
          ite_eq_right (by decide : (5 : Fin 10) ≠ 0), ite_eq_right (by decide : (6 : Fin 10) ≠ 0),
          ite_eq_right (by decide : (7 : Fin 10) ≠ 0), ite_eq_right (by decide : (8 : Fin 10) ≠ 0),
          ite_eq_right (by decide : (9 : Fin 10) ≠ 0), map_sub, map_mul, eval_X, eval_C]
        rw [hg1, hg2, hg3]; field_simp [hg 0]; ring
      refine hkill_of_hclass fun c' k hk hHk_ne ↦ ?_
      have hkpos : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0] at hHk_ne; exact hHk_ne (hH0 c')
      have hpair := hpair_of c' k hk
      let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
      obtain ⟨H₀, L₀, hH_fac, hL_fac, hgcd_u⟩ := extract_gcd (H c' k) L
      set D : MvPolynomial (Vertex 4) K := gcd (H c' k) L
      have hD_ne : D ≠ 0 := fun h0 ↦ hLa_ne (by rw [hL_fac, h0, zero_mul])
      have hH0_ne : H₀ ≠ 0 := fun h0 ↦ hHk_ne (by rw [hH_fac, h0, mul_zero])
      have hL0_ne : L₀ ≠ 0 := fun h0 ↦ hLa_ne (by rw [hL_fac, h0, mul_zero])
      have hRP : IsRelPrime H₀ L₀ := gcd_isUnit_iff_isRelPrime.mp hgcd_u
      have hH_hom : (H c' k).IsHomogeneous k := homogPartBT_isHomogeneous k _
      have hL_hom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
      obtain ⟨dH, hH0_hom⟩ := isHomogeneous_of_dvd_aw hH_hom hHk_ne ⟨D, by rw [hH_fac, mul_comm]⟩
      obtain ⟨dL, hL0_hom⟩ := isHomogeneous_of_dvd_aw hL_hom hLa_ne ⟨D, by rw [hL_fac, mul_comm]⟩
      have hH0_deg (u : Vertex 4) : H₀.degreeOf u ≤ 1 := by
        have heq := MvPolynomial.degreeOf_mul_eq (n := u) hD_ne hH0_ne
        rw [← hH_fac] at heq; have hle := hH_deg c' k u; omega
      have hL0_deg (u : Vertex 4) : L₀.degreeOf u ≤ 1 := by
        have heq := MvPolynomial.degreeOf_mul_eq (n := u) hD_ne hL0_ne
        rw [← hL_fac] at heq; have hle := hL_deg u; omega
      -- Ratio invariance + individual translation-invariance for any `v ∈ kerImgClosure`:
      have hratio_of_ker (v : Vertex 4 → K) (hv : v ∈ kerImgClosure Finset.univ Q b)
          (w : Vertex 4 → K) (t : K) :
          eval (w + t • v) H₀ * eval w L₀ = eval w H₀ * eval (w + t • v) L₀ := by
        have hinv_HL (u : Vertex 4 → K) :
            eval (u + t • v) (H c' k) * eval u L = eval u (H c' k) * eval (u + t • v) L :=
          invariant_of_mem_kerImgClosure b hLa_ne
            (fun z ↦ eval_homogPart_topAt_update hMA c' U z k) hL_top_upd
            hsurj_all (fun i _ j _ η ↦ hpair i j η) (Submodule.smul_mem _ t hv) u
        let shiftT : Vertex 4 → MvPolynomial (Vertex 4) K := fun u ↦ X u + C (t * v u)
        have hev_shift (F : MvPolynomial (Vertex 4) K) (u : Vertex 4 → K) :
            eval u (aeval shiftT F) = eval (u + t • v) F := by
          rw [eval_aeval_aw]
          exact congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun r ↦ by simp [shiftT])
        have hpoly_HL : aeval shiftT (H c' k) * L = H c' k * aeval shiftT L :=
          MvPolynomial.funext fun u ↦ by simp only [map_mul, hev_shift]; exact hinv_HL u
        rw [hH_fac, hL_fac, map_mul, map_mul] at hpoly_HL
        have hshD_ne : aeval shiftT D ≠ 0 := fun h0 ↦ hD_ne (MvPolynomial.funext fun u ↦ by
          rw [map_zero]; have h := congrArg (MvPolynomial.eval (u - t • v)) h0
          rw [hev_shift, sub_add_cancel, map_zero] at h; exact h)
        have hpoly_0 : aeval shiftT H₀ * L₀ = H₀ * aeval shiftT L₀ :=
          mul_left_cancel₀ (mul_ne_zero hshD_ne hD_ne) (by linear_combination hpoly_HL)
        simpa only [map_mul, hev_shift] using congrArg (MvPolynomial.eval w) hpoly_0
      have hind_H0 (v : Vertex 4 → K) (hv : v ∈ kerImgClosure Finset.univ Q b) :
          ∀ (w : Vertex 4 → K) (t : K), eval (w + t • v) H₀ = eval w H₀ :=
        eval_add_smul_of_relPrime_homog_inv hH0_ne hH0_hom hRP (hratio_of_ker v hv)
      have hind_L0 (v : Vertex 4 → K) (hv : v ∈ kerImgClosure Finset.univ Q b) :
          ∀ (w : Vertex 4 → K) (t : K), eval (w + t • v) L₀ = eval w L₀ :=
        eval_add_smul_of_relPrime_homog_inv hL0_ne hL0_hom hRP.symm
          (fun w t ↦ by linear_combination -(hratio_of_ker v hv w t))
      -- `H₀, L₀` have degree 0 in `top4V` and `singV p`:
      have hdeg_top : H₀.degreeOf top4V = 0 ∧ L₀.degreeOf top4V = 0 := by
        refine degreeOf_eq_zero_of_relPrime_inv_aw hH0_ne hRP (hH0_deg top4V) (hL0_deg top4V) fun w t ↦ ?_
        have hupd (F : MvPolynomial (Vertex 4) K) (hF : ∀ z, eval z F = eval (update z top4V 0) F)
            (u : Vertex 4 → K) : eval (u + t • Pi.single top4V 1) F = eval u F := by
          rw [hF (u + t • Pi.single top4V 1), hF u]
          refine congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun r ↦ ?_)
          by_cases hr : r = top4V
          · subst hr; simp
          · simp [hr]
        have hinv_HL (u : Vertex 4 → K) :
            eval (u + t • Pi.single top4V 1) (H c' k) * eval u L =
              eval u (H c' k) * eval (u + t • Pi.single top4V 1) L := by
          rw [hupd (H c' k) (fun z ↦ eval_homogPart_topAt_update hMA c' U z k) u, hupd L hL_top_upd u]
        let shiftT : Vertex 4 → MvPolynomial (Vertex 4) K :=
          fun u ↦ X u + C (t * (Pi.single top4V (1 : K) : Vertex 4 → K) u)
        have hev_shift (F : MvPolynomial (Vertex 4) K) (u : Vertex 4 → K) :
            eval u (aeval shiftT F) = eval (u + t • Pi.single top4V 1) F := by
          rw [eval_aeval_aw]
          exact congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun r ↦ by simp [shiftT])
        have hpoly_HL : aeval shiftT (H c' k) * L = H c' k * aeval shiftT L :=
          MvPolynomial.funext fun u ↦ by simp only [map_mul, hev_shift]; exact hinv_HL u
        rw [hH_fac, hL_fac, map_mul, map_mul] at hpoly_HL
        have hshD_ne : aeval shiftT D ≠ 0 := fun h0 ↦ hD_ne (MvPolynomial.funext fun u ↦ by
          rw [map_zero]; have h := congrArg (MvPolynomial.eval (u - t • Pi.single top4V 1)) h0
          rw [hev_shift, sub_add_cancel, map_zero] at h; exact h)
        have hpoly_0 : aeval shiftT H₀ * L₀ = H₀ * aeval shiftT L₀ :=
          mul_left_cancel₀ (mul_ne_zero hshD_ne hD_ne) (by linear_combination hpoly_HL)
        simpa only [map_mul, hev_shift] using congrArg (MvPolynomial.eval w) hpoly_0
      have hdeg_sing (p : Fin 4) : H₀.degreeOf (singV p) = 0 ∧ L₀.degreeOf (singV p) = 0 :=
        degreeOf_eq_zero_of_relPrime_inv_aw hH0_ne hRP (hH0_deg _) (hL0_deg _)
          (hratio_of_ker _ (hsing_mem p))
      -- Pull back `p := aeval ψMap H₀`, `r := aeval ψMap L₀` and prove `aeval φMap p = H₀`, `aeval φMap r = L₀`!
      set p : MvPolynomial (Fin 10) K := aeval ψMap H₀
      set r : MvPolynomial (Fin 10) K := aeval ψMap L₀
      have hφ_rec (F : MvPolynomial (Vertex 4) K)
          (hFt : F.degreeOf top4V = 0) (hFs : ∀ q : Fin 4, F.degreeOf (singV q) = 0)
          (hFinv : ∀ (w : Vertex 4 → K) (t : K),
            eval (w + t • ((Pi.single bot4V (1 : K) : Vertex 4 → K) +
              (c 0 / g 0) • (Pi.single (w2V 0) (1 : K) : Vertex 4 → K))) F = eval w F) :
          aeval φMap (aeval ψMap F) = F := by
        refine MvPolynomial.funext fun w ↦ ?_
        rw [eval_aeval_aw, heval_ψ]
        set w' : Vertex 4 → K := w + (-w bot4V) • ((Pi.single bot4V (1 : K) : Vertex 4 → K) +
          (c 0 / g 0) • (Pi.single (w2V 0) (1 : K) : Vertex 4 → K))
        rw [← hFinv w (-w bot4V)]
        change eval _ F = eval w' F
        rw [F.as_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [eval_monomial, eval_monomial]; congr 1
        refine Finsupp.prod_congr fun v hv ↦ ?_
        have hpos : s v ≠ 0 := Finsupp.mem_support_iff.mp hv
        have hvt : v ≠ top4V := fun heq ↦ by
          subst heq; exact hpos (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hFt))
        rcases v4_cases_ne_top_aw v hvt with rfl | ⟨q, rfl⟩ | ⟨k, rfl⟩
        · rw [embed10_apply_of_not_w23 _ bot4V_not_w23_aw]
          have hw'b : w' bot4V = 0 := by
            simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne (by decide : bot4V ≠ w2V 0), mul_zero, add_zero]
            ring
          rw [hw'b]
        · exfalso; exact hpos (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (singV q) hs).trans_eq (hFs q)))
        · rw [embed10_apply_w23V]
          by_cases hk0 : k = 0
          · subst hk0
            have hw20 : w23V 0 = w2V 0 := rfl
            simp only [φMap, ↓reduceIte, map_sub, map_mul, eval_X, eval_C, w', Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, hw20, Pi.single_eq_same, mul_one,
              Pi.single_eq_of_ne (by decide : w2V 0 ≠ bot4V), zero_add]
            ring
          · have hne0 : w23V k ≠ w2V 0 := fun h ↦ hk0 (w23V_injective h)
            simp only [φMap, hk0, ↓reduceIte, eval_X, w', Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_of_ne (bot4V_ne_w23V_aw k).symm, Pi.single_eq_of_ne hne0,
              mul_zero, add_zero]
      have hp_rec : aeval φMap p = H₀ := hφ_rec H₀ hdeg_top.1 (fun q ↦ (hdeg_sing q).1) (hind_H0 _ hbot_w20)
      have hr_rec : aeval φMap r = L₀ := hφ_rec L₀ hdeg_top.2 (fun q ↦ (hdeg_sing q).2) (hind_L0 _ hbot_w20)
      have hp_ne : p ≠ 0 := fun h0 ↦ hH0_ne (by rw [← hp_rec, h0, map_zero])
      have hr_ne : r ≠ 0 := fun h0 ↦ hL0_ne (by rw [← hr_rec, h0, map_zero])
      have hψ_hom {F : MvPolynomial (Vertex 4) K} {dF : ℕ} (hF : F.IsHomogeneous dF) :
          (aeval ψMap F).IsHomogeneous dF := by
        have hψ1 (v : Vertex 4) : (ψMap v).IsHomogeneous 1 := by
          by_cases hvt : v = top4V
          · subst hvt; rw [hψ_top]; exact isHomogeneous_zero _ _ 1
          · rcases v4_cases_ne_top_aw v hvt with rfl | ⟨q, rfl⟩ | ⟨k, rfl⟩
            · rw [hψ_bot]; exact isHomogeneous_zero _ _ 1
            · rw [hψ_sing q]; exact isHomogeneous_zero _ _ 1
            · rw [hψ_w23 k]; exact isHomogeneous_X K k
        conv_lhs => rw [F.as_sum, map_sum]
        refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
        rw [aeval_monomial, Finsupp.prod]
        have hprod : (∏ v ∈ m.support, ψMap v ^ m v).IsHomogeneous (∑ v ∈ m.support, m v) := by
          induction m.support using Finset.induction_on with
          | empty => simp [isHomogeneous_one (Fin 10) K]
          | @insert v s hvs ih =>
            rw [Finset.prod_insert hvs, Finset.sum_insert hvs]
            simpa only [one_mul] using ((hψ1 v).pow (m v)).mul ih
        have hmd : ∑ v ∈ m.support, m v = dF := by
          have h1 := hF (mem_support_iff.mp hm)
          simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at h1; exact h1
        rw [hmd] at hprod
        rw [algebraMap_eq]
        simpa only [zero_add] using (isHomogeneous_C (σ := Fin 10) (F.coeff m)).mul hprod
      have hψ_MA {F : MvPolynomial (Vertex 4) K} (hF : ∀ u, F.degreeOf u ≤ 1) (m : Fin 10) :
          (aeval ψMap F).degreeOf m ≤ 1 := by
        conv_lhs => rw [F.as_sum, map_sum]
        refine (degreeOf_sum_le m _ _).trans (Finset.sup_le fun s hs ↦ ?_)
        rw [aeval_monomial, algebraMap_eq]
        refine (degreeOf_mul_le m _ _).trans ?_
        rw [degreeOf_C, zero_add, Finsupp.prod]
        refine (degreeOf_prod_le m _ _).trans ?_
        have hs1 : s (w23V m) ≤ 1 := (monomial_le_degreeOf (w23V m) hs).trans (hF (w23V m))
        calc ∑ v ∈ s.support, (ψMap v ^ s v).degreeOf m
            ≤ ∑ v ∈ s.support, s v * (ψMap v).degreeOf m :=
              Finset.sum_le_sum fun v _ ↦ degreeOf_pow_le m (ψMap v) (s v)
          _ ≤ ∑ v ∈ s.support, if v = w23V m then s (w23V m) else 0 := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              by_cases hvm : v = w23V m
              · subst hvm; rw [ite_eq_left rfl, hψ_w23 m, degreeOf_X, ite_eq_left rfl, mul_one]
              · rw [ite_eq_right hvm]
                have h0 : (ψMap v).degreeOf m = 0 := by
                  by_cases hvt : v = top4V
                  · subst hvt; rw [hψ_top, degreeOf_zero]
                  · rcases v4_cases_ne_top_aw v hvt with rfl | ⟨q, rfl⟩ | ⟨k, rfl⟩
                    · rw [hψ_bot, degreeOf_zero]
                    · rw [hψ_sing q, degreeOf_zero]
                    · have hkm : k ≠ m := fun h ↦ hvm (by rw [h])
                      rw [hψ_w23 k, degreeOf_X, ite_eq_right hkm.symm]
                rw [h0, mul_zero]
          _ ≤ s (w23V m) := by
              by_cases hmem : w23V m ∈ s.support
              · rw [Finset.sum_ite_eq' s.support (w23V m) (fun _ ↦ s (w23V m)), ite_eq_left hmem]
              · rw [Finset.sum_ite_eq' s.support (w23V m) (fun _ ↦ s (w23V m)), ite_eq_right hmem]; omega
          _ ≤ 1 := hs1
      have hp_hom : p.IsHomogeneous dH := hψ_hom hH0_hom
      have hr_hom : r.IsHomogeneous dL := hψ_hom hL0_hom
      have hp_MA : ∀ m : Fin 10, p.degreeOf m ≤ 1 := hψ_MA hH0_deg
      have hr_MA : ∀ m : Fin 10, r.degreeOf m ≤ 1 := hψ_MA hL0_deg
      have hRP_pr : IsRelPrime p r := by
        intro d hdP hdR
        obtain ⟨u, hu⟩ := hdP; obtain ⟨v, hv⟩ := hdR
        have hdu : IsUnit (aeval φMap d) := hRP
          ⟨aeval φMap u, by rw [← map_mul, ← hu, hp_rec]⟩
          ⟨aeval φMap v, by rw [← map_mul, ← hv, hr_rec]⟩
        obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hdu
        refine isUnit_iff_exists_inv.mpr ⟨aeval ψMap w, ?_⟩
        have h := congrArg (aeval ψMap) hw
        rwa [map_mul, map_one, hψ_φ] at h
      -- Pull `hpair` back to `Fin 10 → K` via `embedEdge`!
      have hpair_10 (i : Fin 5) :
          aeval (A10Poly g i) p * aeval (A10Poly g 0) r =
            aeval (A10Poly g 0) p * aeval (A10Poly g i) r := by
        have hD_τ_ne (m : Fin 5) : aeval (τP m) D ≠ 0 := by
          obtain ⟨η, hη⟩ := hL_nz m; intro h0
          have h1 := congrArg (MvPolynomial.eval η) h0; rw [hev_τP, map_zero] at h1
          exact hη (by rw [hL_fac, map_mul, h1, zero_mul])
        have hpoly_5 : aeval (τP i) (H c' k) * aeval (τP 0) L = aeval (τP 0) (H c' k) * aeval (τP i) L :=
          MvPolynomial.funext fun η ↦ by simp only [map_mul, hev_τP]; exact hpair i 0 η
        rw [hH_fac, hL_fac, map_mul, map_mul, map_mul, map_mul] at hpoly_5
        have hpoly_50 : aeval (τP i) H₀ * aeval (τP 0) L₀ = aeval (τP 0) H₀ * aeval (τP i) L₀ :=
          mul_left_cancel₀ (mul_ne_zero (hD_τ_ne i) (hD_τ_ne 0)) (by linear_combination hpoly_5)
        refine MvPolynomial.funext fun e ↦ ?_
        have h := congrArg (MvPolynomial.eval (embedEdge e)) hpoly_50; simp only [map_mul, hev_τP] at h
        have hev_p (m : Fin 5) : eval (tauUp Q b (embedEdge e) m) H₀ = eval (A10Mat g m e) p := by
          rw [tauUp_embedEdge_eq_w123 Q b c a g hW123 e m, ← heval_ψ H₀]
        have hev_r (m : Fin 5) : eval (tauUp Q b (embedEdge e) m) L₀ = eval (A10Mat g m e) r := by
          rw [tauUp_embedEdge_eq_w123 Q b c a g hW123 e m, ← heval_ψ L₀]
        rw [hev_p i, hev_r 0, hev_p 0, hev_r i] at h
        simpa only [map_mul, eval_aeval_aw, eval_A10Poly_aw] using h
      obtain ⟨cp, hcp_ne, hcp_eq⟩ := hsemi_of hp_ne hp_hom hRP_pr hpair_10
      obtain ⟨cr, hcr_ne, hcr_eq⟩ := hsemi_of hr_ne hr_hom hRP_pr.symm
        (fun i ↦ by linear_combination -(hpair_10 i))
      -- Both `p` and `r` are individually invariant under `e10 0 + e10 1`, ruling out `P2AltPoly`!
      have hp_inv_e01 (y : Fin 10 → K) (t : K) : eval (y + t • (e10 0 + e10 1)) p = eval y p := by
        rw [heval_ψ, heval_ψ, embed10_add, embed10_smul]
        exact hind_H0 _ he01_mem (embed10 y) t
      have hr_inv_e01 (y : Fin 10 → K) (t : K) : eval (y + t • (e10 0 + e10 1)) r = eval y r := by
        rw [heval_ψ, heval_ψ, embed10_add, embed10_smul]
        exact hind_L0 _ he01_mem (embed10 y) t
      have hclass_alt {P₁ : MvPolynomial (Fin 10) K} {d₁ : ℕ} (hP₁_ne : P₁ ≠ 0)
          (hP₁_hom : P₁.IsHomogeneous d₁) (hP₁_MA : ∀ m, P₁.degreeOf m ≤ 1)
          (hP₁_e01 : ∀ (y : Fin 10 → K) (t : K), MvPolynomial.eval (y + t • (e10 0 + e10 1)) P₁ = MvPolynomial.eval y P₁)
          {c₁ : Fin 5 → K} (hc₁ : ∀ i, c₁ i ≠ 0)
          (heq₁ : ∀ i, aeval (A10Poly g i) P₁ = C (c₁ i) * aeval (A10Poly g 0) P₁) :
          (∃ α₁ : K, α₁ ≠ 0 ∧ P₁ = C α₁) ∨ (∃ α₁ : K, α₁ ≠ 0 ∧ P₁ = C α₁ * P1Poly g) := by
        rcases multiaffine_gamma_semiInv_classify_all hg hP₁_ne hP₁_hom hP₁_MA hc₁ heq₁ with
          ⟨_, α₁, hα1, hP⟩ | ⟨_, α₁, hα1, hP⟩ | ⟨_, hg01, _, _, _, _, _⟩ | ⟨_, _, _, _, α₁, hα1, hP⟩
        · exact Or.inl ⟨α₁, hα1, hP⟩
        · exact Or.inr ⟨α₁, hα1, hP⟩
        · exfalso
          have : (2 : K) * g 0 = 0 := by linear_combination hg01 + hg1
          exact mul_ne_zero two_ne_zero (hg 0) this
        · exfalso
          have h := hP₁_e01 (e10 5) 1
          rw [hP, map_mul, map_mul, eval_C, eval_C] at h
          exact P2AltPoly_not_inv_e01 (hg 0) (mul_left_cancel₀ hα1 h)
      have hkill_P1_alt (ρ₁ : K) (hρ₁ : ρ₁ ≠ 0)
          (hHL : H c' k = C ρ₁ * linFormV vBot * L ∨ L = C ρ₁ * linFormV vBot * H c' k) : False := by
        have hDr_id : ∀ (i j : Fin 5) (η : Vertex 5 → K),
            ∑ q : Fin 4,
              (eval (tauUp Q b η j) L * eval (tauUp Q b η i) (pderiv (lagW3 q) (H c' k)) -
                eval (tauUp Q b η j) (H c' k) * eval (tauUp Q b η i) (pderiv (lagW3 q) L)) *
              eval (lowEta η (i.succAbove q)) DrBT =
            ∑ q : Fin 4,
              (eval (tauUp Q b η i) L * eval (tauUp Q b η j) (pderiv (lagW3 q) (H c' k)) -
                eval (tauUp Q b η i) (H c' k) * eval (tauUp Q b η j) (pderiv (lagW3 q) L)) *
              eval (lowEta η (j.succAbove q)) DrBT :=
          dr_pair_of_sing hQ hα hΔ hW0 hW0R hSing hαx hAx ha1 hkpos hAmin c' hk
        refine false_of_dr_sum_eq_of_three_w3_ne_zero hMA hα hΔ (midTriple x) (by omega) hDr_ne
          ⟨0, fun q _ ↦ by change w3Cov15_bot g (-(c 0 * g 0)) 0 (lagW3 q) ≠ 0; rw [w3Cov15_bot_lagW3]; exact hg q⟩
          fun i j η ↦ ?_
        rcases hHL with hHL | hLH
        · exact dr_sum_eq_of_mul_linFormV hρ₁ hHL (hvBot_inv i j) (hL_nz i) (hL_nz j) (hDr_id i j) η
        · have hH_nz (m : Fin 5) : ∃ ζ : Vertex 5 → K, eval (tauUp Q b ζ m) (H c' k) ≠ 0 := by
            obtain ⟨ζ, hζ⟩ := hL_nz m
            exact ⟨ζ, fun h0 ↦ hζ (by rw [hLH, map_mul, h0, mul_zero])⟩
          have hDr_swap (ζ : Vertex 5 → K) :
              ∑ q : Fin 4,
                (eval (tauUp Q b ζ j) (H c' k) * eval (tauUp Q b ζ i) (pderiv (lagW3 q) L) -
                  eval (tauUp Q b ζ j) L * eval (tauUp Q b ζ i) (pderiv (lagW3 q) (H c' k))) *
                eval (lowEta ζ (i.succAbove q)) DrBT =
              ∑ q : Fin 4,
                (eval (tauUp Q b ζ i) (H c' k) * eval (tauUp Q b ζ j) (pderiv (lagW3 q) L) -
                  eval (tauUp Q b ζ i) L * eval (tauUp Q b ζ j) (pderiv (lagW3 q) (H c' k))) *
                eval (lowEta ζ (j.succAbove q)) DrBT := by
            have h := congrArg Neg.neg (hDr_id i j ζ)
            simp only [← Finset.sum_neg_distrib] at h
            convert h using 2 <;> ring
          exact dr_sum_eq_of_mul_linFormV hρ₁ hLH (hvBot_inv i j) (hH_nz i) (hH_nz j) hDr_swap η
      rcases hclass_alt hp_ne hp_hom hp_MA hp_inv_e01 hcp_ne hcp_eq with ⟨αp, hαp, hpv⟩ | ⟨αp, hαp, hpv⟩ <;>
        rcases hclass_alt hr_ne hr_hom hr_MA hr_inv_e01 hcr_ne hcr_eq with ⟨αr, hαr, hrv⟩ | ⟨αr, hαr, hrv⟩
      · -- `(C αp, C αr)` → `H c' k = C (αp / αr) * L` and `k = a_ord`!
        have hH_eq : H c' k = C (αp / αr) * L := by
          have hC' : (C (αp / αr) : MvPolynomial (Vertex 4) K) * C αr = C αp := by
            rw [← map_mul, div_mul_cancel₀ _ hαr]
          rw [hH_fac, hL_fac, ← hp_rec, ← hr_rec, hpv, hrv, aeval_C, aeval_C]
          calc D * C αp = D * (C (αp / αr) * C αr) := by rw [hC']
            _ = C (αp / αr) * (D * C αr) := by ring
        have hka : k = a_ord := by
          obtain ⟨s, hs⟩ : ∃ s, L.coeff s ≠ 0 := by
            by_contra hall; push Not at hall
            exact hLa_ne (by ext t; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact hall t)
          have h1 := hL_hom hs
          have hs' : (H c' k).coeff s ≠ 0 := by rw [hH_eq, coeff_C_mul]; exact mul_ne_zero (div_ne_zero hαp hαr) hs
          exact (hH_hom hs').symm.trans h1
        exact ⟨hka, αp / αr, div_ne_zero hαp hαr, hH_eq⟩
      · exfalso
        refine hkill_P1_alt (αr / αp) (div_ne_zero hαr hαp) (Or.inr ?_)
        have hC' : (C (αr / αp) : MvPolynomial (Vertex 4) K) * C αp = C αr := by
          rw [← map_mul, div_mul_cancel₀ _ hαp]
        rw [hL_fac, hH_fac, ← hr_rec, ← hp_rec, hrv, hpv, map_mul, aeval_C, aeval_C, hφ_P1]
        calc D * (C αr * linFormV vBot) = D * (C (αr / αp) * C αp * linFormV vBot) := by rw [hC']
          _ = C (αr / αp) * linFormV vBot * (D * C αp) := by ring
      · exfalso
        refine hkill_P1_alt (αp / αr) (div_ne_zero hαp hαr) (Or.inl ?_)
        have hC' : (C (αp / αr) : MvPolynomial (Vertex 4) K) * C αr = C αp := by
          rw [← map_mul, div_mul_cancel₀ _ hαr]
        rw [hH_fac, hL_fac, ← hp_rec, ← hr_rec, hpv, hrv, map_mul, aeval_C, aeval_C, hφ_P1]
        calc D * (C αp * linFormV vBot) = D * (C (αp / αr) * C αr * linFormV vBot) := by rw [hC']
          _ = C (αp / αr) * linFormV vBot * (D * C αr) := by ring
      · exfalso
        have hu : IsUnit (P1Poly g) :=
          hRP_pr ⟨C αp, by rw [hpv, mul_comm]⟩ ⟨C αr, by rw [hrv, mul_comm]⟩
        obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu
        have h0 := congrArg (MvPolynomial.eval (0 : Fin 10 → K)) hu_eq
        have hP1_0 : eval (0 : Fin 10 → K) (P1Poly g) = 0 := by simp [P1Poly]
        rw [map_mul, map_one, hP1_0, zero_mul] at h0; exact zero_ne_one h0
  · -- `c = 0`: dispatch directly to `World2S2ZSparseW3.false_of_allW3_w1Zero_of_sing`!
    push Not at hc_ne
    refine false_of_allW3_w1Zero_of_sing hQ hα hΔ hW0 hW0R hA1 hB1 hSing hαx hAx hDr_ne (a := a) hg ?_
    intro η i q
    have h := hW123 η i q
    simp only [hc_ne, zero_mul, Finset.sum_const_zero, zero_add] at h
    exact h

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
