/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2SPACells
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2S14Orb03
public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly

/-!
# World II, Subcase S2, `DoublePoleVanishPartialW3`: the cell `{1,2,3}` reduced to its residual

The open cell `O1DPVCell123` is NOT closed here. This file extends
`World2S2FlatBotRevS2Ge2SPACells` and states exactly what is left
(`docs/conjectures/o1-s2-dpv-spa-cell-closure.md`, §§6–7).

* `poleC_single_insertNth`, `poleC_single_insertNth_of_true`, `eval_midProf_pderiv_poleNum_complementPoly`:
  the pole form at the indicator of `Fin.insertNth m false v`, and its coefficient in terms of `Q`.
* `false_of_spa_of_isolated_face`: Theorem SPA (`r ≥ 3`) for two faces `e ≠ j` that are surjective
  from the `W₃` gradients of `complementPoly Q`, when every face `m ≠ e` is separated from `e` by a
  middle vertex with a nonzero gradient of `Q`.
* `false_of_w3SuppEq_123_r_ge_3_of_bit3`, `false_of_w3SuppEq_123_r_ge_3_of_bit1_bit2`: the cell
  `{1,2,3}` at `r ≥ 3`.
* `false_of_dual_w3SuppEq_023`, `false_of_dual_w3SuppEq_013`, `false_of_dual_w3SuppEq_03_a_ne_zero`:
  closures for all `r ≥ 2` from the committed theorems applied to `complementPoly Q`.
* `dpvCell123_of_residual`: `O1DPVCell123` from its residual `r = 2` and `r ≥ 3` parts.
* `not_isBHCCPoly_of_open_cells_123_residual`: `not_isBHCCPoly_of_open_cells` with the cell
  `{1,2,3}` replaced by this residual.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV revDirPoly)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. The pole form at the indicator of `Fin.insertNth m false v` -/

/-- **Lemma I, first part.** For a middle vertex `v`, the pole form of the lower face `m` at the
indicator of `Fin.insertNth m false v` is the coefficient of the pole form at `v`. -/
theorem poleC_single_insertNth (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K) (m : Fin 5)
    {v : Vertex 4} (hvb : v ≠ bot4V) (hvt : v ≠ top4V) :
    poleC R m₀ m (Pi.single (Fin.insertNth m false v : Vertex 5) 1) =
      -(eval m₀ (allDegAlpha R))⁻¹ *
        eval (midProf m₀) (pderiv v
          (botTopC01 R + C (-eval m₀ (allDegGamma R) / eval m₀ (allDegAlpha R)) *
            botTopC11 R)) := by
  classical
  unfold poleC poleForm
  simp only []
  rw [map_mul, eval_C, eval_homogPartBT_one_shiftPolyBT]
  have hlow (w : Vertex 4) :
      lowVec m (Pi.single (Fin.insertNth m false v : Vertex 5) (1 : K)) w =
        if w = v then 1 else 0 := by
    unfold lowVec
    by_cases hbt : w = bot4V ∨ w = top4V
    · rw [ite_eq_left hbt, ite_eq_right]
      rintro rfl
      exact hbt.elim hvb hvt
    · rw [ite_eq_right hbt, Pi.single_apply]
      exact if_congr ⟨fun h ↦ Fin.insertNth_right_injective (α := fun _ ↦ Bool) (p := m) false h,
        fun h ↦ by rw [h]⟩ rfl rfl
  simp only [hlow]
  rw [Finset.sum_eq_single v (fun w _ hw ↦ by rw [ite_eq_right hw, mul_zero])
    (fun hv ↦ absurd (Finset.mem_univ _) hv), ite_eq_left rfl, mul_one]

/-- **Lemma I, second part.** If the vertex `Fin.insertNth m false v` has bit `m'` equal to `true`,
it is not in the lower face `m'`, and the pole form of `m'` vanishes at its indicator. -/
theorem poleC_single_insertNth_of_true (R : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K)
    (m m' : Fin 5) (v : Vertex 4)
    (h : (Fin.insertNth m false v : Vertex 5) m' = true) :
    poleC R m₀ m' (Pi.single (Fin.insertNth m false v : Vertex 5) 1) = 0 := by
  classical
  unfold poleC poleForm
  simp only []
  rw [map_mul, eval_C, eval_homogPartBT_one_shiftPolyBT]
  have hlow (w : Vertex 4) :
      lowVec m' (Pi.single (Fin.insertNth m false v : Vertex 5) (1 : K)) w = 0 := by
    unfold lowVec
    by_cases hbt : w = bot4V ∨ w = top4V
    · rw [ite_eq_left hbt]
    · rw [ite_eq_right hbt, Pi.single_apply, ite_eq_right]
      intro heq
      have hk := congrFun heq m'
      rw [Fin.insertNth_apply_same, h] at hk
      exact Bool.noConfusion hk
  simp only [hlow, mul_zero, Finset.sum_const_zero]

/-! ### 2. Transport of a pole coefficient to `Q` -/

private theorem weightFin5_vertexComplement_c123 :
    ∀ w : Vertex 4, weightFin5 (vertexComplement w) = Fin.rev (weightFin5 w) := by
  decide

private theorem midProf_vertexComplement_c123 (m₀ : Fin 3 → K) (w : Vertex 4) :
    midProf m₀ (vertexComplement w) = midProf (m₀ ∘ Fin.rev) w := by
  unfold midProf
  rw [weightFin5_vertexComplement_c123]
  generalize weightFin5 w = k
  fin_cases k <;> rfl

/-- **Lemma T.** The coefficient of the pole form of `complementPoly Q` at a vertex `v ≠ bot4V` is
the mixed derivative `∂_{vertexComplement v} ∂_bot Q` at the layered zero of `Q` over the reversed
middle triple. -/
theorem eval_midProf_pderiv_poleNum_complementPoly {Q : MvPolynomial (Vertex 4) K}
    (hMAQ : IsMultiAffine Q) {v : Vertex 4} (hvb : v ≠ bot4V) (m₀ : Fin 3 → K) {x' : Fin 4 → K}
    (hmid : midTriple x' = m₀ ∘ Fin.rev) :
    eval (midProf m₀) (pderiv v
      (botTopC01 (complementPoly Q) +
        C (-eval m₀ (allDegGamma (complementPoly Q)) / eval m₀ (allDegAlpha (complementPoly Q))) *
          botTopC11 (complementPoly Q))) =
      eval (splitProfX Q x') (pderiv (vertexComplement v) (pderiv bot4V Q)) := by
  have hMAR : IsMultiAffine (complementPoly Q) := isMultiAffine_complementPoly hMAQ
  set x₀ : K := -eval m₀ (allDegGamma (complementPoly Q)) /
    eval m₀ (allDegAlpha (complementPoly Q)) with hx₀
  set Z : Vertex 4 → K := update (midProf m₀) bot4V x₀ with hZ
  have h01 := botTopC01_deg_bot_top hMAR
  have h11 := botTopC11_deg_bot_top hMAR
  have hZmid (G : MvPolynomial (Vertex 4) K) (hb : G.degreeOf bot4V = 0) :
      eval Z (pderiv v G) = eval (midProf m₀) (pderiv v G) :=
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v bot4V G).trans_eq hb))
      (fun w hw ↦ by rw [hZ, update_of_ne hw])
  have hsb : (bot4V : Vertex 4) ≠ v := hvb.symm
  -- Step a: the left side is `∂_v ∂_top R` at `Z`.
  have hZb : Z bot4V = x₀ := by rw [hZ, update_self]
  have hL : pderiv v
      (botTopC01 (complementPoly Q) + C x₀ * botTopC11 (complementPoly Q)) =
      pderiv v (botTopC01 (complementPoly Q)) +
        C x₀ * pderiv v (botTopC11 (complementPoly Q)) := by
    rw [map_add, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
  have hR : pderiv v
      (botTopC01 (complementPoly Q) + X bot4V * botTopC11 (complementPoly Q)) =
      pderiv v (botTopC01 (complementPoly Q)) +
        X bot4V * pderiv v (botTopC11 (complementPoly Q)) := by
    rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne hsb, smul_zero, add_zero,
      smul_eq_mul]
  have ha : eval (midProf m₀) (pderiv v
      (botTopC01 (complementPoly Q) + C x₀ * botTopC11 (complementPoly Q))) =
      eval Z (pderiv v (pderiv top4V (complementPoly Q))) := by
    rw [pderiv_top4V_eq_botTop hMAR, hL, hR]
    simp only [map_add, map_mul, eval_C, eval_X]
    rw [hZmid _ h01.1, hZmid _ h11.1, hZb]
  -- Step b: transport through `complementPoly`.
  have hb : pderiv v (pderiv top4V (complementPoly Q)) =
      complementPoly (pderiv (vertexComplement v) (pderiv bot4V Q)) := by
    rw [pderiv_complementPoly, pderiv_complementPoly,
      (by decide : vertexComplement top4V = bot4V)]
  rw [ha, hb, eval_complementPoly]
  -- Step d: compare the two profiles off `bot4V`.
  have hdeg : (pderiv (vertexComplement v) (pderiv bot4V Q)).degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt (vertexComplement v) bot4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMAQ bot4V)))
  refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg fun w hw ↦ ?_
  by_cases hwt : w = top4V
  · subst hwt
    have htop : splitProfX Q x' top4V = x4Val Q x' := by
      rw [congrFun (splitProfX_eq_weightFin5 Q x') top4V, weightFin5_top4V]; rfl
    rw [htop, (by decide : vertexComplement top4V = bot4V), hZ, update_self, hx₀]
    unfold x4Val
    rw [hmid, allDegGamma_complementPoly, allDegAlpha_complementPoly, eval_rename, eval_rename]
  · have hcb : vertexComplement w ≠ bot4V := fun hc ↦ hwt
      ((by decide : ∀ w : Vertex 4, vertexComplement w = bot4V → w = top4V) w hc)
    rw [hZ, update_of_ne hcb, splitProfX_eq_midProf_of_ne Q x' hw hwt, hmid,
      midProf_vertexComplement_c123]

/-! ### 3. Theorem SPA for an isolated surjective face -/

/-- **Theorem B (`r ≥ 3`).** Let `e ≠ j` be faces such that the `W₃` gradients of `complementPoly Q`
at `lagW3 (spaDualIdx e q)` and at `lagW3 (spaDualIdx j q)` are nonzero for all `q` (both faces are
surjective). Assume that for every face `m ≠ e` there is a middle vertex `vsel m` with
`(Fin.insertNth m false (vsel m)) e = true` and a nonzero cleared gradient of `Q` at
`vertexComplement (vsel m)` (the face `e` is a singleton `poleC` class). Then
`DoublePoleVanishData Q` with `3 ≤ globalMinOrderBT` is impossible. -/
theorem false_of_spa_of_isolated_face [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    {e j : Fin 5} (hje : e ≠ j)
    (hgRe : ∀ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 (spaDualIdx e q)) ≠ 0)
    (hgRj : ∀ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 (spaDualIdx j q)) ≠ 0)
    (vsel : Fin 5 → Vertex 4)
    (hv : ∀ m : Fin 5, m ≠ e → vsel m ≠ bot4V ∧ vsel m ≠ top4V ∧
      (Fin.insertNth m false (vsel m) : Vertex 5) e = true ∧
      clearedGradX Q (vertexComplement (vsel m)) ≠ 0) : False := by
  classical
  obtain ⟨q₀, hej⟩ := Fin.exists_succAbove_eq hje
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR : AllDegCandidate (complementPoly Q) := dpvCandR h
  have hMAQ : IsMultiAffine Q := hCQ.multiAffine
  have hMAR : IsMultiAffine (complementPoly Q) := hCR.multiAffine
  have hαR : allDegAlpha (complementPoly Q) ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hΔR : allDegDisc (complementPoly Q) = 0 := allDegDisc_rev_aw3 h.hΔ
  have hrQ : globalMinOrderBT hCQ = globalMinOrderBT hCR :=
    (globalMinOrderBT_complementPoly hCQ hCR).symm
  have hr3' : 3 ≤ globalMinOrderBT hCR := hr3
  obtain ⟨P_open, hP_open_ne, hDr_ne_of⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  let ρ : Fin 4 → Fin 4 := ![0, 3, 2, 1]
  have hρ : Function.Injective ρ := by decide
  have hren_ne {P : MvPolynomial (Fin 3) K} (hP : P ≠ 0) : rename Fin.succ P ≠ 0 := fun h0 ↦
    hP (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  let P_all : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha (complementPoly Q)) * rename Fin.succ P_open *
      (∏ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 (spaDualIdx e q))) *
      (∏ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 (spaDualIdx j q))) *
      (∏ m ∈ Finset.univ.erase e, rename ρ (clearedGradX Q (vertexComplement (vsel m))))
  have hP_all_ne : P_all ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hren_ne hαR) (hren_ne hP_open_ne))
      (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hgRe q))
      (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hgRj q))
      (Finset.prod_ne_zero_iff.mpr fun m hm h0 ↦ (hv m (Finset.mem_erase.mp hm).1).2.2.2
        (MvPolynomial.rename_injective ρ hρ (h0.trans (map_zero _).symm)))
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_all_ne
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [P_all, map_mul, map_prod, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨hαx, hP_m⟩, hgx_e⟩, hgx_j⟩, hgx_Q⟩ := hx
  have hmid' : midTriple (x ∘ ρ) = midTriple x ∘ Fin.rev := by
    funext i; fin_cases i <;> rfl
  have hαQ' : eval (midTriple (x ∘ ρ)) (allDegAlpha Q) ≠ 0 := by
    have h1 := congrArg (eval (midTriple x)) (allDegAlpha_complementPoly Q)
    rw [eval_rename] at h1
    rw [hmid', ← h1]; exact hαx
  have hV_R : homogPartBT 1
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q))) = 0 :=
    homogPartBT_lt_globalMinOrderBT_eq_zero hCR (by omega) _
  have hV_Q : homogPartBT 1 (shiftPolyBT (midProf (midTriple (x ∘ ρ))) (botTopDisc Q)) = 0 :=
    homogPartBT_lt_globalMinOrderBT_eq_zero hCQ (by omega) _
  have hlag : ∀ q : Fin 4, lagW3 q ≠ bot4V ∧ lagW3 q ≠ top4V := by decide
  have hog (q : Fin 4) (hg : eval x (clearedGradX (complementPoly Q) (lagW3 q)) ≠ 0) :
      offPoleGrad (complementPoly Q) (midTriple x) (lagW3 q) ≠ 0 :=
    offPoleGrad_ne_zero_of_eval_clearedGradX_ne_zero hMAR hΔR hαx hV_R (hlag q).1 (hlag q).2 hg
  have hsurj_e := offPoleMap_surj_of_offPoleGrad_ne_zero (complementPoly Q) (midTriple x) e
    (fun q ↦ hog _ (Finset.prod_ne_zero_iff.mp hgx_e q (Finset.mem_univ q)))
  have hsurj_j := offPoleMap_surj_of_offPoleGrad_ne_zero (complementPoly Q) (midTriple x) j
    (fun q ↦ hog _ (Finset.prod_ne_zero_iff.mp hgx_j q (Finset.mem_univ q)))
  have hsep : ∀ m : Fin 5, m ≠ j.succAbove q₀ →
      ∃ u : Vertex 5 → K, poleC (complementPoly Q) (midTriple x) m u ≠
        poleC (complementPoly Q) (midTriple x) (j.succAbove q₀) u := by
    intro m hm
    rw [hej] at hm ⊢
    obtain ⟨hvb, hvt, hbit, -⟩ := hv m hm
    have hgm : eval (x ∘ ρ) (clearedGradX Q (vertexComplement (vsel m))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hgx_Q m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
    have hc' := eval_splitProfX_pderiv_pderiv_bot4V_ne_zero hMAQ h.hΔ hαQ' hV_Q hgm
    refine ⟨Pi.single (Fin.insertNth m false (vsel m) : Vertex 5) 1, ?_⟩
    rw [poleC_single_insertNth (complementPoly Q) (midTriple x) m hvb hvt,
      poleC_single_insertNth_of_true (complementPoly Q) (midTriple x) m e (vsel m) hbit,
      eval_midProf_pderiv_poleNum_complementPoly hMAQ hvb (midTriple x) hmid']
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hαx)) hc'
  exact thm_SPA_of_surj hMAR hCR.consistent hCR.irreducible hCR.fullSupport hΔR hαx hr3'
    (fun k hk ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCR hk _) (hDr_ne_of _ hP_m) j q₀ hsep
    (hej ▸ hsurj_e) hsurj_j

/-! ### 4. The cell `{1,2,3}` at `r ≥ 3` -/

/-- **Cell `{1,2,3}`, `r ≥ 3`, face `4` isolated.** If some middle vertex `u` with `u 3 = false`
has a nonzero cleared gradient of `Q`, then `False`. (For `u = lagW3 3` this is
`false_of_w3SuppEq_123_r_ge_3_of_q3`; the other such vertices are the weight-two vertices
`1100`, `1010`, `0110`.) -/
theorem false_of_w3SuppEq_123_r_ge_3_of_bit3 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {1, 2, 3}) (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    {u : Vertex 4} (hub : u ≠ bot4V) (hut : u ≠ top4V) (hu3 : u 3 = false)
    (hgu : clearedGradX Q u ≠ 0) : False := by
  refine false_of_spa_of_isolated_face h hr3 (e := 4) (j := 3) (by decide)
    (fun q ↦ (hT _).mpr ((by decide : ∀ q : Fin 4,
      spaDualIdx 4 q ∈ ({1, 2, 3} : Finset (Fin 4))) q))
    (fun q ↦ (hT _).mpr ((by decide : ∀ q : Fin 4,
      spaDualIdx 3 q ∈ ({1, 2, 3} : Finset (Fin 4))) q))
    (fun _ ↦ vertexComplement u) (fun m hm ↦ ⟨?_, ?_, ?_, ?_⟩)
  · exact fun hc ↦ hut ((by decide : ∀ w : Vertex 4, vertexComplement w = bot4V → w = top4V) u hc)
  · exact fun hc ↦ hub ((by decide : ∀ w : Vertex 4, vertexComplement w = top4V → w = bot4V) u hc)
  · exact (by decide : ∀ (m : Fin 5) (w : Vertex 4), m ≠ 4 → w 3 = false →
      (Fin.insertNth m false (vertexComplement w) : Vertex 5) 4 = true) m u hm hu3
  · rw [vertexComplement_involutive]; exact hgu

/-- **Cell `{1,2,3}`, `r ≥ 3`, face `2` isolated.** If some middle vertex `u₁` with `u₁ 1 = false`
and some middle vertex `u₂` with `u₂ 2 = false` have nonzero cleared gradients of `Q`, then
`False`. (For `u₁ = lagW3 1`, `u₂ = lagW3 2` this is the case `{1,2} ⊆ T_Q`.) -/
theorem false_of_w3SuppEq_123_r_ge_3_of_bit1_bit2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {1, 2, 3}) (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    {u₁ u₂ : Vertex 4} (hu₁b : u₁ ≠ bot4V) (hu₁t : u₁ ≠ top4V) (hu₁ : u₁ 1 = false)
    (hg₁ : clearedGradX Q u₁ ≠ 0)
    (hu₂b : u₂ ≠ bot4V) (hu₂t : u₂ ≠ top4V) (hu₂ : u₂ 2 = false)
    (hg₂ : clearedGradX Q u₂ ≠ 0) : False := by
  have hcb : ∀ w : Vertex 4, w ≠ top4V → vertexComplement w ≠ bot4V := by decide
  have hct : ∀ w : Vertex 4, w ≠ bot4V → vertexComplement w ≠ top4V := by decide
  have hlo : ∀ (m : Fin 5) (w : Vertex 4), (m : ℕ) < 2 → w 1 = false →
      (Fin.insertNth m false (vertexComplement w) : Vertex 5) 2 = true := by decide
  have hhi : ∀ (m : Fin 5) (w : Vertex 4), m ≠ 2 → ¬ (m : ℕ) < 2 → w 2 = false →
      (Fin.insertNth m false (vertexComplement w) : Vertex 5) 2 = true := by decide
  refine false_of_spa_of_isolated_face h hr3 (e := 2) (j := 3) (by decide)
    (fun q ↦ (hT _).mpr ((by decide : ∀ q : Fin 4,
      spaDualIdx 2 q ∈ ({1, 2, 3} : Finset (Fin 4))) q))
    (fun q ↦ (hT _).mpr ((by decide : ∀ q : Fin 4,
      spaDualIdx 3 q ∈ ({1, 2, 3} : Finset (Fin 4))) q))
    (fun m ↦ if (m : ℕ) < 2 then vertexComplement u₁ else vertexComplement u₂) (fun m hm ↦ ?_)
  by_cases hm2 : (m : ℕ) < 2
  · simp only [ite_eq_left hm2]
    exact ⟨hcb u₁ hu₁t, hct u₁ hu₁b, hlo m u₁ hm2 hu₁,
      by rw [vertexComplement_involutive]; exact hg₁⟩
  · simp only [ite_eq_right hm2]
    exact ⟨hcb u₂ hu₂t, hct u₂ hu₂b, hhi m u₂ hm hm2 hu₂,
      by rw [vertexComplement_involutive]; exact hg₂⟩

/-! ### 5. Closures for all `r ≥ 2` from the committed theorems applied to `complementPoly Q` -/

theorem w3SuppEq_complementPoly_iff (Q : MvPolynomial (Vertex 4) K) (T : Finset (Fin 4)) :
    W3SuppEq (complementPoly Q) T ↔ ∀ q : Fin 4, clearedGradX Q (lagW3 q) ≠ 0 ↔ q ∈ T := by
  unfold W3SuppEq
  rw [complementPoly_involutive]

/-- **`T_Q = {0,2,3}`, all `r ≥ 2`** (any `W₃` support of `complementPoly Q`). -/
theorem false_of_dual_w3SuppEq_023 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hTQ : W3SuppEq (complementPoly Q) {0, 2, 3}) : False :=
  false_of_w3SuppEq_023_r_ge_2 (doublePoleVanishData_complementPoly h) hTQ
    (two_le_globalMinOrderBT_of_w3SuppEq_023 (doublePoleVanishData_complementPoly h) hTQ)

/-- **`T_Q = {0,1,3}`, all `r ≥ 2`** (through `revDirPoly`). -/
theorem false_of_dual_w3SuppEq_013 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hTQ : W3SuppEq (complementPoly Q) {0, 1, 3}) : False := by
  have h' := doublePoleVanishData_revDirPoly (doublePoleVanishData_complementPoly h)
  have hT' : W3SuppEq (revDirPoly (complementPoly Q)) {0, 2, 3} := by
    have himg : ({0, 1, 3} : Finset (Fin 4)).image Fin.rev = {0, 2, 3} := by decide
    rw [← himg]; exact w3SuppEq_revDirPoly hTQ
  exact false_of_w3SuppEq_023_r_ge_2 h' hT' (two_le_globalMinOrderBT_of_w3SuppEq_023 h' hT')

/-- **`T_Q = {0,3}` with a nonzero `W₂` gradient of `Q`, all `r ≥ 2`.** -/
theorem false_of_dual_w3SuppEq_03_a_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hTQ : W3SuppEq (complementPoly Q) {0, 3})
    (ha : ∃ k : Fin 6, clearedGradX Q (w2V k) ≠ 0) : False := by
  have h' := doublePoleVanishData_complementPoly h
  have hr2 := two_le_globalMinOrderBT_of_nonempty_W3 h' ⟨0, (hTQ 0).mpr (by decide)⟩
  refine false_of_w3SuppEq_03_a_ne_zero_r_ge_2 h' hr2 ((hTQ 0).mpr (by decide))
    (by by_contra hne; exact absurd ((hTQ 1).mp hne) (by decide))
    (by by_contra hne; exact absurd ((hTQ 2).mp hne) (by decide))
    ((hTQ 3).mpr (by decide)) ?_
  obtain ⟨k, hk⟩ := ha
  exact ⟨k, by rw [complementPoly_involutive]; exact hk⟩

/-! ### 6. The residual of the cell `{1,2,3}` -/

/-- **`O1DPVCell123` from its residual.** The cell `{1,2,3}` (shape of
`hypWorldIIS2DoublePoleVanishPartialW3_of_ge2_orbits`) follows from:
* `hr2`: the part `r = 2`, where `T` is the `W₃` support of `Q`, `T ≠ {0,2,3}`, `T ≠ {0,1,3}`, and
  the `W₂` gradients of `Q` vanish if `T = {0,3}`;
* `hr3`: the part `r ≥ 3` where the cleared gradient of `Q` vanishes at every middle vertex `u`
  with `u 3 = false`, and either at every middle `u` with `u 1 = false` or at every middle `u`
  with `u 2 = false`. -/
theorem dpvCell123_of_residual [IsAlgClosed K] [CharZero K]
    (hr2 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      ∀ T : Finset (Fin 4), W3SuppEq Q {1, 2, 3} → W3SuppEq (complementPoly Q) T →
        globalMinOrderBT (dpvCandR h) = 2 → T ≠ {0, 2, 3} → T ≠ {0, 1, 3} →
        (T = {0, 3} → ∀ k : Fin 6, clearedGradX Q (w2V k) = 0) → False)
    (hr3 : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1, 2, 3} → 3 ≤ globalMinOrderBT (dpvCandR h) →
        (∀ u : Vertex 4, u ≠ bot4V → u ≠ top4V → u 3 = false → clearedGradX Q u = 0) →
        ((∀ u : Vertex 4, u ≠ bot4V → u ≠ top4V → u 1 = false → clearedGradX Q u = 0) ∨
          (∀ u : Vertex 4, u ≠ bot4V → u ≠ top4V → u 2 = false → clearedGradX Q u = 0)) →
        False) :
    ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1, 2, 3} → 2 ≤ globalMinOrderBT (dpvCandR h) → False := by
  classical
  intro Q h hT hr
  rcases (show globalMinOrderBT (dpvCandR h) = 2 ∨ 3 ≤ globalMinOrderBT (dpvCandR h) by omega)
    with h2 | h3
  · let T : Finset (Fin 4) :=
      Finset.univ.filter fun q : Fin 4 ↦ clearedGradX Q (lagW3 q) ≠ 0
    have hTQ : W3SuppEq (complementPoly Q) T :=
      (w3SuppEq_complementPoly_iff Q T).mpr fun q ↦ by simp [T]
    refine hr2 Q h T hT hTQ h2 (fun hE ↦ ?_) (fun hE ↦ ?_) (fun hE k ↦ ?_)
    · exact false_of_dual_w3SuppEq_023 h (hE ▸ hTQ)
    · exact false_of_dual_w3SuppEq_013 h (hE ▸ hTQ)
    · by_contra hk
      exact false_of_dual_w3SuppEq_03_a_ne_zero h (hE ▸ hTQ) ⟨k, hk⟩
  · refine hr3 Q h hT h3 (fun u hub hut hu3 ↦ ?_) ?_
    · by_contra hgu
      exact false_of_w3SuppEq_123_r_ge_3_of_bit3 h hT h3 hub hut hu3 hgu
    · by_contra hcon
      rw [not_or] at hcon
      obtain ⟨h1, h2'⟩ := hcon
      push Not at h1 h2'
      obtain ⟨u₁, hu₁b, hu₁t, hu₁, hg₁⟩ := h1
      obtain ⟨u₂, hu₂b, hu₂t, hu₂, hg₂⟩ := h2'
      exact false_of_w3SuppEq_123_r_ge_3_of_bit1_bit2 h hT h3 hu₁b hu₁t hu₁ hg₁ hu₂b hu₂t hu₂ hg₂

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

/-- **O1 master reduction with the cell `{1,2,3}` replaced by its residual.** This is
`not_isBHCCPoly_of_open_cells` with `O1DPVCell123 K` replaced by the two hypotheses of
`dpvCell123_of_residual`. The cell `{1,2,3}` is still open: its `r = 2` part and the stated part of
`r ≥ 3` remain. -/
theorem not_isBHCCPoly_of_open_cells_123_residual {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K]
    (h123 : O1SingCell123 K) (h03 : O1SingCell03 K) (h02 : O1SingCell02 K)
    (h01 : O1SingCell01 K) (h12 : O1SingCell12 K) (h0 : O1SingCell0 K) (h1 : O1SingCell1 K)
    (hW3ZeroNonzero : O1SingCellW3ZeroNonzero K)
    (h03_r2' : O1DPVCell03A0 K)
    (h123_r2_res : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      ∀ T : Finset (Fin 4), W3SuppEq Q {1, 2, 3} → W3SuppEq (complementPoly Q) T →
        globalMinOrderBT (dpvCandR h) = 2 → T ≠ {0, 2, 3} → T ≠ {0, 1, 3} →
        (T = {0, 3} → ∀ k : Fin 6, clearedGradX Q (w2V k) = 0) → False)
    (h123_r3_res : ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : DoublePoleVanishData Q,
      W3SuppEq Q {1, 2, 3} → 3 ≤ globalMinOrderBT (dpvCandR h) →
        (∀ u : Vertex 4, u ≠ bot4V → u ≠ top4V → u 3 = false → clearedGradX Q u = 0) →
        ((∀ u : Vertex 4, u ≠ bot4V → u ≠ top4V → u 1 = false → clearedGradX Q u = 0) ∨
          (∀ u : Vertex 4, u ≠ bot4V → u ≠ top4V → u 2 = false → clearedGradX Q u = 0)) →
        False)
    (h02_r2 : O1DPVCell02 K) (h12_r2 : O1DPVCell12 K) (h01_r2 : O1DPVCell01 K)
    (h0_r2 : O1DPVCell0 K) (h1_r2 : O1DPVCell1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False :=
  not_isBHCCPoly_of_open_cells h123 h03 h02 h01 h12 h0 h1 hW3ZeroNonzero h03_r2'
    (dpvCell123_of_residual h123_r2_res h123_r3_res) h02_r2 h12_r2 h01_r2 h0_r2 h1_r2 h

end IntegrableSystems.BHCC.GlobalO1
