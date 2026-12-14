module

/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Base
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PolePathBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DPVDefs

/-!
# Support-free hypotheses of `polePath_eval_pair_r2` for a `DoublePoleVanishData` polynomial

`polePath_eval_pair_r2` is stated for an abstract `R` and a point `x`. Its support-specific callers
(`false_of_w3SuppEq_023_r_ge_2`, and the `{0, 3}` closures through
`codim1_two_w3_equal_pole_rel_r_ge_2`) discharge its hypotheses for `R := complementPoly Q`.
This file checks that none of those hypotheses needs the `W3` support (`W3SuppEq`):

* `hMAR`, `hcons`, `hΔR`, `hW0R`, `hA1R`, `hB1R` come from `DoublePoleVanishData` alone;
* `hαx`, `hAx` hold off the zero set of one nonzero polynomial `F` in `x`;
* `hDr_van` and `hvanQ_pole` need only `2 ≤ globalMinOrderBT (dpvCandR h)`;
* `hinf_tau` needs `hαx`, `hAx`, `2 ≤ r` and the `DoublePoleVanishData` fields
  (it is copied from `false_of_w3SuppEq_023_r_ge_2`, where the support was never used);
* `hk_lt`, `ha_lt` only define the orders `k`, `a_ord` and are kept as hypotheses.

## Main results

* `dpv_infUpSer_coeff_one_eq_tauUp`: the `hinf_tau` identity at any `x` with `α(x) ≠ 0`, `A(x) ≠ 0`.
* `dpv_polePath_hyps_generic`: a nonzero `F : MvPolynomial (Fin 4) K` such that every `x` with
  `eval x F ≠ 0` satisfies all `x`-dependent hypotheses of `polePath_eval_pair_r2`.
* `dpv_polePath_eval_pair_r2_generic`: the conclusion of `polePath_eval_pair_r2` for all such `x`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-- `allDegA (complementPoly Q) ≠ 0` for a `DoublePoleVanishData` polynomial (copied from
`false_of_w3SuppEq_023_r_ge_2`). -/
theorem dpv_allDegA_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) :
    allDegA (complementPoly Q) ≠ 0 := by
  set R := complementPoly Q
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  intro h0
  have hev (x' : Fin 4 → K) : eval (midTriple x') (allDegAlpha R) * x' 0 +
      eval (midTriple x') (allDegGamma R) = 0 := by
    have hx' := congrArg (MvPolynomial.eval x') h0
    unfold allDegA at hx'
    have hmx : x' ∘ Fin.succ = midTriple x' := by funext i; fin_cases i <;> rfl
    simpa [eval_rename, hmx] using hx'
  obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr hαR
  have h1 := hev ![1, m 0, m 1, m 2]
  have h2 := hev ![0, m 0, m 1, m 2]
  have hmid1 : midTriple ![1, m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
  have hmid2 : midTriple ![0, m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
  rw [hmid1] at h1; rw [hmid2] at h2
  simp only [Matrix.cons_val_zero] at h1 h2
  exact hm (by linear_combination h1 - h2)

/-- **`hinf_tau` without support data.** For a `DoublePoleVanishData` polynomial `Q` with
`2 ≤ globalMinOrderBT (dpvCandR h)` and any `x` with `α(x) ≠ 0`, `A(x) ≠ 0`, the first-order
coefficient of `infUpSer` is `tauUp`. The proof is the `hinf_tau` block of
`false_of_w3SuppEq_023_r_ge_2`, which never uses the `W3` support. -/
theorem dpv_infUpSer_coeff_one_eq_tauUp [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0)
    (η' : Vertex 5 → K) (m' : Fin 5) :
    (fun v ↦ PowerSeries.coeff 1 (infUpSer (complementPoly Q) x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY (complementPoly Q) x 0 v))) =
      tauUp (complementPoly Q) (layB (x 0) (x 1) (x 2) (x 3)) η' m' := by
  classical
  set R := complementPoly Q
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR : AllDegCandidate R := dpvCandR h
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 h.hΔ
  set b : InitialData 4 K := layB (x 0) (x 1) (x 2) (x 3)
  set U : Vertex 4 → K := oneStepProfY R x 0
  set a : Fin 6 → K := fun k ↦ -eval (splitProfX R x) (pderiv (w2V k) R) / eval x (allDegA R)
  set g : Fin 4 → K := fun q ↦ -eval (splitProfX R x) (pderiv (lagW3 q) R) / eval x (allDegA R)
  have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ k : Fin 6, a k * η (Fin.insertNth (i.succAbove q) false (w2V k)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) :=
    tauUp_layB_lagW3_eq_w23 hCQ.multiAffine h.hΔ h.hvanQ hαx hAx
  have hDr_van : ∀ n < globalMinOrderBT hCR,
      homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
    fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCR hn (midTriple x)
  have hvanQ_pole : ∀ v : Vertex 4, eval (poleW0 R x) (pderiv v R) = 0 :=
    eval_poleW0_pderiv_eq_zero_of_revN1_r2 h.hQ h.hΔ hr2 hαx
  have hL0_eq (v : Vertex 4) :
      -eval (poleW0 R x) (pderiv bot4V (pderiv v R)) / eval (midTriple x) (allDegAlpha R) =
        -eval (splitProfX R x) (pderiv v R) / eval x (allDegA R) := by
    set t₀ := x 0 + eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R)
    have hxs : x = xShift0 R x t₀ := by funext i; fin_cases i <;> simp [xShift0, t₀]
    have ht₀ : t₀ ≠ 0 := fun h0 ↦ hAx (by rw [hxs, eval_allDegA_xShift0 R hαx t₀, h0, mul_zero])
    have hAt : eval x (allDegA R) = eval (midTriple x) (allDegAlpha R) * t₀ := by
      conv_lhs => rw [hxs]; exact eval_allDegA_xShift0 R hαx t₀
    have hsp' : eval (splitProfX R x) (pderiv v R) =
        t₀ * eval (poleW0 R x) (pderiv bot4V (pderiv v R)) := by
      have hlin := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V + t₀)
      have hlin0 := eval_update_of_degreeOf_le_one
        ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V)
      have h1 : splitProfX R x = update (poleW0 R x) bot4V (poleW0 R x bot4V + t₀) := by
        conv_lhs => rw [hxs]; exact splitProfX_xShift0 R x t₀
      rw [← h1] at hlin; rw [update_eq_self, hvanQ_pole v] at hlin0
      linear_combination hlin - hlin0
    rw [hAt, hsp']; field_simp [hαx, ht₀]
  have hth1 (m : Fin 5) : theta1 R (xShift0 R x 1) η' m =
      ∑ k : Fin 6, a k * η' (Fin.insertNth m false (w2V k)) +
      ∑ p : Fin 4, g p * η' (Fin.insertNth m false (lagW3 p)) := by
    rw [theta1_xShift0 hMAR hΔR hαx one_ne_zero η' m]
    have hrew : (∑ v : Vertex 4, if v = top4V then (0 : K) else
        (-(eval (poleW0 R x) (pderiv bot4V (pderiv v R))) / eval (midTriple x) (allDegAlpha R) +
          (1 : K)⁻¹ * (-(eval (poleW0 R x) (pderiv v R)) / eval (midTriple x) (allDegAlpha R))) *
          η' (Fin.insertNth m false v)) =
        ∑ v ∈ Finset.univ.erase top4V,
          (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η' (Fin.insertNth m false v) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ top4V), ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hv), hvanQ_pole v, neg_zero, zero_div, mul_zero, add_zero,
        hL0_eq v]
    rw [hrew]
    have hpart : (Finset.univ.erase top4V : Finset (Vertex 4)) =
        ({bot4V} ∪ Finset.univ.image singV) ∪ (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by
      decide
    have hd1 : Disjoint ({bot4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
        (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by decide
    have hd2 : Disjoint ({bot4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
    have hd3 : Disjoint (Finset.univ.image w2V : Finset (Vertex 4)) (Finset.univ.image lagW3) := by
      decide
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
    have h0_bot : ∑ v ∈ ({bot4V} : Finset (Vertex 4)),
        (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η' (Fin.insertNth m false v) = 0 := by
      rw [Finset.sum_singleton, eval_splitProfX_pderiv_bot4V_eq_zero_s14 hCQ.multiAffine h.hvanQ hαx]; ring
    have h0_w1 : ∑ v ∈ Finset.univ.image singV,
        (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η' (Fin.insertNth m false v) = 0 := by
      rw [Finset.sum_image
        (fun a' _ b' _ h' ↦ (by decide : ∀ p q : Fin 4, singV p = singV q → p = q) a' b' h')]
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hCQ.multiAffine h.hvanQ hαx p]
        ring
    rw [h0_bot, h0_w1, zero_add, zero_add,
      Finset.sum_image (fun a' _ b' _ h' ↦ (by decide : ∀ p q : Fin 6, w2V p = w2V q → p = q) a' b' h'),
      Finset.sum_image (fun a' _ b' _ h' ↦ lagW3_injective h')]
  have hgen1 : (fun v ↦ PowerSeries.coeff 1
      (genUpSer R (xShift0 R x 1) (etaSer η') m' 0 v - PowerSeries.C (U v))) = tauUp R b η' m' := by
    funext v; rw [coeff_one_genUpSer_sub]; unfold PoleJetGood.mt
    by_cases hvt : v = top4V
    · subst hvt; rw [ite_eq_left (show top4V = PoleJetGood.top4 from rfl), tauUp_top]
    · rw [ite_eq_right (show v ≠ PoleJetGood.top4 from hvt)]
      by_cases hv3 : Cube.weight v = 3
      · obtain ⟨q, rfl⟩ :=
          (by decide : ∀ v' : Vertex 4, Cube.weight v' = 3 → ∃ q : Fin 4, v' = lagW3 q) v hv3
        have hidx : PoleJetGood.lagIdx (lagW3 q) = q :=
          (by decide : ∀ q' : Fin 4, PoleJetGood.lagIdx (lagW3 q') = q') q
        rw [ite_eq_left hv3, hidx]; dsimp only; rw [hth1, hW23]
      · have hlt4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4 :=
          (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), v' ≠ top4V → Cube.weight v' ≠ 3 →
            Cube.weight (Fin.insertNth i' true v' : Vertex 5) < 4) m' v hvt hv3
        rw [ite_eq_right hv3]; unfold tauUp; rw [ite_eq_left hlt4]; rfl
  rw [← hgen1]; funext v
  have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η' M) = 0 := fun M ↦ by simp [etaSer]
  have hagree : PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v) =
      PowerSeries.coeff 1 (genUpSer R (xShift0 R x 1) (etaSer η') m' 0 v) := by
    unfold infUpSer genUpSer
    by_cases hlt : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4
    · have hne0 : Cube.weight (Fin.insertNth m' true v : Vertex 5) ≠ 0 := by
        have := (by decide : ∀ (i' : Fin 5) (v' : Vertex 4),
          Cube.weight (Fin.insertNth i' true v' : Vertex 5) = Cube.weight v' + 1) m' v
        omega
      rw [dite_eq_left hlt, dite_eq_left hlt, oneStepBg5_xShift0_eq R x 1 ⟨_, hlt⟩ hne0]
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      by_cases heq4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) = 4
      · rw [ite_eq_left heq4, ite_eq_left heq4]
        exact ((coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van one_ne_zero hu0 _).1 1 (by omega)).symm
      · rw [ite_eq_right heq4, ite_eq_right heq4]
  simp only [map_sub, hagree]

/-- **Support-free packaging of the hypotheses of `polePath_eval_pair_r2`.** For a
`DoublePoleVanishData` polynomial `Q` with `2 ≤ globalMinOrderBT (dpvCandR h)` (in particular
`= 2`), with `R := complementPoly Q`: the `x`-independent hypotheses hold, and there is a nonzero
polynomial `F` in `x` such that every `x` with `eval x F ≠ 0` satisfies all `x`-dependent ones.
No `W3SuppEq` hypothesis is used. -/
theorem dpv_polePath_hyps_generic [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) :
    IsMultiAffine (complementPoly Q) ∧ Consistent5 (polyFn (complementPoly Q)) ∧
      allDegDisc (complementPoly Q) = 0 ∧ wronskian0 (complementPoly Q) = 0 ∧
      clearedA1 (complementPoly Q) = 0 ∧ clearedB1 (complementPoly Q) = 0 ∧
      ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
        eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0 ∧
        eval x (allDegA (complementPoly Q)) ≠ 0 ∧
        (∀ v : Vertex 4, eval (poleW0 (complementPoly Q) x) (pderiv v (complementPoly Q)) = 0) ∧
        (∀ n < 2, homogPartBT n
          (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q))) = 0) ∧
        (∀ (η' : Vertex 5 → K) (m' : Fin 5),
          (fun v ↦ PowerSeries.coeff 1 (infUpSer (complementPoly Q) x (etaSer η') m' 0 v -
            PowerSeries.C (oneStepProfY (complementPoly Q) x 0 v))) =
          tauUp (complementPoly Q) (layB (x 0) (x 1) (x 2) (x 3)) η' m') := by
  classical
  set R := complementPoly Q
  have hCR : AllDegCandidate R := dpvCandR h
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hren_ne : rename Fin.succ (allDegAlpha R) ≠ 0 := fun h0 ↦
    hαR (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  refine ⟨hCR.multiAffine, hCR.consistent, allDegDisc_rev_aw3 h.hΔ, h.hW0R, h.hA1R, h.hB1R,
    rename Fin.succ (allDegAlpha R) * allDegA R, mul_ne_zero hren_ne (dpv_allDegA_ne_zero h),
    fun x hx ↦ ?_⟩
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmx, mul_ne_zero_iff] at hx
  obtain ⟨hαx, hAx⟩ := hx
  refine ⟨hαx, hAx, eval_poleW0_pderiv_eq_zero_of_revN1_r2 h.hQ h.hΔ hr2 hαx,
    fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCR (by omega) (midTriple x),
    dpv_infUpSer_coeff_one_eq_tauUp h hr2 hαx hAx⟩

/-- **Support-free `polePath_eval_pair_r2` for a `DoublePoleVanishData` polynomial.** For `Q` with
`2 ≤ globalMinOrderBT (dpvCandR h)` (in particular `= 2`) and `R := complementPoly Q`, there is a
nonzero polynomial `F` such that for every `x` with `eval x F ≠ 0`, every shift `c`, all orders
`k, a_ord` below which the shifted `topAt c R` and `pderiv top4V R` vanish, all faces `i j`, all
`η`, and every `t` off the five poles, the `r = 2` pole-path evaluation identity holds. No
`W3SuppEq` hypothesis is used. -/
theorem dpv_polePath_eval_pair_r2_generic [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0 ∧
      ∀ (c : K) (k a_ord : ℕ),
        (∀ n < k, homogPartBT n
          (shiftPolyBT (oneStepProfY (complementPoly Q) x 0) (topAt c (complementPoly Q))) = 0) →
        (∀ n < a_ord, homogPartBT n (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q))) = 0) →
        ∀ (i j : Fin 5) (η : Vertex 5 → K) (t : K),
          (∀ m : Fin 5, eval (midTriple x) (allDegAlpha (complementPoly Q)) * t +
            poleCForm (complementPoly Q) (xShift0 (complementPoly Q) x 0) m η ≠ 0) →
          let R := complementPoly Q
          let α := eval (midTriple x) (allDegAlpha R)
          let x_pole := xShift0 R x 0
          let U := oneStepProfY R x 0
          let b := layB (x 0) (x 1) (x 2) (x 3)
          let Dr := homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
          let H := homogPartBT k (shiftPolyBT U (topAt c R))
          let L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))
          let v_t (m' : Fin 5) : Vertex 4 → K := fun v ↦
            tauUp R b η m' v +
              if Cube.weight v = 3 then
                -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
                  (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))
              else 0
          eval (v_t i) H * eval (v_t j) L = eval (v_t j) H * eval (v_t i) L := by
  obtain ⟨hMAR, hcons, hΔR, hW0R, hA1R, hB1R, F, hF, hFx⟩ := dpv_polePath_hyps_generic h hr2
  refine ⟨F, hF, fun x hx ↦ ?_⟩
  obtain ⟨hαx, hAx, hvanQ_pole, hDr_van, hinf_tau⟩ := hFx x hx
  exact ⟨hαx, fun c k a_ord hk_lt ha_lt i j η t ht_good ↦
    polePath_eval_pair_r2 hMAR hcons hΔR hαx hAx hW0R hA1R hB1R hvanQ_pole hDr_van
      hk_lt ha_lt hinf_tau i j η t ht_good⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
