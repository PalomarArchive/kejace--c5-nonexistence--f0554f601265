/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2ThetaBridge
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingCover
public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly

/-!
# Theorem C on the `Sing` side at `r = 2` (objectives LO-S1 .. LO-S4, LO-S6)

`World2S2FlatBotRevS2Ge2R2X0Cascade.false_of_fourFaceRatio` (Theorem C'') is stated for an abstract
multiaffine Consistent5 `R` at one base point `x`, given the hypotheses of the `r = 2` pole path.
The DPV side applies it to `R = complementPoly Q`. This file applies it to `R = Q` for a `SingData`
polynomial `Q` (`scripts/cas/o1-r2-sing/results/summary.md` section 1, `LEAN-OBJECTIVES.md`).

## Main results

* LO-S1, LO-S2 (`sing_polePath_hyps_generic`): for `SingData Q` every hypothesis of
  `polePath_eval_pair_r2` with `R := Q` holds, the `x`-dependent ones off the zero set of one nonzero
  polynomial. `2 ≤ r` is automatic for `SingData` (`two_le_globalMinOrderBT_of_sing`).
  The first-order identity `hinf_tau` is `sing_infUpSer_coeff_one_eq_tauUp`. No hypothesis fails and
  no extra `Sing` data is needed.
* LO-S3 (`sing_polePathVt_eq_thetaFace`): the pole-path faces of `Q` are the Theta face maps of
  `thetaDataOf Q x` (same extraction formulas as for DPV). The weight-3 slot identity
  `sing_tauUp_lagW3_eq_theta` needs neither `W₁` vanishing nor `hvanQ`: the `W₁` terms of `ζ`
  appear on both sides.
* LO-S4: `FaceDom R x j` ((D1) for any face `j`), `false_of_fourFaceRatio_faceDom` (Theorem C''
  with (D1) for any face `j ∈ {1,..,4}`), and `faceDom_of_ne_zero` (the face-`j` version of
  `faceOneDom_of_ne_zero`, by `dense_chain`).
  For `SingData`, (D1) for face `1` holds at generic `x` when `r = 2` and `clearedGradX Q (lagW3 1) ≠ 0`
  (`exists_generic_faceOneDom_of_sing`), and (D1) for face `4` when `r = 2` and
  `clearedGradX Q (lagW3 3) ≠ 0` (`exists_generic_faceFourDom_of_sing`).
* LO-S6: `false_of_singR2_cell12_fourFaceRatio`, `false_of_singR2_cell12_thetaFourFaceRatio`
  (cell `{1,2}` at `r = 2` modulo P2' only), and `o1SingCell12_of_open`: `O1SingCell12 K` from two
  explicit open Props, `O1SingCell12R2P2 K` (P2' at `r = 2`) and `O1SingCell12RGe3 K` (`r ≥ 3`).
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

/-! ### LO-S1, LO-S2: the pole-path hypotheses for `R = Q` -/

/-- The `AllDegCandidate` of a `SingData` polynomial. -/
theorem singCand [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) :
    AllDegCandidate Q :=
  (allDegCandidate_of_isBHCCPoly h.hQ).1

/-- `allDegA Q ≠ 0` for a `SingData` polynomial. -/
theorem sing_allDegA_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) :
    allDegA Q ≠ 0 := by
  intro h0
  have hev (x' : Fin 4 → K) : eval (midTriple x') (allDegAlpha Q) * x' 0 +
      eval (midTriple x') (allDegGamma Q) = 0 := by
    have hx' := congrArg (MvPolynomial.eval x') h0
    unfold allDegA at hx'
    have hmx : x' ∘ Fin.succ = midTriple x' := by funext i; fin_cases i <;> rfl
    simpa [eval_rename, hmx] using hx'
  obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr h.hα
  have h1 := hev ![1, m 0, m 1, m 2]
  have h2 := hev ![0, m 0, m 1, m 2]
  have hmid1 : midTriple ![1, m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
  have hmid2 : midTriple ![0, m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
  rw [hmid1] at h1; rw [hmid2] at h2
  simp only [Matrix.cons_val_zero] at h1 h2
  exact hm (by linear_combination h1 - h2)

/-- **LO-S1.** For `SingData Q`, every first derivative of `Q` vanishes at the lower pole point
`P₀ = poleW0 Q x` (`α(x) ≠ 0`). This is `eval_poleW0_pderiv_eq_zero_of_sing`. -/
theorem sing_eval_poleW0_pderiv_eq_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (v : Vertex 4) :
    eval (poleW0 Q x) (pderiv v Q) = 0 :=
  eval_poleW0_pderiv_eq_zero_of_sing h.hQ h.hΔ h.hW0 h.hW0R h.hSing hαx v

/-- `2 ≤ r` for `SingData`. -/
theorem sing_two_le_r [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) : 2 ≤ globalMinOrderBT (singCand h) :=
  two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing

/-- For `SingData`: `-∂_b∂_v Q(P₀) / α = -∂_v Q(X) / A(x)` (`X` the split profile). -/
theorem sing_L0_eq [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (v : Vertex 4) :
    -eval (poleW0 Q x) (pderiv bot4V (pderiv v Q)) / eval (midTriple x) (allDegAlpha Q) =
      -eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q) := by
  have hMA : IsMultiAffine Q := (singCand h).multiAffine
  set t₀ := x 0 + eval (midTriple x) (allDegGamma Q) / eval (midTriple x) (allDegAlpha Q)
  have hxs : x = xShift0 Q x t₀ := by funext i; fin_cases i <;> simp [xShift0, t₀]
  have ht₀ : t₀ ≠ 0 := fun h0 ↦ hAx (by rw [hxs, eval_allDegA_xShift0 Q hαx t₀, h0, mul_zero])
  have hAt : eval x (allDegA Q) = eval (midTriple x) (allDegAlpha Q) * t₀ := by
    conv_lhs => rw [hxs]; exact eval_allDegA_xShift0 Q hαx t₀
  have hsp' : eval (splitProfX Q x) (pderiv v Q) =
      t₀ * eval (poleW0 Q x) (pderiv bot4V (pderiv v Q)) := by
    have hlin := eval_update_of_degreeOf_le_one
      ((pderiv_degreeOf_le_bt v bot4V Q).trans (hMA bot4V)) (poleW0 Q x) (poleW0 Q x bot4V + t₀)
    have hlin0 := eval_update_of_degreeOf_le_one
      ((pderiv_degreeOf_le_bt v bot4V Q).trans (hMA bot4V)) (poleW0 Q x) (poleW0 Q x bot4V)
    have h1 : splitProfX Q x = update (poleW0 Q x) bot4V (poleW0 Q x bot4V + t₀) := by
      conv_lhs => rw [hxs]; exact splitProfX_xShift0 Q x t₀
    rw [← h1] at hlin; rw [update_eq_self, sing_eval_poleW0_pderiv_eq_zero h hαx v] at hlin0
    linear_combination hlin - hlin0
  rw [hAt, hsp']; field_simp [hαx, ht₀]

/-- **LO-S2: `hinf_tau` for `SingData`.** At any `x` with `α(x) ≠ 0`, `A(x) ≠ 0`, the first-order
coefficient of `infUpSer Q` is `tauUp Q`. The proof is that of `dpv_infUpSer_coeff_one_eq_tauUp`
with `R := Q`: the weight-3 identity is `tauUp_layB_lagW3_eq_sum_splitProfX` (no `W₁` vanishing is
needed), and the agreement of `infUpSer` with `genUpSer` at order `1` is
`coeff_genLowerZ_xShift0_le_r` with `2 ≤ r`. -/
theorem sing_infUpSer_coeff_one_eq_tauUp [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    (η' : Vertex 5 → K) (m' : Fin 5) :
    (fun v ↦ PowerSeries.coeff 1 (infUpSer Q x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY Q x 0 v))) =
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η' m' := by
  classical
  have hCQ : AllDegCandidate Q := singCand h
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hr2 := sing_two_le_r h
  set U : Vertex 4 → K := oneStepProfY Q x 0
  have hDr_van : ∀ n < globalMinOrderBT hCQ,
      homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) = 0 :=
    fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCQ hn (midTriple x)
  have hth1 (m : Fin 5) : theta1 Q (xShift0 Q x 1) η' m =
      ∑ v : Vertex 4, if v = top4V then 0 else
        (-eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q)) *
          η' (Fin.insertNth m false v) := by
    rw [theta1_xShift0 hMA h.hΔ hαx one_ne_zero η' m]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v = top4V
    · simp [hv]
    · rw [ite_eq_right hv, ite_eq_right hv, sing_eval_poleW0_pderiv_eq_zero h hαx v,
        neg_zero, zero_div, mul_zero, add_zero, sing_L0_eq h hαx hAx v]
  have hgen1 : (fun v ↦ PowerSeries.coeff 1
      (genUpSer Q (xShift0 Q x 1) (etaSer η') m' 0 v - PowerSeries.C (U v))) =
        tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η' m' := by
    funext v; rw [coeff_one_genUpSer_sub]; unfold PoleJetGood.mt
    by_cases hvt : v = top4V
    · subst hvt; rw [ite_eq_left (show top4V = PoleJetGood.top4 from rfl), tauUp_top]
    · rw [ite_eq_right (show v ≠ PoleJetGood.top4 from hvt)]
      by_cases hv3 : Cube.weight v = 3
      · obtain ⟨q, rfl⟩ :=
          (by decide : ∀ v' : Vertex 4, Cube.weight v' = 3 → ∃ q : Fin 4, v' = lagW3 q) v hv3
        have hidx : PoleJetGood.lagIdx (lagW3 q) = q :=
          (by decide : ∀ q' : Fin 4, PoleJetGood.lagIdx (lagW3 q') = q') q
        rw [ite_eq_left hv3, hidx]; dsimp only
        rw [hth1, tauUp_layB_lagW3_eq_sum_splitProfX hMA h.hΔ hαx hAx]
      · have hlt4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4 :=
          (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), v' ≠ top4V → Cube.weight v' ≠ 3 →
            Cube.weight (Fin.insertNth i' true v' : Vertex 5) < 4) m' v hvt hv3
        rw [ite_eq_right hv3]; unfold tauUp; rw [ite_eq_left hlt4]; rfl
  rw [← hgen1]; funext v
  have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η' M) = 0 := fun M ↦ by simp [etaSer]
  have hagree : PowerSeries.coeff 1 (infUpSer Q x (etaSer η') m' 0 v) =
      PowerSeries.coeff 1 (genUpSer Q (xShift0 Q x 1) (etaSer η') m' 0 v) := by
    unfold infUpSer genUpSer
    by_cases hlt : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4
    · have hne0 : Cube.weight (Fin.insertNth m' true v : Vertex 5) ≠ 0 := by
        have := (by decide : ∀ (i' : Fin 5) (v' : Vertex 4),
          Cube.weight (Fin.insertNth i' true v' : Vertex 5) = Cube.weight v' + 1) m' v
        omega
      rw [dite_eq_left hlt, dite_eq_left hlt, oneStepBg5_xShift0_eq Q x 1 ⟨_, hlt⟩ hne0]
    · rw [dite_eq_right hlt, dite_eq_right hlt]
      by_cases heq4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) = 4
      · rw [ite_eq_left heq4, ite_eq_left heq4]
        exact ((coeff_genLowerZ_xShift0_le_r hMA hαx hDr_van one_ne_zero hu0 _).1 1
          (by omega)).symm
      · rw [ite_eq_right heq4, ite_eq_right heq4]
  simp only [map_sub, hagree]

/-- The genericity polynomial `α(x) A(x)` of a `SingData` polynomial. -/
def singGenPoly (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  rename Fin.succ (allDegAlpha Q) * allDegA Q

theorem singGenPoly_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) :
    singGenPoly Q ≠ 0 := by
  have hren_ne : rename Fin.succ (allDegAlpha Q) ≠ 0 := fun h0 ↦
    h.hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  exact mul_ne_zero hren_ne (sing_allDegA_ne_zero h)

theorem eval_singGenPoly_ne_zero {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hx : eval x (singGenPoly Q) ≠ 0) :
    eval (midTriple x) (allDegAlpha Q) ≠ 0 ∧ eval x (allDegA Q) ≠ 0 := by
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [singGenPoly, map_mul, eval_rename, hmx, mul_ne_zero_iff] at hx
  exact hx

/-- **LO-S1 + LO-S2: the hypotheses of `polePath_eval_pair_r2` for `R := Q`.** For `SingData Q`:
the `x`-independent hypotheses hold, `2 ≤ r`, and every `x` off the zero set of the nonzero
polynomial `singGenPoly Q` satisfies all `x`-dependent ones (including `hinf_tau`). -/
theorem sing_polePath_hyps_generic [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) :
    IsMultiAffine Q ∧ Consistent5 (polyFn Q) ∧ allDegDisc Q = 0 ∧ wronskian0 Q = 0 ∧
      clearedA1 Q = 0 ∧ clearedB1 Q = 0 ∧ 2 ≤ globalMinOrderBT (singCand h) ∧
      ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
        eval (midTriple x) (allDegAlpha Q) ≠ 0 ∧
        eval x (allDegA Q) ≠ 0 ∧
        (∀ v : Vertex 4, eval (poleW0 Q x) (pderiv v Q) = 0) ∧
        (∀ n < 2, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) = 0) ∧
        (∀ (η' : Vertex 5 → K) (m' : Fin 5),
          (fun v ↦ PowerSeries.coeff 1 (infUpSer Q x (etaSer η') m' 0 v -
            PowerSeries.C (oneStepProfY Q x 0 v))) =
          tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η' m') := by
  have hC := singCand h
  refine ⟨hC.multiAffine, hC.consistent, h.hΔ, h.hW0, h.hA1, h.hB1, sing_two_le_r h,
    singGenPoly Q, singGenPoly_ne_zero h, fun x hx ↦ ?_⟩
  obtain ⟨hαx, hAx⟩ := eval_singGenPoly_ne_zero hx
  exact ⟨hαx, hAx, sing_eval_poleW0_pderiv_eq_zero h hαx,
    fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hC
      (lt_of_lt_of_le hn (sing_two_le_r h)) (midTriple x),
    sing_infUpSer_coeff_one_eq_tauUp h hαx hAx⟩

/-- **`polePath_eval_pair_r2` for `R := Q`, `SingData`, at generic `x`.** -/
theorem sing_polePath_eval_pair_r2_generic [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      eval (midTriple x) (allDegAlpha Q) ≠ 0 ∧
      ∀ (c : K) (k a_ord : ℕ),
        (∀ n < k, homogPartBT n (shiftPolyBT (oneStepProfY Q x 0) (topAt c Q)) = 0) →
        (∀ n < a_ord, homogPartBT n (shiftPolyBT (oneStepProfY Q x 0) (pderiv top4V Q)) = 0) →
        ∀ (i j : Fin 5) (η : Vertex 5 → K) (t : K),
          (∀ m : Fin 5, eval (midTriple x) (allDegAlpha Q) * t +
            poleCForm Q (xShift0 Q x 0) m η ≠ 0) →
          let α := eval (midTriple x) (allDegAlpha Q)
          let x_pole := xShift0 Q x 0
          let U := oneStepProfY Q x 0
          let b := layB (x 0) (x 1) (x 2) (x 3)
          let Dr := homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
          let H := homogPartBT k (shiftPolyBT U (topAt c Q))
          let L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q))
          let v_t (m' : Fin 5) : Vertex 4 → K := fun v ↦
            tauUp Q b η m' v +
              if Cube.weight v = 3 then
                -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
                  (α * (α * t + poleCForm Q x_pole (missCoord (Fin.insertNth m' true v)) η)))
              else 0
          eval (v_t i) H * eval (v_t j) L = eval (v_t j) H * eval (v_t i) L := by
  obtain ⟨hMA, hcons, hΔ, hW0, hA1, hB1, -, F, hF, hFx⟩ := sing_polePath_hyps_generic h
  refine ⟨F, hF, fun x hx ↦ ?_⟩
  obtain ⟨hαx, hAx, hvanQ_pole, hDr_van, hinf_tau⟩ := hFx x hx
  exact ⟨hαx, fun c k a_ord hk_lt ha_lt i j η t ht_good ↦
    polePath_eval_pair_r2 hMA hcons hΔ hαx hAx hW0 hA1 hB1 hvanQ_pole hDr_van
      hk_lt ha_lt hinf_tau i j η t ht_good⟩

/-! ### LO-S3: the Sing Theta bridge -/

/-- For `SingData`: `-ζ v / α = -∂_v Q(X) / A(x)`. -/
theorem sing_thetaDataOf_zeta_div [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (v : Vertex 4) :
    -(thetaDataOf Q x).ζ v / eval (midTriple x) (allDegAlpha Q) =
      -eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q) := by
  change -eval (poleW0 Q x) (pderiv v (pderiv bot4V Q)) / _ = _
  rw [pderiv_comm_bt v bot4V Q]
  exact sing_L0_eq h hαx hAx v

/-- **The first-order displacement at a weight-3 slot is `−ℓζ(z_s)/α`** (Sing). -/
theorem sing_tauUp_lagW3_eq_theta [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4) :
    tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
      -linFormT (thetaDataOf Q x).ζ (midDir η (i.succAbove q)) /
        eval (midTriple x) (allDegAlpha Q) := by
  have hMA : IsMultiAffine Q := (singCand h).multiAffine
  rw [tauUp_layB_lagW3_eq_sum_splitProfX hMA h.hΔ hαx hAx η i q]
  unfold linFormT
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases ht : v = top4V
  · subst ht; simp [midDir]
  · rw [ite_eq_right ht, ← sing_thetaDataOf_zeta_div h hαx hAx v]
    by_cases hb : v = bot4V
    · subst hb; simp [midDir, thetaDataOf_zeta_bot hMA]
    · simp only [midDir, hb, ht, or_self, ite_false]
      ring

/-- **LO-S3: the Sing Theta bridge.** For `SingData Q`, at every `x` with `α(x) ≠ 0` and
`A(x) ≠ 0` and every good `(η, t)`, the pole-path face `polePathVt Q x η t i` is the Theta face map
of `thetaDataOf Q x` (`α = ∂_b∂_t Q(P₀)`, `π v = ∂_v∂_t Q(P₀)`, `ζ v = ∂_v∂_b Q(P₀)`, `R₂` the
degree-2 part of `Q` at `P₀`). -/
theorem sing_polePathVt_eq_thetaFace [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (η : Vertex 5 → K) (t : K)
    (hgood : PolePathGood Q x η t) (i : Fin 5) :
    polePathVt Q x η t i = (thetaDataOf Q x).face η t i := by
  have hMA : IsMultiAffine Q := (singCand h).multiAffine
  have hR0 : eval (poleW0 Q x) Q = 0 := by
    have hα' : eval (midTriple (xShift0 Q x 0)) (allDegAlpha Q) ≠ 0 := by
      rwa [midTriple_xShift0]
    exact eval_splitProfX_eq_zero hMA h.hΔ hα'
  have hgrad : ∀ v, eval (poleW0 Q x) (pderiv v Q) = 0 := sing_eval_poleW0_pderiv_eq_zero h hαx
  have hαJ := thetaDataOf_alpha hMA x
  funext v
  unfold polePathVt ThetaData.face
  by_cases hv3 : Cube.weight v = 3
  · obtain ⟨q, rfl⟩ :=
      (by decide : ∀ v' : Vertex 4, Cube.weight v' = 3 → ∃ q : Fin 4, v' = lagW3 q) v hv3
    rw [ite_eq_left hv3, ite_eq_left hv3, missCoord_insertNth_lagW3,
      sing_tauUp_lagW3_eq_theta h hαx hAx, eval_lowEta_Dr_eq_midDir hMA,
      eval_Dr_eq_theta hMA x hR0 hgrad, poleCForm_eq_theta hMA]
    have hw : (thetaDataOf Q x).w η t (i.succAbove q) ≠ 0 :=
      (polePathGood_iff_theta hMA x η t).mp hgood _
    unfold ThetaData.theta
    unfold ThetaData.w at hw ⊢
    rw [← hαJ] at hαx ⊢
    field_simp
    ring
  · rw [ite_eq_right hv3, ite_eq_right hv3, add_zero]
    by_cases ht : v = top4V
    · subst ht; rw [ite_eq_left rfl, tauUp_top]
    · rw [ite_eq_right ht]
      have hlt4 : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 :=
        (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), v' ≠ top4V → Cube.weight v' ≠ 3 →
          Cube.weight (Fin.insertNth i' true v' : Vertex 5) < 4) i v ht hv3
      unfold tauUp
      rw [ite_eq_left hlt4]

/-- **`FourFaceRatio` of `Q` is a statement about the Theta model** (Sing). -/
theorem sing_fourFaceRatio_iff_theta [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    (L : MvPolynomial (Vertex 4) K) (a : ℕ) :
    FourFaceRatio Q x L a ↔ (thetaDataOf Q x).FourFaceRatio L a := by
  have hMA := (singCand h).multiAffine
  have hbr := sing_polePathVt_eq_thetaFace h hαx hAx
  constructor
  · intro hF k N hk hN hH hpair
    refine hF k N hk hN hH fun i j hi hj η t hg ↦ ?_
    rw [hbr η t hg i, hbr η t hg j]
    exact hpair i j hi hj η t ((polePathGood_iff_theta hMA x η t).mp hg)
  · intro hF k N hk hN hH hpair
    refine hF k N hk hN hH fun i j hi hj η t hg ↦ ?_
    have hg' := (polePathGood_iff_theta hMA x η t).mpr hg
    rw [← hbr η t hg' i, ← hbr η t hg' j]
    exact hpair i j hi hj η t hg'

/-- The Sing bridge at generic `x`. -/
theorem exists_generic_sing_polePathVt_eq_thetaFace [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      eval (midTriple x) (allDegAlpha Q) ≠ 0 ∧ eval x (allDegA Q) ≠ 0 ∧
      (∀ η t, PolePathGood Q x η t ↔ (thetaDataOf Q x).Good η t) ∧
      ∀ η t, PolePathGood Q x η t → ∀ i,
        polePathVt Q x η t i = (thetaDataOf Q x).face η t i := by
  refine ⟨singGenPoly Q, singGenPoly_ne_zero h, fun x hx ↦ ?_⟩
  obtain ⟨hαx, hAx⟩ := eval_singGenPoly_ne_zero hx
  exact ⟨hαx, hAx, fun η t ↦ polePathGood_iff_theta (singCand h).multiAffine x η t,
    fun η t hg i ↦ sing_polePathVt_eq_thetaFace h hαx hAx η t hg i⟩

/-- `ζ` of a `SingData` polynomial at a weight-3 slot: `ζ_{l_q} ≠ 0 ⟺ G_{l_q}(x) ≠ 0`. More
generally `ζ_v ≠ 0 ⟺ clearedGradX Q v (x) ≠ 0` for every `v`. -/
theorem sing_thetaDataOf_zeta_ne_zero_iff [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0) (v : Vertex 4) :
    (thetaDataOf Q x).ζ v ≠ 0 ↔ eval x (clearedGradX Q v) ≠ 0 := by
  have h1 := sing_thetaDataOf_zeta_div h hαx hAx v
  rw [eval_clearedGradX _ _ x hαx, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ hαx)]
  constructor
  · intro hz hs
    rw [hs, neg_zero, zero_div, neg_div, neg_eq_zero, div_eq_zero_iff] at h1
    exact hz (h1.resolve_right hαx)
  · intro hs hz
    rw [hz, neg_zero, zero_div, eq_comm, neg_div, neg_eq_zero, div_eq_zero_iff] at h1
    exact hs (h1.resolve_right hAx)


/-! ### LO-S4: (D1) for any face `j`, and Theorem C'' with it -/

/-- **(D1) for face `j`** at `x`: the first-order upper profile `F_j = polePathVt R x η t j` is
dominant on its `15` non-top coordinates. `FaceDom R x 1` is `FaceOneDom R x`. -/
def FaceDom (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (j : Fin 5) : Prop :=
  ∀ P ∈ supported K nonTop4,
    (∀ (η : Vertex 5 → K) (t : K), PolePathGood R x η t → eval (polePathVt R x η t j) P = 0) →
      P = 0

theorem faceDom_one_iff (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    FaceDom R x 1 ↔ FaceOneDom R x := Iff.rfl

theorem exists_good_of_faceDom {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {j : Fin 5}
    (hdom : FaceDom R x j) : ∃ (η : Vertex 5 → K) (t : K), PolePathGood R x η t := by
  by_contra hno
  push Not at hno
  have h := hdom 1 (Subalgebra.one_mem _) fun η t ht ↦ absurd ht (hno η t)
  exact one_ne_zero h

theorem weight_insertNth_lagW3_eq_four : ∀ (j : Fin 5) (k : Fin 4),
    Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) j true (lagW3 k) : Vertex 5) = 4 := by
  decide

theorem weight_insertNth_false_l0V_lt : ∀ m : Fin 5,
    Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) m false l0V : Vertex 5) < 4 := by
  decide

theorem lagW3_ne_top4V_sb : ∀ k : Fin 4, lagW3 k ≠ top4V := by decide

/-- The slot `lagW3 k` of face `j` is minus the first-order coefficient of the lower top of the
lower face `j.succAbove k`. -/
theorem polePathVt_lagW3_eq_lowTop (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (η : Vertex 5 → K) (t : K) (j : Fin 5) (k : Fin 4)
    (h1 : (fun v ↦ PowerSeries.coeff 1 (ppSer R x η t j v)) = polePathVt R x η t j) :
    polePathVt R x η t j (lagW3 k) =
      -PowerSeries.coeff 1
        (lowQB R x η t (j.succAbove k) * (lowQA R x η t (j.succAbove k))⁻¹) := by
  rw [← h1]
  have hw := weight_insertNth_lagW3_eq_four j k
  have hm := missCoord_insertNth_lagW3 j k
  simp only [ppSer, poleUpSer, hw, hm, lt_irrefl, dite_false, ite_true, map_sub, neg_mul,
    map_neg, PowerSeries.coeff_C]
  simp

/-- A slot of face `j` seen directly is the corresponding `η` coordinate. -/
theorem polePathVt_eq_eta_of_faceEmb (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (η : Vertex 5 → K) (t : K) (j : Fin 5) {u : Vertex 4} {S : Vertex 5}
    (hS : faceEmb j u = S) (hw : Cube.weight S < 4) : polePathVt R x η t j u = η S := by
  rw [polePathVt_eq_polePathPt5, hS]
  unfold polePathPt5
  have h4 : Cube.weight S ≠ 4 := by omega
  rw [ite_eq_left hw, ite_eq_right h4, add_zero]

/-- **The slot ratio on face `j`.** Under a Möbius shape with `Φ ≠ 0`, the slot `lagW3 k` of face
`j` (the lower top of lower face `s = j.succAbove k`) is `(q r - p s) / Φ²` times the slot `u` of
face `j` holding `η_{ins(s, false, l0)}` (the lower `l0` slot of face `s`). -/
theorem slot_ratio_face [Infinite K] {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hcons : Consistent5 (polyFn R)) (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hDr_van : ∀ n < 2, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    {c p q r s : K}
    (hshape : shiftPolyBT (oneStepProfY R x 0) (topAt c R) * (C p + C q * X l0V) =
      shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R) * (C r + C s * X l0V))
    (hΦ : p + q * (poleZ (xShift0 R x 0) l0V - oneStepProfY R x 0 l0V) ≠ 0)
    (j : Fin 5) (k : Fin 4) {u : Vertex 4}
    (hu : faceEmb j u = Fin.insertNth (j.succAbove k) false l0V)
    {η : Vertex 5 → K} {t : K} (ht : PolePathGood R x η t) :
    polePathVt R x η t j (lagW3 k) =
      (q * r - p * s) / (p + q * (poleZ (xShift0 R x 0) l0V - oneStepProfY R x 0 l0V)) ^ 2 *
        polePathVt R x η t j u := by
  obtain ⟨-, h1, -⟩ := ppSer_facts hMAR hcons hΔR hαx hAx hDr_van hinf_tau c j j η t ht
  obtain ⟨hc0, hc1⟩ := ps_mobius_coeff (lower_mobius hMAR hΔR hαx hshape ht (j.succAbove k))
  rw [polePathVt_lagW3_eq_lowTop R x η t j k (h1 j),
    polePathVt_eq_eta_of_faceEmb R x η t j hu (weight_insertNth_false_l0V_lt _)]
  set Φ := p + q * (poleZ (xShift0 R x 0) l0V - oneStepProfY R x 0 l0V)
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hΦ)]
  linear_combination (-Φ) * hc1 + q * η (Fin.insertNth (j.succAbove k) false l0V) * hc0

/-- **A slot ratio contradicts (D1) for face `j`.** -/
theorem false_of_slot_ratio_face {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} {j : Fin 5}
    (hdom : FaceDom R x j) {v w : Vertex 4} (hv : v ≠ top4V) (hw : w ≠ top4V) (hvw : w ≠ v)
    (lam : K)
    (h : ∀ (η : Vertex 5 → K) (t : K), PolePathGood R x η t →
      polePathVt R x η t j v = lam * polePathVt R x η t j w) : False := by
  classical
  have hmem : (X v - C lam * X w : MvPolynomial (Vertex 4) K) ∈ supported K nonTop4 :=
    Subalgebra.sub_mem _ (X_mem_supported.mpr hv)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ lam) (X_mem_supported.mpr hw))
  have hP := hdom _ hmem fun η t ht ↦ by
    simp only [map_sub, map_mul, eval_X, eval_C]
    rw [h η t ht, sub_self]
  have hc := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff (Finsupp.single v 1)) hP
  have hne : Finsupp.single w 1 ≠ Finsupp.single v 1 := by
    intro h'
    exact hvw (Finsupp.single_left_injective (one_ne_zero (α := ℕ)) h')
  simp only [MvPolynomial.coeff_sub, coeff_C_mul, coeff_X', ite_eq_left rfl, ite_eq_right hne] at hc
  simp at hc

/-- On every face `j ≠ 0` there are a weight-3 slot `lagW3 k` and a slot `u` (distinct, non-top)
with `u` holding the lower `l0` slot of the lower face `j.succAbove k`. -/
theorem exists_face_slots : ∀ j : Fin 5, j ≠ 0 → ∃ k : Fin 4, ∃ u : Vertex 4,
    faceEmb j u = Fin.insertNth (j.succAbove k) false l0V ∧ u ≠ top4V ∧ u ≠ lagW3 k := by
  decide

/-- **Every Möbius shape contradicts (D1) for any face `j ∈ {1,..,4}`** (generalizes
`false_of_mobius`, which is face `1`). -/
theorem false_of_mobius_face [Infinite K] {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hcons : Consistent5 (polyFn R)) (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hDr_van : ∀ n < 2, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    {j : Fin 5} (hj : j ≠ 0) (hdom : FaceDom R x j) {c p q r s : K} (hpq : p ≠ 0 ∨ q ≠ 0)
    (hshape : shiftPolyBT (oneStepProfY R x 0) (topAt c R) * (C p + C q * X l0V) =
      shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R) * (C r + C s * X l0V)) : False := by
  obtain ⟨k, u, hu, hut, huk⟩ := exists_face_slots j hj
  have hvt := lagW3_ne_top4V_sb k
  set d := poleZ (xShift0 R x 0) l0V - oneStepProfY R x 0 l0V with hd
  by_cases hΦ : p + q * d = 0
  · obtain ⟨η, t, ht⟩ := exists_good_of_faceDom hdom
    obtain ⟨hc0, -⟩ := ps_mobius_coeff (lower_mobius hMAR hΔR hαx hshape ht 0)
    rw [← hd, hΦ, mul_zero] at hc0
    have hq : q ≠ 0 := by
      rintro rfl
      rcases hpq with hp | hq
      · exact hp (by simpa using hΦ)
      · exact hq rfl
    have hXd : (X l0V - C d : MvPolynomial (Vertex 4) K) ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval (fun _ ↦ d + 1)) h0
      simp at this
    have hp : p = -(q * d) := by linear_combination hΦ
    have hr : r = -(s * d) := by linear_combination -hc0
    have hBA : C q * shiftPolyBT (oneStepProfY R x 0) (topAt c R) =
        C s * shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R) := by
      apply mul_left_cancel₀ hXd
      rw [hp, hr] at hshape
      simp only [map_neg, map_mul] at hshape
      linear_combination hshape
    have hshape' : shiftPolyBT (oneStepProfY R x 0) (topAt c R) * (C 1 + C 0 * X l0V) =
        shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R) * (C (s / q) + C 0 * X l0V) := by
      have hCq : C q * C q⁻¹ = (1 : MvPolynomial (Vertex 4) K) := by
        rw [← C_mul, mul_inv_cancel₀ hq, C_1]
      rw [div_eq_mul_inv, C_mul]
      simp only [map_zero, zero_mul, add_zero, C_1, mul_one]
      linear_combination C q⁻¹ * hBA - shiftPolyBT (oneStepProfY R x 0) (topAt c R) * hCq
    exact false_of_slot_ratio_face hdom hvt hut huk _ fun η t ht ↦
      slot_ratio_face hMAR hcons hΔR hαx hAx hDr_van hinf_tau hshape' (by simp) j k hu ht
  · exact false_of_slot_ratio_face hdom hvt hut huk _ fun η t ht ↦
      slot_ratio_face hMAR hcons hΔR hαx hAx hDr_van hinf_tau hshape hΦ j k hu ht

/-- **Theorem C'' with (D1) for any face `j ∈ {1,..,4}`** (generalizes `false_of_fourFaceRatio`,
which uses face `1`). -/
theorem false_of_fourFaceRatio_faceDom [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (hcons : Consistent5 (polyFn R)) (hΔR : allDegDisc R = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hDr_van : ∀ n < 2, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    (hA_ne : pderiv top4V R ≠ 0) {a : ℕ}
    (ha : IsLeadingOrderBT (oneStepProfY R x 0) (pderiv top4V R) a)
    (hratio : FourFaceRatio R x
      (homogPartBT a (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))) a)
    {j : Fin 5} (hj : j ≠ 0) (hdom : FaceDom R x j) : False := by
  obtain ⟨p, q, r, s, hpq, hshape⟩ :=
    exists_mobius_of_fourFaceRatio hMAR hcons hΔR hαx hAx hDr_van hinf_tau hA_ne ha hratio
  exact false_of_mobius_face hMAR hcons hΔR hαx hAx hDr_van hinf_tau hj hdom hpq hshape

/-- **Theorem C'' for `SingData`, `R := Q`.** A `SingData` polynomial does not exist if, at every
`x` off a nonzero polynomial, (D1) holds for some face `j ∈ {1,..,4}` and `FourFaceRatio` (P2')
holds for the leading form of `∂_top Q` at `U = oneStepProfY Q x 0`. (`2 ≤ r` is automatic.) -/
theorem false_of_sing_fourFaceRatio_faceDom [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (∃ j : Fin 5, j ≠ 0 ∧ FaceDom Q x j) ∧
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY Q x 0) (pderiv top4V Q) a →
        FourFaceRatio Q x (homogPartBT a (shiftPolyBT (oneStepProfY Q x 0) (pderiv top4V Q))) a) :
    False := by
  classical
  obtain ⟨F₁, hF₁, hF₁x⟩ := hgen
  obtain ⟨hMA, hcons, hΔ, -, -, -, -, F₂, hF₂, hF₂x⟩ := sing_polePath_hyps_generic h
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hF₁ hF₂)
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨⟨j, hj, hdom⟩, hratio⟩ := hF₁x x hx.1
  obtain ⟨hαx, hAx, -, hDr, hinf⟩ := hF₂x x hx.2
  have hA_ne := pderiv_top4V_ne_zero_of_fullSupport (singCand h).multiAffine
    (singCand h).fullSupport
  have hexA : ∃ n : ℕ, homogPartBT n (shiftPolyBT (oneStepProfY Q x 0) (pderiv top4V Q)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero _ hA_ne)
  have hL : IsLeadingOrderBT (oneStepProfY Q x 0) (pderiv top4V Q) (Nat.find hexA) :=
    ⟨Nat.find_spec hexA, fun n hn ↦ by by_contra hne; exact Nat.find_min hexA hn hne⟩
  exact false_of_fourFaceRatio_faceDom hMA hcons hΔ hαx hAx hDr hinf hA_ne hL (hratio _ hL) hj hdom

/-- The same with P2' stated for the Theta model `thetaDataOf Q x`. -/
theorem false_of_sing_thetaFourFaceRatio_faceDom [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (∃ j : Fin 5, j ≠ 0 ∧ FaceDom Q x j) ∧
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY Q x 0) (pderiv top4V Q) a →
        (thetaDataOf Q x).FourFaceRatio
          (homogPartBT a (shiftPolyBT (oneStepProfY Q x 0) (pderiv top4V Q))) a) :
    False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := hgen
  refine false_of_sing_fourFaceRatio_faceDom h
    ⟨F₁ * singGenPoly Q, mul_ne_zero hF₁ (singGenPoly_ne_zero h), fun x hx ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hαx, hAx⟩ := eval_singGenPoly_ne_zero hx.2
  obtain ⟨hdom, hratio⟩ := hF₁x x hx.1
  exact ⟨hdom, fun a ha ↦ (sing_fourFaceRatio_iff_theta h hαx hAx _ a).mpr (hratio a ha)⟩

/-! ### LO-S4: proving (D1) for face `j` by `dense_chain` -/

section FaceJ

open IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace

/-- The missing coordinate of the upper slot `v` of face `j`. -/
abbrev fjMiss (j : Fin 5) (v : Vertex 4) : Fin 5 := missCoord (Fin.insertNth j true v)

theorem weight_insertNth_lt_fj : ∀ (j : Fin 5) (v : Vertex 4), v ≠ top4V → Cube.weight v ≠ 3 →
    Cube.weight (Fin.insertNth j true v : Vertex 5) < 4 := by
  decide

theorem weight_insertNth_eq_fj : ∀ (j : Fin 5) (v : Vertex 4), Cube.weight v = 3 →
    Cube.weight (Fin.insertNth j true v : Vertex 5) = 4 := by
  decide

/-- The private source variable of the slot `v` of face `j` (as `foVar` for face `1`). -/
def fjVar (j : Fin 5) (v : Vertex 4) : PoleSrc :=
  if Cube.weight v = 3 then
    if fjMiss j v = 0 then none else some (Fin.insertNth j false v)
  else some (Fin.insertNth j true v)

/-- Compatibility of the private variable of `w` with the coordinate `v` of face `j`. -/
def fjCompat (j : Fin 5) (w v : Vertex 4) : Bool :=
  if Cube.weight v = 3 then
    match fjVar j w with
    | some S => S (fjMiss j v)
    | none => false
  else fjVar j w != some (Fin.insertNth j true v)

/-- The order `foOrd` of face `1` works for every face `j ≠ 0`. -/
theorem fjCompat_ord : ∀ j : Fin 5, j ≠ 0 → ∀ a b : Fin 15, a < b →
    fjCompat j (foOrd a) (foOrd b) = true := by
  decide

theorem fjVar_lagW3_zero : ∀ j : Fin 5, j ≠ 0 → fjVar j (lagW3 0) = none := by decide

theorem fjVar_lagW3 : ∀ (j : Fin 5) (k : Fin 4), k ≠ 0 →
    fjVar j (lagW3 k) = some (Fin.insertNth j false (lagW3 k)) := by
  decide

theorem fjMiss_lagW3_zero : ∀ j : Fin 5, j ≠ 0 → fjMiss j (lagW3 0) = 0 := by decide

theorem polePathVt_free_fj (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K)
    (t : K) (j : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) (h3 : Cube.weight v ≠ 3) :
    polePathVt R x η t j v = η (Fin.insertNth j true v) := by
  unfold polePathVt tauUp
  rw [ite_eq_left (weight_insertNth_lt_fj j v hv h3), ite_eq_right h3, add_zero]

theorem polePathVt_wt3_fj (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K)
    (t : K) (j : Fin 5) {v : Vertex 4} (h3 : Cube.weight v = 3) :
    polePathVt R x η t j v = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η j v -
      eval (lowEta η (fjMiss j v)) (drForm R x) /
        (eval (midTriple x) (allDegAlpha R) * (eval (midTriple x) (allDegAlpha R) * t +
          poleCForm R (xShift0 R x 0) (fjMiss j v) η)) := by
  unfold polePathVt
  rw [ite_eq_left h3]
  ring

theorem tauUp_congr_fj (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (j : Fin 5)
    {η η' : Vertex 5 → K} {v : Vertex 4} (h3 : Cube.weight v = 3)
    (h : lowEta η (fjMiss j v) = lowEta η' (fjMiss j v)) :
    tauUp R b η j v = tauUp R b η' j v := by
  have h4 := weight_insertNth_eq_fj j v h3
  have h4' : ¬ Cube.weight (Fin.insertNth j true v : Vertex 5) < 4 := by omega
  unfold tauUp offM offN
  rw [ite_eq_right h4', ite_eq_right h4', ite_eq_left h4, ite_eq_left h4, h]

theorem polePathVt_congr_fj (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (j : Fin 5)
    {η η' : Vertex 5 → K} (t : K) {v : Vertex 4} (h3 : Cube.weight v = 3)
    (h : lowEta η (fjMiss j v) = lowEta η' (fjMiss j v)) :
    polePathVt R x η t j v = polePathVt R x η' t j v := by
  rw [polePathVt_wt3_fj R x η t j h3, polePathVt_wt3_fj R x η' t j h3, tauUp_congr_fj R _ j h3 h,
    poleCForm_congr R _ h, h]

/-- Numerator of the slot `v` of face `j`. -/
def fjN (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (j : Fin 5) (v : Vertex 4) :
    MvPolynomial PoleSrc K :=
  if Cube.weight v = 3 then
    C (eval (midTriple x) (allDegAlpha R)) * poleLP R x (fjMiss j v) *
        tauUpP R (layB (x 0) (x 1) (x 2) (x 3)) j v - drP R x (fjMiss j v)
  else X (some (Fin.insertNth j true v))

/-- Denominator of the slot `v` of face `j`. -/
def fjD (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (j : Fin 5) (v : Vertex 4) :
    MvPolynomial PoleSrc K :=
  if Cube.weight v = 3 then C (eval (midTriple x) (allDegAlpha R)) * poleLP R x (fjMiss j v) else 1

/-- The separation polynomial of the slot `v` of face `j`. -/
def fjSep (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (j : Fin 5) (v : Vertex 4) :
    MvPolynomial PoleSrc K :=
  fjN R x j v * shiftVar (fjVar j v) (fjD R x j v) -
    shiftVar (fjVar j v) (fjN R x j v) * fjD R x j v

/-- The genericity polynomial of the face-`j` argument. -/
def fjE (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (j : Fin 5) : MvPolynomial PoleSrc K :=
  fiveDen R x * ∏ k : Fin 4, fjSep R x j (lagW3 k)

theorem eval_fjN_wt3 (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (j : Fin 5) {v : Vertex 4}
    (h3 : Cube.weight v = 3) (y : PoleSrc → K) :
    eval y (fjN R x j v) = eval (midTriple x) (allDegAlpha R) *
        (eval (midTriple x) (allDegAlpha R) * y none +
          poleCForm R (xShift0 R x 0) (fjMiss j v) (fun S ↦ y (some S))) *
        tauUp R (layB (x 0) (x 1) (x 2) (x 3)) (fun S ↦ y (some S)) j v -
      eval (lowEta (fun S ↦ y (some S)) (fjMiss j v)) (drForm R x) := by
  rw [fjN, ite_eq_left h3, map_sub, map_mul, map_mul, eval_C, eval_poleLP, eval_tauUpP, eval_drP]

theorem eval_fjD_wt3 (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (j : Fin 5) {v : Vertex 4}
    (h3 : Cube.weight v = 3) (y : PoleSrc → K) :
    eval y (fjD R x j v) = eval (midTriple x) (allDegAlpha R) *
        (eval (midTriple x) (allDegAlpha R) * y none +
          poleCForm R (xShift0 R x 0) (fjMiss j v) (fun S ↦ y (some S))) := by
  rw [fjD, ite_eq_left h3, map_mul, eval_C, eval_poleLP]

/-- The slot `lagW3 0` of face `j ≠ 0` (lower face `0`): separation polynomial `-α² Dr(z_0)`. -/
theorem fjSep_lagW3_zero_ne_zero [Infinite K] {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {j : Fin 5} (hj : j ≠ 0) (hα : eval (midTriple x) (allDegAlpha R) ≠ 0) (hDr : drP R x 0 ≠ 0) :
    fjSep R x j (lagW3 0) ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y (drP R x 0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hDr (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])
  have h := congrArg (MvPolynomial.eval y) h0
  have h3 := weight_lagW3 (0 : Fin 4)
  rw [fjSep, fjVar_lagW3_zero j hj, map_zero, map_sub, map_mul, map_mul, eval_shiftVar,
    eval_shiftVar, eval_fjN_wt3 R x j h3, eval_fjN_wt3 R x j h3, eval_fjD_wt3 R x j h3,
    eval_fjD_wt3 R x j h3, eta_update_none, update_self, fjMiss_lagW3_zero j hj] at h
  rw [eval_drP] at hy
  set α := eval (midTriple x) (allDegAlpha R)
  apply hy
  have hα2 : α * α ≠ 0 := mul_ne_zero hα hα
  apply (mul_right_injective₀ hα2)
  simp only [mul_zero]
  linear_combination -h

/-- The slots `lagW3 k`, `k ≠ 0`, of face `j`: the coefficient of `t²` in the separation
polynomial along `η = 0, η_M = 0 → 1` is `-α⁴ τ`. -/
theorem fjSep_lagW3_ne_zero [CharZero K] {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (j : Fin 5) (hα : eval (midTriple x) (allDegAlpha R) ≠ 0) {k : Fin 4} (hk : k ≠ 0)
    (hτ : tauUp R (layB (x 0) (x 1) (x 2) (x 3)) (Pi.single (Fin.insertNth j false (lagW3 k)) 1)
      j (lagW3 k) ≠ 0) :
    fjSep R x j (lagW3 k) ≠ 0 := by
  intro h0
  have h3 := weight_lagW3 k
  set M : Vertex 5 := Fin.insertNth j false (lagW3 k)
  set yt : K → PoleSrc → K := fun t o ↦ o.elim t fun _ ↦ 0
  have hη0 : ∀ t, (fun S ↦ yt t (some S)) = fun _ ↦ 0 := fun t ↦ rfl
  have hη1 : ∀ t, (fun S ↦ update (yt t) (some M) (yt t (some M) + 1) (some S)) =
      Pi.single M 1 := by
    intro t
    rw [show yt t (some M) = 0 from rfl, zero_add, eta_update_some, hη0]
    funext S
    by_cases h : S = M
    · subst h; simp
    · simp [h]
  have hnone : ∀ t, update (yt t) (some M) (yt t (some M) + 1) none = t := fun t ↦ rfl
  have hC0 : poleCForm R (xShift0 R x 0) (fjMiss j (lagW3 k)) (fun _ ↦ 0) = 0 := by
    simp [poleCForm, lowEta]
  have key : ∀ t : K, eval (yt t) (fjSep R x j (lagW3 k)) = 0 := fun t ↦ by rw [h0, map_zero]
  set α := eval (midTriple x) (allDegAlpha R)
  set τ := tauUp R (layB (x 0) (x 1) (x 2) (x 3)) (Pi.single M 1) j (lagW3 k)
  set π := poleCForm R (xShift0 R x 0) (fjMiss j (lagW3 k)) (Pi.single M 1)
  set d₀ := eval (lowEta (fun _ ↦ (0 : K)) (fjMiss j (lagW3 k))) (drForm R x)
  set d₁ := eval (lowEta (Pi.single M (1 : K)) (fjMiss j (lagW3 k))) (drForm R x)
  have hval : ∀ t : K, eval (yt t) (fjSep R x j (lagW3 k)) =
      (α * (α * t + 0) * 0 - d₀) * (α * (α * t + π)) -
        (α * (α * t + π) * τ - d₁) * (α * (α * t + 0)) := by
    intro t
    rw [fjSep, fjVar_lagW3 j k hk, map_sub, map_mul, map_mul, eval_shiftVar, eval_shiftVar,
      eval_fjN_wt3 R x j h3, eval_fjN_wt3 R x j h3, eval_fjD_wt3 R x j h3,
      eval_fjD_wt3 R x j h3, hη1, hη0, hnone, hC0, tauUp_zero]
    rfl
  have e0 := (hval 0).symm.trans (key 0)
  have e1 := (hval 1).symm.trans (key 1)
  have e2 := (hval 2).symm.trans (key 2)
  have : (2 : K) * (α ^ 4 * τ) = 0 := by linear_combination -(e0 - 2 * e1 + e2)
  rcases mul_eq_zero.mp this with h2 | h2
  · exact two_ne_zero h2
  · exact hτ (by simpa [hα] using h2)

/-- **(D1) for face `j ∈ {1,..,4}`** (generalizes `faceOneDom_of_ne_zero`). If `α(x) ≠ 0`,
`Dr(z_0) ≢ 0` and, for `k = 1, 2, 3`, the coefficient `τ_{j,k}` of the private variable
`η_{ins(j, false, lagW3 k)}` in the first-order displacement at the slot `lagW3 k` of face `j` is
nonzero, then the 15 non-top coordinates of `F_j` are algebraically independent on the good
parameters. -/
theorem faceDom_of_ne_zero [CharZero K] {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {j : Fin 5} (hj : j ≠ 0)
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha R) ≠ 0) (hDr : drP R x 0 ≠ 0)
    (hτ : ∀ k : Fin 4, k ≠ 0 → tauUp R (layB (x 0) (x 1) (x 2) (x 3))
      (Pi.single (Fin.insertNth j false (lagW3 k)) 1) j (lagW3 k) ≠ 0) :
    FaceDom R x j := by
  classical
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hsep0 : ∀ k : Fin 4, fjSep R x j (lagW3 k) ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; exact fjSep_lagW3_zero_ne_zero hj hα hDr
    · exact fjSep_lagW3_ne_zero j hα hk (hτ k hk)
  have hE : fjE R x j ≠ 0 :=
    mul_ne_zero (fiveDen_ne_zero hα) (Finset.prod_ne_zero_iff.2 fun k _ ↦ hsep0 k)
  have hEy : ∃ y, MvPolynomial.eval y (fjE R x j) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hE (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])
  have hgood : ∀ y, MvPolynomial.eval y (fjE R x j) ≠ 0 → ∀ m,
      MvPolynomial.eval (midTriple x) (allDegAlpha R) * y none +
        poleCForm R (xShift0 R x 0) m (fun S ↦ y (some S)) ≠ 0 := by
    intro y hy m hm
    apply hy
    rw [← eval_poleLP] at hm
    rw [fjE, map_mul, fiveDen, map_prod, Finset.prod_eq_zero (Finset.mem_univ m) hm, zero_mul]
  have hsepy : ∀ y, MvPolynomial.eval y (fjE R x j) ≠ 0 → ∀ k,
      MvPolynomial.eval y (fjSep R x j (lagW3 k)) ≠ 0 := by
    intro y hy k hk
    apply hy
    rw [fjE, map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ k) hk, mul_zero]
  set f : Fin 15 → (PoleSrc → K) → K :=
    fun i y ↦ polePathVt R x (fun S ↦ y (some S)) (y none) j (foOrd i) with hf
  have hND : ∀ i y, MvPolynomial.eval y (fjE R x j) ≠ 0 →
      MvPolynomial.eval y (fjD R x j (foOrd i)) ≠ 0 ∧
        f i y = MvPolynomial.eval y (fjN R x j (foOrd i)) /
          MvPolynomial.eval y (fjD R x j (foOrd i)) := by
    intro i y hy
    by_cases h3 : Cube.weight (foOrd i) = 3
    · have hW := hgood y hy (fjMiss j (foOrd i))
      have hD : MvPolynomial.eval y (fjD R x j (foOrd i)) ≠ 0 := by
        rw [eval_fjD_wt3 R x j h3]; exact mul_ne_zero hα hW
      refine ⟨hD, ?_⟩
      rw [eq_div_iff hD, hf]
      simp only
      rw [polePathVt_wt3_fj R x _ _ j h3, eval_fjN_wt3 R x j h3, eval_fjD_wt3 R x j h3]
      field_simp
    · rw [fjD, fjN, ite_eq_right h3, ite_eq_right h3, map_one, div_one, eval_X, hf]
      exact ⟨one_ne_zero, polePathVt_free_fj R x _ _ j (foOrd_ne_top i) h3⟩
  have hsep : ∀ i y, MvPolynomial.eval y (fjE R x j) ≠ 0 →
      MvPolynomial.eval y (fjN R x j (foOrd i)) *
          MvPolynomial.eval (update y (fjVar j (foOrd i)) (y (fjVar j (foOrd i)) + 1))
            (fjD R x j (foOrd i)) ≠
        MvPolynomial.eval (update y (fjVar j (foOrd i)) (y (fjVar j (foOrd i)) + 1))
            (fjN R x j (foOrd i)) * MvPolynomial.eval y (fjD R x j (foOrd i)) := by
    intro i y hy
    by_cases h3 : Cube.weight (foOrd i) = 3
    · obtain ⟨k, hk⟩ := exists_lagW3_of_weight _ h3
      have := hsepy y hy k
      rw [← hk, fjSep, map_sub, map_mul, map_mul, eval_shiftVar, eval_shiftVar] at this
      exact sub_ne_zero.mp this
    · rw [fjN, fjD, fjVar, ite_eq_right h3, ite_eq_right h3, ite_eq_right h3]
      simp
  have hind : ∀ a b : Fin 15, a < b → ∀ y u,
      f b (update y (fjVar j (foOrd a)) u) = f b y := by
    intro a b hab y u
    have hc := fjCompat_ord j hj a b hab
    unfold fjCompat at hc
    rw [hf]
    simp only
    by_cases h3 : Cube.weight (foOrd b) = 3
    · rw [ite_eq_left h3] at hc
      cases hvar : fjVar j (foOrd a) with
      | none => rw [hvar] at hc; exact absurd hc (by simp)
      | some S =>
        rw [hvar] at hc
        rw [eta_update_some, update_of_ne (Option.some_ne_none S).symm]
        exact polePathVt_congr_fj R x j _ h3 (lowEta_update_of_true hc u)
    · rw [ite_eq_right h3] at hc
      have hne : fjVar j (foOrd a) ≠ some (Fin.insertNth j true (foOrd b)) := by simpa using hc
      rw [polePathVt_free_fj R x _ _ j (foOrd_ne_top b) h3,
        polePathVt_free_fj R x _ _ j (foOrd_ne_top b) h3]
      exact update_of_ne (Ne.symm hne) _ _
  have hdense := dense_chain 15 f (fun i ↦ fjN R x j (foOrd i)) (fun i ↦ fjD R x j (foOrd i))
    (fun i ↦ fjVar j (foOrd i)) (fjE R x j) hEy hND hsep hind
  intro P hP hvan
  rw [supported_eq_range_rename] at hP
  obtain ⟨P₀, hP₀'⟩ := hP
  replace hP₀' : rename ((↑) : nonTop4 → Vertex 4) P₀ = P := hP₀'
  subst hP₀'
  let e : Fin 15 ≃ nonTop4 := Equiv.ofBijective (fun i ↦ ⟨foOrd i, foOrd_ne_top i⟩)
    ⟨fun i j h ↦ foOrd_injective (congrArg Subtype.val h), fun w ↦
      let ⟨i, hi⟩ := foOrd_surj w.1 w.2; ⟨i, Subtype.ext hi⟩⟩
  have he : ∀ w, foOrd (e.symm w) = w.1 := fun w ↦ congrArg Subtype.val (e.apply_symm_apply w)
  have hQ := hdense (rename e.symm P₀) fun y hy ↦ by
    have hg : PolePathGood R x (fun S ↦ y (some S)) (y none) := hgood y hy
    have := hvan _ _ hg
    rw [eval_rename] at this ⊢
    convert this using 3
    funext w
    simp only [comp_apply, hf, he]
  have hP₀ : P₀ = rename e (rename e.symm P₀) := by
    rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]
  rw [hP₀, hQ, map_zero, map_zero]

end FaceJ

/-! ### (D1) for `SingData` at `r = 2` -/

theorem insertNth_false_injective_sb (m : Fin 5) {v w : Vertex 4}
    (h : (Fin.insertNth m false v : Vertex 5) = Fin.insertNth m false w) : v = w := by
  funext i
  have := congrFun h (m.succAbove i)
  simpa [Fin.insertNth_apply_succAbove] using this

/-- **The private coefficient `τ_{j,k}` for `SingData`.** If `w` is the (non-top) slot with
`ins(j.succAbove k, false, w) = ins(j, false, lagW3 k)`, then
`τ_{j,k} = -∂_w Q(X) / A(x)`. -/
theorem sing_tauUp_single_lagW3 [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (j : Fin 5) (k : Fin 4) {w : Vertex 4} (hwt : w ≠ top4V)
    (hw : (Fin.insertNth (j.succAbove k) false w : Vertex 5) = Fin.insertNth j false (lagW3 k)) :
    tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) (Pi.single (Fin.insertNth j false (lagW3 k)) 1) j
        (lagW3 k) =
      -eval (splitProfX Q x) (pderiv w Q) / eval x (allDegA Q) := by
  classical
  have hMA : IsMultiAffine Q := (singCand h).multiAffine
  rw [tauUp_layB_lagW3_eq_sum_splitProfX hMA h.hΔ hαx hAx, Finset.sum_eq_single w]
  · rw [ite_eq_right hwt, hw, Pi.single_eq_same, mul_one]
  · intro v _ hvw
    by_cases hvt : v = top4V
    · rw [ite_eq_left hvt]
    · rw [ite_eq_right hvt, ← hw, Pi.single_eq_of_ne, mul_zero]
      intro heq
      exact hvw (insertNth_false_injective_sb _ heq)
  · intro hw'; exact absurd (Finset.mem_univ w) hw'

/-- **(D1) for face `j` of a `SingData` polynomial at a point `x`**, when one slot `w` carries all
three private coefficients: `α(x) ≠ 0`, `A(x) ≠ 0`, `Dr ≠ 0` at `x`, `∂_w Q(X) ≠ 0`. -/
theorem faceDom_of_sing [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (hDr : drForm Q x ≠ 0) {j : Fin 5} (hj : j ≠ 0)
    {w : Vertex 4} (hwt : w ≠ top4V)
    (hw : ∀ k : Fin 4, k ≠ 0 →
      (Fin.insertNth (j.succAbove k) false w : Vertex 5) = Fin.insertNth j false (lagW3 k))
    (hG : eval (splitProfX Q x) (pderiv w Q) ≠ 0) :
    FaceDom Q x j := by
  have hMA : IsMultiAffine Q := (singCand h).multiAffine
  refine faceDom_of_ne_zero hj hαx (drP_zero_ne_zero hMA hDr) fun k hk ↦ ?_
  rw [sing_tauUp_single_lagW3 h hαx hAx j k hwt (hw k hk)]
  exact div_ne_zero (neg_ne_zero.mpr hG) hAx

/-- **(D1) for face `j` at generic `x`, `SingData` at `r = 2`.** -/
theorem exists_generic_faceDom_of_sing [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hr : globalMinOrderBT (singCand h) = 2)
    {j : Fin 5} (hj : j ≠ 0) {w : Vertex 4} (hwt : w ≠ top4V)
    (hw : ∀ k : Fin 4, k ≠ 0 →
      (Fin.insertNth (j.succAbove k) false w : Vertex 5) = Fin.insertNth j false (lagW3 k))
    (hG : clearedGradX Q w ≠ 0) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      FaceDom Q x j := by
  classical
  obtain ⟨D, hD, hDm⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder (singCand h)
  have hren : ∀ {P : MvPolynomial (Fin 3) K}, P ≠ 0 → rename Fin.succ P ≠ 0 := fun hP h0 ↦
    hP (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  refine ⟨rename Fin.succ (allDegAlpha Q) * allDegA Q * clearedGradX Q w * rename Fin.succ D,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hren h.hα) (sing_allDegA_ne_zero h)) hG) (hren hD),
    fun x hx ↦ ?_⟩
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmx, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨hαx, hAx⟩, hGx⟩, hDx⟩ := hx
  rw [eval_clearedGradX Q w x hαx] at hGx
  have hDr := hDm _ hDx
  rw [hr] at hDr
  exact faceDom_of_sing h hαx hAx hDr hj hwt hw (right_ne_zero_of_mul hGx)

theorem insertNth_four_private : ∀ k : Fin 4, k ≠ 0 →
    (Fin.insertNth ((4 : Fin 5).succAbove k) false (lagW3 3) : Vertex 5) =
      Fin.insertNth 4 false (lagW3 k) := by decide

/-- **(D1) for face `1`, `SingData`, `r = 2`, `G_{l_1} ≢ 0`, at generic `x`.** -/
theorem exists_generic_faceOneDom_of_sing [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hr : globalMinOrderBT (singCand h) = 2)
    (hG : clearedGradX Q (lagW3 1) ≠ 0) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      FaceDom Q x 1 :=
  exists_generic_faceDom_of_sing h hr one_ne_zero (lagW3_ne_top4V_sb 1)
    insertNth_lagW3_one_eq_private hG

/-- **(D1) for face `4`, `SingData`, `r = 2`, `G_{l_3} ≢ 0`, at generic `x`.** -/
theorem exists_generic_faceFourDom_of_sing [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hr : globalMinOrderBT (singCand h) = 2)
    (hG : clearedGradX Q (lagW3 3) ≠ 0) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      FaceDom Q x 4 :=
  exists_generic_faceDom_of_sing h hr (by decide) (lagW3_ne_top4V_sb 3) insertNth_four_private hG

/-- **`SingData` at `r = 2` with `G_{l_1} ≢ 0` or `G_{l_3} ≢ 0`, modulo P2' only.** -/
theorem false_of_singR2_fourFaceRatio_of_grad [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hr : globalMinOrderBT (singCand h) = 2)
    (hG : clearedGradX Q (lagW3 1) ≠ 0 ∨ clearedGradX Q (lagW3 3) ≠ 0)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY Q x 0) (pderiv top4V Q) a →
        FourFaceRatio Q x (homogPartBT a (shiftPolyBT (oneStepProfY Q x 0) (pderiv top4V Q))) a) :
    False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K,
      MvPolynomial.eval x F ≠ 0 → ∃ j : Fin 5, j ≠ 0 ∧ FaceDom Q x j := by
    rcases hG with hG | hG
    · obtain ⟨F, hF, hFx⟩ := exists_generic_faceOneDom_of_sing h hr hG
      exact ⟨F, hF, fun x hx ↦ ⟨1, one_ne_zero, hFx x hx⟩⟩
    · obtain ⟨F, hF, hFx⟩ := exists_generic_faceFourDom_of_sing h hr hG
      exact ⟨F, hF, fun x hx ↦ ⟨4, by decide, hFx x hx⟩⟩
  obtain ⟨F₂, hF₂, hF₂x⟩ := hgen
  refine false_of_sing_fourFaceRatio_faceDom h ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun x hx ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  exact ⟨hF₁x x hx.1, hF₂x x hx.2⟩

/-- The same with P2' stated for the Theta model `thetaDataOf Q x`. -/
theorem false_of_singR2_thetaFourFaceRatio_of_grad [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hr : globalMinOrderBT (singCand h) = 2)
    (hG : clearedGradX Q (lagW3 1) ≠ 0 ∨ clearedGradX Q (lagW3 3) ≠ 0)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY Q x 0) (pderiv top4V Q) a →
        (thetaDataOf Q x).FourFaceRatio
          (homogPartBT a (shiftPolyBT (oneStepProfY Q x 0) (pderiv top4V Q))) a) :
    False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := hgen
  refine false_of_singR2_fourFaceRatio_of_grad h hr hG
    ⟨F₁ * singGenPoly Q, mul_ne_zero hF₁ (singGenPoly_ne_zero h), fun x hx a ha ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hαx, hAx⟩ := eval_singGenPoly_ne_zero hx.2
  exact (sing_fourFaceRatio_iff_theta h hαx hAx _ a).mpr (hF₁x x hx.1 a ha)

/-! ### LO-S6: Sing cell `{1,2}` -/

/-- **Sing cell `{1,2}` at `r = 2`, modulo P2' only.** (`1 ∈ T`, so `G_{l_1} ≢ 0` and (D1) for
face `1` holds at generic `x`.) -/
theorem false_of_singR2_cell12_fourFaceRatio [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hr : globalMinOrderBT (singCand h) = 2)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY Q x 0) (pderiv top4V Q) a →
        FourFaceRatio Q x (homogPartBT a (shiftPolyBT (oneStepProfY Q x 0) (pderiv top4V Q))) a) :
    False :=
  false_of_singR2_fourFaceRatio_of_grad h hr (Or.inl ((hT 1).mpr (by decide))) hgen

/-- **Sing cell `{1,2}` at `r = 2`, modulo the Theta-model P2' only.** -/
theorem false_of_singR2_cell12_thetaFourFaceRatio [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hr : globalMinOrderBT (singCand h) = 2)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY Q x 0) (pderiv top4V Q) a →
        (thetaDataOf Q x).FourFaceRatio
          (homogPartBT a (shiftPolyBT (oneStepProfY Q x 0) (pderiv top4V Q))) a) :
    False :=
  false_of_singR2_thetaFourFaceRatio_of_grad h hr (Or.inl ((hT 1).mpr (by decide))) hgen

section Cell12

variable (K)
variable [IsAlgClosed K] [CharZero K]

/-- **Open input (P2' for Sing cell `{1,2}` at `r = 2`).** For every `SingData Q` in cell `{1,2}`
(on its certificate locus) with `r = 2`, at generic `x`, the Theta data `thetaDataOf Q x` satisfies
`FourFaceRatio` for the leading form of `∂_top Q` at `U`. Certified mod `p` at the census `J`
(`scripts/cas/o1-r2-sing/results/summary.md` 3(c): 40/40 branch `J`, 920/960 sub-locus `J`); it
FAILS on the sub-loci `c1 = c2 = 0`, `π` on the pin pair, `a0 = a1 = 0` or `a2 = 0` (3(c)),
which therefore must be excluded by other means. Not proved. -/
def O1SingCell12R2P2 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : SingData Q, SingW3SuppEq Q {1, 2} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      CertTwo12Locus (normC Q x) (normA Q x) (normG Q x)) →
    globalMinOrderBT (singCand h) = 2 →
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY Q x 0) (pderiv top4V Q) a →
        (thetaDataOf Q x).FourFaceRatio
          (homogPartBT a (shiftPolyBT (oneStepProfY Q x 0) (pderiv top4V Q))) a

/-- **Open input (Sing cell `{1,2}` at `r ≥ 3`).** Not treated by the `r = 2` route: at `r ≥ 3`
the correction `Dr` vanishes and (D1) is not available from `faceDom_of_ne_zero`. Not proved. -/
def O1SingCell12RGe3 : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ h : SingData Q, SingW3SuppEq Q {1, 2} →
    (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      CertTwo12Locus (normC Q x) (normA Q x) (normG Q x)) →
    3 ≤ globalMinOrderBT (singCand h) → False

/-- **LO-S6: the open Sing cell `{1,2}` from its two remaining inputs.** -/
theorem o1SingCell12_of_open (h2 : O1SingCell12R2P2 K) (h3 : O1SingCell12RGe3 K) :
    GlobalO1.O1SingCell12 K := by
  intro Q h hT hcert
  rcases (show globalMinOrderBT (singCand h) = 2 ∨ 3 ≤ globalMinOrderBT (singCand h) by
    have := sing_two_le_r h; omega) with hr | hr
  · exact false_of_singR2_cell12_thetaFourFaceRatio h hT hr (h2 Q h hT hcert hr)
  · exact h3 Q h hT hcert hr

end Cell12

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
