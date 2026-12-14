module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Base
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Sub1b

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-- If `F` vanishes along `t ↦ update U bot4V t` and is `top4V`-free, then every nonzero homogeneous
part of `shiftPolyBT U F` contains some variable `u ∉ {bot4V, top4V}`! (Proves both `hv_L` and
`hv_low` for `uCov15` simultaneously!) -/
private theorem exists_var_ne_bot_top_of_line_bot_zero [Infinite K]
    {F : MvPolynomial (Vertex 4) K} {U : Vertex 4 → K}
    (hF_top : F.degreeOf top4V = 0)
    (hline : ∀ t : K, MvPolynomial.eval (update U bot4V t) F = 0)
    {d : ℕ} (hP_ne : homogPartBT d (shiftPolyBT U F) ≠ 0) :
    ∃ u ∈ (homogPartBT d (shiftPolyBT U F)).vars, u ≠ bot4V ∧ u ≠ top4V := by
  classical
  set P := homogPartBT d (shiftPolyBT U F)
  have hsh_top : (shiftPolyBT U F).degreeOf top4V = 0 :=
    degreeOf_shiftPolyBT_eq_zero U hF_top
  have hP_top : P.degreeOf top4V = 0 := degreeOf_homogPartBT_eq_zero hsh_top
  by_contra hno
  push Not at hno
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hP_ne
  have hs_ne : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hs_deg : s.sum (fun _ e ↦ e) = d := AllW3Shared.isHomog_sum_eq_aw3 (homogPartBT_isHomogeneous d (shiftPolyBT U F)) hs_ne
  have hs_eq : s = Finsupp.single bot4V d := by
    have hsupp : ∀ v : Vertex 4, v ≠ bot4V → s v = 0 := by
      intro v hv
      by_contra hsv
      have hvm : v ∈ P.vars :=
        MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr (by have := monomial_le_degreeOf v hs; omega)
      rcases eq_or_ne v top4V with rfl | hvt
      · have hle := monomial_le_degreeOf top4V hs; rw [hP_top] at hle; omega
      · exact hvt (hno v hvm hv)
    ext v
    by_cases hv : v = bot4V
    · subst hv
      rw [Finsupp.single_eq_same, ← hs_deg, Finsupp.sum]
      by_cases hbm : bot4V ∈ s.support
      · rw [Finset.sum_eq_single bot4V]
        · intro u _ hub; exact hsupp u hub
        · intro h; exact absurd hbm h
      · have h0 : s bot4V = 0 := Finsupp.notMem_support_iff.mp hbm
        rw [h0, Finset.sum_eq_zero fun u _ ↦ by
          by_cases hu : u = bot4V
          · subst hu; exact h0
          · exact hsupp u hu]
    · rw [Finsupp.single_eq_of_ne hv]; exact hsupp v hv
  let q : Polynomial K :=
    MvPolynomial.eval₂ Polynomial.C (fun v : Vertex 4 ↦ if v = bot4V then Polynomial.X else 0)
      (shiftPolyBT U F)
  have hq_eval (t : K) : q.eval t = 0 := by
    have hgen (G : MvPolynomial (Vertex 4) K) :
        (MvPolynomial.eval₂ Polynomial.C (fun v : Vertex 4 ↦ if v = bot4V then Polynomial.X else 0) G).eval t =
          eval (Pi.single bot4V t) G := by
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
      | mul_X a v ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
        congr 1
        by_cases hv : v = bot4V
        · subst hv; simp
        · simp [hv]
    rw [hgen, eval_shiftPolyBT_eq]
    have hupd : (fun v ↦ Pi.single (M := fun _ : Vertex 4 ↦ K) bot4V t v + U v) =
        update U bot4V (t + U bot4V) := by
      funext v; by_cases hv : v = bot4V
      · subst hv; simp [update_self]
      · simp [hv]
    rw [hupd]; exact hline (t + U bot4V)
  have hq0 : q = 0 := Polynomial.funext fun t ↦ by rw [hq_eval t, Polynomial.eval_zero]
  have hq_coeff (G : MvPolynomial (Vertex 4) K) (n : ℕ) :
      (MvPolynomial.eval₂ Polynomial.C (fun v : Vertex 4 ↦ if v = bot4V then Polynomial.X else 0) G).coeff n =
        G.coeff (Finsupp.single bot4V n) := by
    induction G using MvPolynomial.induction_on generalizing n with
    | C a =>
      simp only [eval₂_C, Polynomial.coeff_C, coeff_C]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [ite_eq_right hn, ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr hn))]
    | add a b ha hb =>
      simp only [eval₂_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
    | mul_X a v ih =>
      simp only [eval₂_mul, eval₂_X]
      by_cases hv : v = bot4V
      · subst hv
        rw [ite_eq_left rfl, coeff_mul_X']
        conv_lhs => rw [← pow_one Polynomial.X, Polynomial.coeff_mul_X_pow']
        simp only [pow_one]
        by_cases hn : n = 0
        · subst hn; simp
        · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
          rw [ite_eq_left hn1, ih (n - 1), ite_eq_left (by simp [hn])]
          congr 1; ext w; by_cases hw : w = bot4V
          · subst hw; simp
          · simp [hw]
      · rw [ite_eq_right hv, mul_zero, Polynomial.coeff_zero, coeff_mul_X']
        rw [ite_eq_right (by simp [Finsupp.single_eq_of_ne hv])]
  have hc0 : (shiftPolyBT U F).coeff (Finsupp.single bot4V d) = 0 := by
    rw [← hq_coeff]; exact congrArg (fun p : Polynomial K ↦ p.coeff d) hq0
  rw [hs_eq] at hs_ne
  dsimp only [P] at hs_ne
  rw [coeff_homogPartBT, ite_eq_left (by simp), hc0] at hs_ne
  exact hs_ne rfl

/-! ### 3. Case A (`∃ r : Fin 6, clearedGradX R (w2V r) ≠ 0`): Immediate `Sub1a` Exclusion -/

private theorem false_of_allW3_and_w2_ne_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0) (hB1R : clearedB1 (complementPoly Q) = 0)
    (hW2R : wronskian2 (complementPoly Q) ≠ 0)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hallW3 : ∀ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 q) ≠ 0)
    {r₀ : Fin 6} (hr₀ : clearedGradX (complementPoly Q) (w2V r₀) ≠ 0) :
    False := by
  set R := complementPoly Q
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 hΔ
  have hAR_ne : allDegA R ≠ 0 := allDegA_ne_zero_of_alpha_ne_zero hαR
  have hαR4_ne : rename Fin.succ (allDegAlpha R) ≠ 0 := fun h0 ↦
    hαR (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hW2R4_ne : rename Fin.succ (wronskian2 R) ≠ 0 := fun h0 ↦
    hW2R (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  let P_nz : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha R) * allDegA R * rename Fin.succ (wronskian2 R) *
      clearedGradX R (w2V r₀) *
      (clearedGradX R (lagW3 0) * clearedGradX R (lagW3 1) *
        clearedGradX R (lagW3 2) * clearedGradX R (lagW3 3))
  have hP_ne : P_nz ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hαR4_ne hAR_ne) hW2R4_ne) hr₀)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hallW3 0) (hallW3 1)) (hallW3 2)) (hallW3 3))
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [P_nz, map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨hαx, hAx⟩, hW2x⟩, hwr0x⟩, ⟨⟨⟨hg0x, hg1x⟩, hg2x⟩, hg3x⟩⟩ := hx
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU R (x 0) (x 1) (x 2) (x 3)
  set a : Fin 6 → K := fun r ↦ -eval (splitProfX R x) (pderiv (w2V r) R) / eval x (allDegA R)
  set g : Fin 4 → K := fun q ↦ -eval (splitProfX R x) (pderiv (lagW3 q) R) / eval x (allDegA R)
  have hg_ne (q : Fin 4) : g q ≠ 0 := by
    have hcq : eval x (clearedGradX R (lagW3 q)) ≠ 0 := by
      fin_cases q; exact hg0x; exact hg1x; exact hg2x; exact hg3x
    rw [eval_clearedGradX R (lagW3 q) x hαx] at hcq
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hcq)) hAx
  have hsum_ne : g 0 + g 1 + g 2 + g 3 ≠ 0 := by
    have hw := sum_w3_pderiv_splitProfX_eq_wronskian2 hCR.multiAffine hΔR hαx
    rw [Fin.sum_univ_four] at hw
    intro h0
    have hs0 : eval (splitProfX R x) (pderiv (lagW3 0) R) +
        eval (splitProfX R x) (pderiv (lagW3 1) R) +
        eval (splitProfX R x) (pderiv (lagW3 2) R) +
        eval (splitProfX R x) (pderiv (lagW3 3) R) = 0 := by
      dsimp only [g] at h0
      field_simp [hAx] at h0; linear_combination -h0
    rw [hs0, mul_zero] at hw
    exact mul_ne_zero hAx hW2x hw.symm
  have ha_ne : ∃ r : Fin 6, a r ≠ 0 := by
    rw [eval_clearedGradX R (w2V r₀) x hαx] at hwr0x
    exact ⟨r₀, div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hwr0x)) hAx⟩
  have hW23 := tauUp_layB_lagW3_eq_w23 hCQ.multiAffine hΔ hvanQ hαx hAx
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn R) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hCR.multiAffine) hCR.consistent i l
  have hreg : ∀ m, eval (lower4 b m) (pderiv top4V R) ≠ 0 := fun m ↦ by
    rw [(eval_layB_A_B hCR.multiAffine x m).1]; exact hAx
  have hU : ∀ i ∈ (Finset.univ : Finset (Fin 5)), upLimB b (lowVal R b) i = U := fun i _ ↦
    upLimB_layB_eq_layU hCR.multiAffine hΔR hαx hAx i
  have hline (t : K) := eval_update_layU_bot4V_eq_zero hCR.multiAffine hW0R hA1R hB1R hαx t
  have hA0 : eval U (pderiv top4V R) = 0 := by
    have := (hline (U bot4V)).1; rwa [update_eq_self] at this
  have hB0 : eval U (killVarBT top4V R) = 0 := by
    have := (hline (U bot4V)).2; rwa [update_eq_self] at this
  have hSURJ : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp R b η i v = w v := fun i _ ↦
    surj_all_of_allW3 R b a g hg_ne hW23 i
  have htop_ex : ∃ c : K, topAt c R = 0 := by
    rcases kerImgClosure_full_or_uCov15_of_w2_ne_zero R b a g hg_ne hsum_ne hW23 ha_ne with
      hFull | ⟨c, hc_ne, hCodim1⟩
    · exact topAt_eq_zero_of_kerImgClosure_full_on hCR.multiAffine hcross
        (pderiv_top4V_ne_zero_aw3 hCR) b hreg U hU hA0 hB0 hSURJ hFull
    · refine topAt_eq_zero_of_kerImgClosure_codim1_on hCR.multiAffine hcross
        (pderiv_top4V_ne_zero_aw3 hCR) b hreg U hU hA0 hB0 hSURJ
        (uCov15 g c) (uCov15_top g c) hCodim1 ?_ ?_
      · intro d hd _
        have hdeg_top : (pderiv top4V R).degreeOf top4V = 0 :=
          degreeOf_pderiv_self_eq_zero_bt (hCR.multiAffine top4V)
        obtain ⟨u, hu_vars, hnb, hnt⟩ :=
          exists_var_ne_bot_top_of_line_bot_zero hdeg_top (fun t ↦ (hline t).1) hd
        exact ⟨u, hu_vars, uCov15_ne_zero_of_mid hg_ne hc_ne hnb hnt⟩
      · intro k _ _ hk
        have htop0_eq : topAt (0 : K) R = killVarBT top4V R := by unfold topAt; simp
        rw [htop0_eq] at hk ⊢
        obtain ⟨u, hu_vars, hnb, hnt⟩ :=
          exists_var_ne_bot_top_of_line_bot_zero (degreeOf_killVarBT_self top4V R)
            (fun t ↦ (hline t).2) hk
        exact ⟨u, hu_vars, uCov15_ne_zero_of_mid hg_ne hc_ne hnb hnt⟩
  obtain ⟨c, hc⟩ := htop_ex
  exact false_of_topAt_eq_zero hCR c hc

set_option maxHeartbeats 1600000 in
/-- **Complete Case B Exclusion (`∀ r : Fin 6, clearedGradX R (w2V r) = 0`):**
combines `two_le_globalMinOrderBT_of_w2_zero`, UFD coprime cancellation of `bot4V` + `W₁`,
`multiaffine_gamma_semiInv_classify`, and the order-`(k + a + r - 1)` `Dr` kills
(`false_of_dr_P1`, `false_of_dr_P2`, `false_of_dr_P2_P1`) from `Sub1b`! -/
private theorem false_of_allW3_and_w2_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0) (hB1R : clearedB1 (complementPoly Q) = 0)
    (hW2R : wronskian2 (complementPoly Q) ≠ 0)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      topA (complementPoly Q) x₀ x₁ x₂ = 0 ∧ topB (complementPoly Q) x₀ x₁ x₂ = 0)
    (hallW3 : ∀ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 q) ≠ 0)
    (hW2_zero : ∀ r : Fin 6, clearedGradX (complementPoly Q) (w2V r) = 0) :
    False := by
  classical
  set R := complementPoly Q
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 hΔ
  have hr2 : 2 ≤ globalMinOrderBT hCR :=
    two_le_globalMinOrderBT_of_w2_zero hQ hα hΔ hvanQ hvanR hW2_zero
  set r := globalMinOrderBT hCR
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  have hAR_ne : allDegA R ≠ 0 := allDegA_ne_zero_of_alpha_ne_zero hαR
  have hαR4_ne : rename Fin.succ (allDegAlpha R) ≠ 0 := fun h0 ↦
    hαR (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hW2R4_ne : rename Fin.succ (wronskian2 R) ≠ 0 := fun h0 ↦
    hW2R (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hDp4_ne : rename Fin.succ Dp ≠ 0 := fun h0 ↦
    hDp_ne (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  let P_nz : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha R) * allDegA R * rename Fin.succ (wronskian2 R) *
      rename Fin.succ Dp *
      (clearedGradX R (lagW3 0) * clearedGradX R (lagW3 1) *
        clearedGradX R (lagW3 2) * clearedGradX R (lagW3 3))
  have hP_ne : P_nz ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hαR4_ne hAR_ne) hW2R4_ne) hDp4_ne)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hallW3 0) (hallW3 1)) (hallW3 2)) (hallW3 3))
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [P_nz, map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨hαx, hAx⟩, hW2x⟩, hDpx⟩, ⟨⟨⟨hg0x, hg1x⟩, hg2x⟩, hg3x⟩⟩ := hx
  -- Basic data at `x`
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU R (x 0) (x 1) (x 2) (x 3)
  set g : Fin 4 → K := fun q ↦ -eval (splitProfX R x) (pderiv (lagW3 q) R) / eval x (allDegA R)
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  have hDr_ne : Dr ≠ 0 := hDp_spec (midTriple x) hDpx
  have hDr_van : ∀ m < r, homogPartBT m (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
    fun m hm ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCR hm (midTriple x)
  have hDr_bot : Dr.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r bot4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMAR).1))
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMAR).2))
  have hDr_van3 : ∀ y : Vertex 4 → K, (∀ v : Vertex 4, Cube.weight v = 1 ∨ Cube.weight v = 2 → y v = 0) →
      eval y Dr = 0 := eval_Dr_van3_of_hvanR hMAR hvanR hαx r
  have hg_ne (q : Fin 4) : g q ≠ 0 := by
    have hcq : eval x (clearedGradX R (lagW3 q)) ≠ 0 := by
      fin_cases q; exact hg0x; exact hg1x; exact hg2x; exact hg3x
    rw [eval_clearedGradX R (lagW3 q) x hαx] at hcq
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hcq)) hAx
  have hsum_ne : g 0 + g 1 + g 2 + g 3 ≠ 0 := by
    have hw := sum_w3_pderiv_splitProfX_eq_wronskian2 hMAR hΔR hαx
    rw [Fin.sum_univ_four] at hw
    intro h0
    have hs0 : eval (splitProfX R x) (pderiv (lagW3 0) R) +
        eval (splitProfX R x) (pderiv (lagW3 1) R) +
        eval (splitProfX R x) (pderiv (lagW3 2) R) +
        eval (splitProfX R x) (pderiv (lagW3 3) R) = 0 := by
      dsimp only [g] at h0; field_simp [hAx] at h0; linear_combination -h0
    rw [hs0, mul_zero] at hw
    exact mul_ne_zero hAx hW2x hw.symm
  -- `W₂`-gradients vanish at `x`!
  have ha_zero (k : Fin 6) : -eval (splitProfX R x) (pderiv (w2V k) R) / eval x (allDegA R) = 0 := by
    have hcg := congrArg (MvPolynomial.eval x) (hW2_zero k)
    rw [map_zero, eval_clearedGradX R (w2V k) x hαx] at hcg
    have h0 : eval (splitProfX R x) (pderiv (w2V k) R) = 0 :=
      (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hαx)
    rw [h0, neg_zero, zero_div]
  have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ r' : Fin 6, (0 : K) * η (Fin.insertNth (i.succAbove q) false (w2V r')) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
    intro η i q
    have h := tauUp_layB_lagW3_eq_w23 hCQ.multiAffine hΔ hvanQ hαx hAx η i q
    refine h.trans ?_
    congr 1
    exact Finset.sum_congr rfl fun r' _ ↦ by rw [ha_zero r']
  have hW23_simp (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4) :
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
    rw [hW23]; simp
  have hSURJ : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp R b η i v = w v := fun i _ ↦
    surj_all_of_allW3 R b (fun _ ↦ 0) g hg_ne hW23 i
  -- `bot4V` and ALL FOUR `singV p` are in `kerImgClosure Finset.univ R b` (since `a = 0` → `w3Spill = 0`)!
  have hbot_ker : (Pi.single bot4V (1 : K) : Vertex 4 → K) ∈ kerImgClosure Finset.univ R b :=
    bot4V_mem_kerImgClosure_of_allW3 R b (fun _ ↦ 0) g hW23
  have hsing_ker (p : Fin 4) : (Pi.single (singV p) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure Finset.univ R b := by
    have hsp0 (u₅ : Vertex 5) (j i : Fin 5) : vw2Vec g (fun _ ↦ (0 : K)) u₅ j i = 0 := by
      have hw0 (m : Fin 5) : w3Spill (fun _ ↦ (0 : K)) u₅ m = 0 := by
        funext k
        have hq0 (q : Fin 4) : w3SpillQ (fun _ ↦ (0 : K)) u₅ m q = 0 := by
          unfold w3SpillQ; exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl
        fin_cases k <;> simp [w3Spill, hq0]
      unfold vw2Vec; rw [hw0 i, hw0 j]
      have hInv0 (m : Fin 5) : A10MatInv g m 0 = 0 := by
        fin_cases m <;> funext k <;> fin_cases k <;> dsimp [A10MatInv] <;> ring
      have hMat0 (m : Fin 5) : A10Mat g m 0 = 0 := by
        fin_cases m <;> funext k <;> fin_cases k <;> dsimp [A10Mat] <;> ring
      unfold T10; rw [hInv0 j, hMat0 i]; simp
    have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by revert p; decide
    rcases hp with rfl | rfl | rfl | rfl
    · have h := w1Lift_mem_kerImgClosure_of_allW3 R b (fun _ ↦ (0 : K)) g hg_ne hW23
        (u₅ := ![true, true, false, false, false]) (j := 2) (i := 0) (by decide) (by decide) (by decide)
      rw [hsp0, embed10_zero, add_zero] at h
      have hr : Fin.removeNth (0 : Fin 5) ![true, true, false, false, false] = singV 0 := by decide
      rwa [hr] at h
    · have h := w1Lift_mem_kerImgClosure_of_allW3 R b (fun _ ↦ (0 : K)) g hg_ne hW23
        (u₅ := ![true, false, true, false, false]) (j := 1) (i := 0) (by decide) (by decide) (by decide)
      rw [hsp0, embed10_zero, add_zero] at h
      have hr : Fin.removeNth (0 : Fin 5) ![true, false, true, false, false] = singV 1 := by decide
      rwa [hr] at h
    · have h := w1Lift_mem_kerImgClosure_of_allW3 R b (fun _ ↦ (0 : K)) g hg_ne hW23
        (u₅ := ![true, false, false, true, false]) (j := 1) (i := 0) (by decide) (by decide) (by decide)
      rw [hsp0, embed10_zero, add_zero] at h
      have hr : Fin.removeNth (0 : Fin 5) ![true, false, false, true, false] = singV 2 := by decide
      rwa [hr] at h
    · have h := w1Lift_mem_kerImgClosure_of_allW3 R b (fun _ ↦ (0 : K)) g hg_ne hW23
        (u₅ := ![true, false, false, false, true]) (j := 1) (i := 0) (by decide) (by decide) (by decide)
      rw [hsp0, embed10_zero, add_zero] at h
      have hr : Fin.removeNth (0 : Fin 5) ![true, false, false, false, true] = singV 3 := by decide
      rwa [hr] at h
  -- Setup `oneStepProfY R x 0 = U` and `s`-family `d_s s i` (`s ≠ 0`) vs `d_inf i`!
  have hY_eq : oneStepProfY R x 0 = U := by
    have hx' : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
    funext v
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    dsimp only [U]
    unfold oneStepProfY layU topProfile
    rw [hx']
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext h; simp [hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext h; simp [hw, h]
  have hAs_ne (s : K) (hs : s ≠ 0) : eval (xShift0 R x s) (allDegA R) ≠ 0 := by
    rw [eval_allDegA_xShift0 R hαx s]; exact mul_ne_zero hαx hs
  have hαs_ne (s : K) : eval (midTriple (xShift0 R x s)) (allDegAlpha R) ≠ 0 := by
    rwa [midTriple_xShift0]
  have hYs (s : K) : oneStepProfY R (xShift0 R x s) 0 = U := by
    rw [oneStepProfY_xShift0, hY_eq]
  have hth_s (s : K) (hs : s ≠ 0) (η : Vertex 5 → K) (m : Fin 5) :
      theta1 R (xShift0 R x s) η m = ∑ p : Fin 4, g p * η (Fin.insertNth m false (lagW3 p)) := by
    have hL0_eq (v : Vertex 4) :
        -eval (poleW0 R x) (pderiv bot4V (pderiv v R)) / eval (midTriple x) (allDegAlpha R) =
          -eval (splitProfX R x) (pderiv v R) / eval x (allDegA R) := by
      have hxs : x = xShift0 R x (x 0 + eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R)) := by
        funext i; fin_cases i <;> simp [xShift0]
      set t₀ := x 0 + eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R)
      have ht₀ : t₀ ≠ 0 := fun h0 ↦ hAx (by rw [hxs, eval_allDegA_xShift0 R hαx t₀, h0, mul_zero])
      have hAt : eval x (allDegA R) = eval (midTriple x) (allDegAlpha R) * t₀ := by
        conv_lhs => rw [hxs]
        exact eval_allDegA_xShift0 R hαx t₀
      have hsp : eval (splitProfX R x) (pderiv v R) =
          t₀ * eval (poleW0 R x) (pderiv bot4V (pderiv v R)) := by
        have hlin1 := eval_update_of_degreeOf_le_one
          ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V + t₀)
        have hlin0 := eval_update_of_degreeOf_le_one
          ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V)
        have h1 : update (poleW0 R x) bot4V (poleW0 R x bot4V + t₀) = splitProfX R x := by
          conv_rhs => rw [hxs]
          exact (splitProfX_xShift0 R x t₀).symm
        rw [h1] at hlin1
        rw [update_eq_self, eval_poleW0_pderiv_eq_zero_of_revN1_r2 hQ hΔ hr2 hαx v] at hlin0
        linear_combination hlin1 - hlin0
      rw [hAt, hsp]; field_simp [hαx, ht₀]
    rw [theta1_xShift0 hMAR hΔR hαx hs η m]
    have hrew : (∑ v : Vertex 4, if v = top4V then (0 : K) else
        (-(eval (poleW0 R x) (pderiv bot4V (pderiv v R))) / eval (midTriple x) (allDegAlpha R) +
          s⁻¹ * (-(eval (poleW0 R x) (pderiv v R)) / eval (midTriple x) (allDegAlpha R))) *
          η (Fin.insertNth m false v)) =
        ∑ v ∈ Finset.univ.erase top4V,
          (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η (Fin.insertNth m false v) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ top4V), ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hv),
        eval_poleW0_pderiv_eq_zero_of_revN1_r2 hQ hΔ hr2 hαx v,
        neg_zero, zero_div, mul_zero, add_zero, hL0_eq v]
    rw [hrew]
    have hpart : (Finset.univ.erase top4V : Finset (Vertex 4)) =
        ({bot4V} ∪ Finset.univ.image singV ∪ Finset.univ.image w2V) ∪ Finset.univ.image lagW3 := by
      decide
    have hd1 : Disjoint ({bot4V} ∪ Finset.univ.image singV ∪ Finset.univ.image w2V : Finset (Vertex 4))
        (Finset.univ.image lagW3) := by decide
    have hd2 : Disjoint ({bot4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
        (Finset.univ.image w2V) := by decide
    have hd3 : Disjoint ({bot4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
    have h0_bot : ∑ v ∈ ({bot4V} : Finset (Vertex 4)),
        (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η (Fin.insertNth m false v) = 0 := by
      rw [Finset.sum_singleton, AllW3Shared.eval_splitProfX_pderiv_bot4V_eq_zero_aw3 hCQ.multiAffine hvanQ hαx]; ring
    have h0_w1 : ∑ v ∈ Finset.univ.image singV,
        (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η (Fin.insertNth m false v) = 0 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ by revert a b h; decide)]
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hCQ.multiAffine hvanQ hαx p]; ring
    have h0_w2 : ∑ v ∈ Finset.univ.image w2V,
        (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η (Fin.insertNth m false v) = 0 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ by revert a b h; decide)]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [ha_zero k, zero_mul]
    rw [h0_bot, h0_w1, h0_w2, zero_add, zero_add, zero_add,
      Finset.sum_image (fun a _ b _ h ↦ by revert a b h; decide)]
  -- Match `coeff 1 (d_s s i)` with `tauUp R b η i`!
  have hd_coeff0 (s : K) (hs : s ≠ 0) (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) :
      PowerSeries.coeff 0 (genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (U v)) = 0 := by
    have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
    rw [map_sub, coeff_zero_genUpSer hMAR hΔR (hαs_ne s) (hAs_ne s hs) hu0, hYs s,
      PowerSeries.coeff_zero_C, sub_self]
  have hd_coeff1 (s : K) (hs : s ≠ 0) (η : Vertex 5 → K) (i : Fin 5) :
      (fun v ↦ PowerSeries.coeff 1
        (genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (U v))) =
      tauUp R b η i := by
    funext v
    rw [coeff_one_genUpSer_sub]
    unfold PoleJetGood.mt
    by_cases hvt : v = top4V
    · subst hvt
      rw [ite_eq_left (show top4V = PoleJetGood.top4 from rfl), tauUp_top]
    · have hvt' : v ≠ PoleJetGood.top4 := hvt
      rw [ite_eq_right hvt']
      by_cases hv3 : Cube.weight v = 3
      · have hexq : ∃ q : Fin 4, v = lagW3 q := by revert v hv3; decide
        obtain ⟨q, rfl⟩ := hexq
        have hidx : PoleJetGood.lagIdx (lagW3 q) = q := by revert q; decide
        rw [ite_eq_left hv3, hidx]
        dsimp only
        rw [hth_s s hs η, hW23_simp]
      · have hlt4 : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
          revert i v hvt hv3; decide
        rw [ite_eq_right hv3]
        unfold tauUp
        rw [ite_eq_left hlt4]
        rfl
  -- Cross identity for `topAt c R` and `pderiv top4V R` along `d_s s`!
  have hcross_topAt (c : K) (s : K) (hs : s ≠ 0) (η : Vertex 5 → K) (i j : Fin 5) :
      let d (m : Fin 5) (v : Vertex 4) : PowerSeries K :=
        genUpSer R (xShift0 R x s) (etaSer η) m 0 v - PowerSeries.C (U v)
      eval₂ PowerSeries.C (d i) (shiftPolyBT U (topAt c R)) *
          eval₂ PowerSeries.C (d j) (shiftPolyBT U (pderiv top4V R)) =
        eval₂ PowerSeries.C (d j) (shiftPolyBT U (topAt c R)) *
          eval₂ PowerSeries.C (d i) (shiftPolyBT U (pderiv top4V R)) := by
    intro d
    have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
    have hcr := allDeg_oneStep_general_series_cross_eq hMAR hCR.consistent (hAs_ne s hs)
      (etaSer η) hu0 i j 0
    unfold genUpBSer genUpASer at hcr
    have hdU (m : Fin 5) : genUpSer R (xShift0 R x s) (etaSer η) m 0 =
        fun v ↦ PowerSeries.C (U v) + d m v := by funext v; simp [d]
    have htop_s (m : Fin 5) : genUpSer R (xShift0 R x s) (etaSer η) m 0 top4V = 0 := by
      unfold genUpSer
      have hw : Cube.weight (Fin.insertNth m true top4V : Vertex 5) = 5 := by revert m; decide
      rw [dite_eq_right (by omega), ite_eq_right (by omega), map_zero]
    have hB (m : Fin 5) : eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) m 0) R =
        eval₂ PowerSeries.C (d m) (shiftPolyBT U (killVarBT top4V R)) := by
      have h1 : eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) m 0) (killVarBT top4V R) =
          eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) m 0) R := by
        rw [eval₂_killVarBT]
        congr 1; funext v
        by_cases hv : v = top4V
        · subst hv; rw [update_self, htop_s]
        · rw [update_of_ne hv]
      rw [← h1, ← eval₂_PS_eq_shiftPolyBT, ← hdU]
    have hA (m : Fin 5) : eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) m 0) (pderiv top4V R) =
        eval₂ PowerSeries.C (d m) (shiftPolyBT U (pderiv top4V R)) := by
      rw [← eval₂_PS_eq_shiftPolyBT, ← hdU]
    rw [hB i, hB j, hA i, hA j] at hcr
    have hsh_top (m : Fin 5) :
        eval₂ PowerSeries.C (d m) (shiftPolyBT U (topAt c R)) =
          eval₂ PowerSeries.C (d m) (shiftPolyBT U (killVarBT top4V R)) +
          PowerSeries.C c * eval₂ PowerSeries.C (d m) (shiftPolyBT U (pderiv top4V R)) := by
      have h : shiftPolyBT U (topAt c R) =
          shiftPolyBT U (killVarBT top4V R) + C c * shiftPolyBT U (pderiv top4V R) := by
        unfold topAt shiftPolyBT; simp only [eval₂_add, eval₂_mul, eval₂_C]
      rw [h, eval₂_add, eval₂_mul, eval₂_C]
    rw [hsh_top i, hsh_top j]
    linear_combination hcr
  -- Minimal order `a` and leading part `L` of `shiftPolyBT U (pderiv top4V R)`
  have hline (t : K) := eval_update_layU_bot4V_eq_zero hMAR hW0R hA1R hB1R hαx t
  have hA0 : eval U (pderiv top4V R) = 0 := by have := (hline (U bot4V)).1; rwa [update_eq_self] at this
  have hB0 : eval U (killVarBT top4V R) = 0 := by have := (hline (U bot4V)).2; rwa [update_eq_self] at this
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V R)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (pderiv_top4V_ne_zero_aw3 hCR))
  set a : ℕ := Nat.find hexA
  have hL_ne : homogPartBT a (shiftPolyBT U (pderiv top4V R)) ≠ 0 := Nat.find_spec hexA
  have ha_lt : ∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V R)) = 0 := fun m hm ↦ by
    by_contra hne; exact Nat.find_min hexA hm hne
  have ha1 : 1 ≤ a := by
    by_contra h0; have ha0 : a = 0 := by omega
    rw [ha0] at hL_ne; exact hL_ne (homogPart_zero_shift_eq_zero _ U hA0)
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V R))
  have hLhom : L.IsHomogeneous a := homogPartBT_isHomogeneous a _
  have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le a v _).trans
      (degreeOf_shiftPolyBT_le_aw3 U ((pderiv_degreeOf_le_bt top4V v R).trans (hMAR v)))
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero U (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))))
  have hL_top_ev (w : Vertex 4 → K) : eval w L = eval (update w top4V 0) L := by
    have hk : killVarBT top4V L = L := by
      ext s; rw [coeff_killVarBT]; split_ifs with hs
      · rfl
      · by_contra hne
        have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne)); omega
    conv_lhs => rw [← hk, eval_killVarBT]
  -- **Core claim:** for EVERY `c : K` and minimal `k` (`∀ m < k, H c m = 0`, `H c k ≠ 0`),
  -- `∃ μ : K, μ ≠ 0 ∧ homogPartBT k (shiftPolyBT U (topAt c R)) = C μ * L`!
  have hcore (c : K) (k : ℕ)
      (hHk_ne : homogPartBT k (shiftPolyBT U (topAt c R)) ≠ 0)
      (hk_lt : ∀ m < k, homogPartBT m (shiftPolyBT U (topAt c R)) = 0) :
      ∃ μ : K, μ ≠ 0 ∧ homogPartBT k (shiftPolyBT U (topAt c R)) = C μ * L := by
    set H := homogPartBT k (shiftPolyBT U (topAt c R))
    have hk1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      have htop_U : eval U (topAt c R) = 0 := by
        unfold topAt; simp only [map_add, map_mul, eval_C, hB0, hA0, mul_zero, add_zero]
      dsimp only [H] at hHk_ne
      rw [hk0] at hHk_ne; exact hHk_ne (homogPart_zero_shift_eq_zero _ U htop_U)
    have hHhom : H.IsHomogeneous k := homogPartBT_isHomogeneous k _
    have hH_top : H.degreeOf top4V = 0 := by
      have htop0 : (topAt c R).degreeOf top4V = 0 := by
        unfold topAt
        refine Nat.eq_zero_of_le_zero ((degreeOf_add_le top4V _ _).trans (max_le ?_ ?_))
        · rw [degreeOf_killVarBT_self]
        · refine (degreeOf_mul_le top4V _ _).trans ?_
          rw [degreeOf_C, zero_add, degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)]
      exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans_eq
        (degreeOf_shiftPolyBT_eq_zero U htop0))
    have hH_top_ev (w : Vertex 4 → K) : eval w H = eval (update w top4V 0) H := by
      have hk : killVarBT top4V H = H := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs
        · rfl
        · by_contra hne
          have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne)); omega
      conv_lhs => rw [← hk, eval_killVarBT]
    have hH_MA (v : Vertex 4) : H.degreeOf v ≤ 1 := by
      have h1 : (topAt c R).degreeOf v ≤ 1 := by
        unfold topAt
        refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v R).trans (hMAR v)) ?_)
        refine (degreeOf_mul_le v _ _).trans ?_
        rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v R).trans (hMAR v)
      exact (degreeOf_homogPartBT_le k v _).trans (degreeOf_shiftPolyBT_le_aw3 U h1)
    -- Step 1: Order-`(k + a)` cross-identity (`hpair`)!
    have hpair : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ j ∈ (Finset.univ : Finset (Fin 5)),
        ∀ η : Vertex 5 → K,
        eval (tauUp R b η i) H * eval (tauUp R b η j) L =
          eval (tauUp R b η j) H * eval (tauUp R b η i) L := by
      intro i _ j _ η
      have hcr := congrArg (PowerSeries.coeff (k + a)) (hcross_topAt c 1 one_ne_zero η i j)
      have hmul_ka (i₁ i₂ : Fin 5) :
          PowerSeries.coeff (k + a)
            (eval₂ PowerSeries.C (fun v ↦ genUpSer R (xShift0 R x 1) (etaSer η) i₁ 0 v - PowerSeries.C (U v))
                (shiftPolyBT U (topAt c R)) *
              eval₂ PowerSeries.C (fun v ↦ genUpSer R (xShift0 R x 1) (etaSer η) i₂ 0 v - PowerSeries.C (U v))
                (shiftPolyBT U (pderiv top4V R))) =
          eval (tauUp R b η i₁) H * eval (tauUp R b η i₂) L := by
        obtain ⟨hH_low, hH_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 1 one_ne_zero η i₁)
        obtain ⟨hL_low, hL_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd_coeff0 1 one_ne_zero η i₂)
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, a)]
        · rw [hH_k, hL_a, hd_coeff1 1 one_ne_zero η i₁, hd_coeff1 1 one_ne_zero η i₂]
        · rintro ⟨p, q⟩ hpq hne
          have hsum := Finset.mem_antidiagonal.mp hpq
          by_cases hp : p < k
          · rw [hH_low p hp, zero_mul]
          · have hq : q < a := by simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
            rw [hL_low q hq, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
      rw [hmul_ka i j, hmul_ka j i] at hcr
      exact hcr
    -- Step 2: Factor `G := gcd(H, L)` in the UFD `MvPolynomial (Vertex 4) K`!
    let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
    obtain ⟨H', L', hH_eq, hL_eq, hgcd_u⟩ := extract_gcd H L
    set G := gcd H L
    have hrel : IsRelPrime H' L' := gcd_isUnit_iff_isRelPrime.mp hgcd_u
    have hG_ne : G ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, zero_mul])
    have hH'_ne : H' ≠ 0 := fun h0 ↦ hHk_ne (by rw [hH_eq, h0, mul_zero])
    have hL'_ne : L' ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, mul_zero])
    obtain ⟨dG_H, dH', hdGH, hGhom, hH'hom⟩ :=
      isHomogeneous_of_mul_isHomogeneous hG_ne hH'_ne (by rw [← hH_eq]; exact hHhom)
    obtain ⟨dG_L, dL', hdGL, _, hL'hom⟩ :=
      isHomogeneous_of_mul_isHomogeneous hG_ne hL'_ne (by rw [← hL_eq]; exact hLhom)
    have hH'_MA (v : Vertex 4) : H'.degreeOf v ≤ 1 := by
      have h1 := hH_MA v; rw [hH_eq, degreeOf_mul_eq_aw3 v hG_ne hH'_ne] at h1; omega
    have hL'_MA (v : Vertex 4) : L'.degreeOf v ≤ 1 := by
      have h1 := hL_MA v; rw [hL_eq, degreeOf_mul_eq_aw3 v hG_ne hL'_ne] at h1; omega
    have hG_top : G.degreeOf top4V = 0 := by
      have h1 := hL_top; rw [hL_eq, degreeOf_mul_eq_aw3 top4V hG_ne hL'_ne] at h1; omega
    have hH'_top : H'.degreeOf top4V = 0 := by
      have h1 := hH_top; rw [hH_eq, degreeOf_mul_eq_aw3 top4V hG_ne hH'_ne] at h1; omega
    have hL'_top : L'.degreeOf top4V = 0 := by
      have h1 := hL_top; rw [hL_eq, degreeOf_mul_eq_aw3 top4V hG_ne hL'_ne] at h1; omega
    -- Step 3: `bot4V` and ALL FOUR `singV p` vanish in `H'` and `L'` (via `invariant_of_mem_kerImgClosure`)!
    have hdeg0_of_ker (v : Vertex 4)
        (hv_ker : (Pi.single v (1 : K) : Vertex 4 → K) ∈ kerImgClosure Finset.univ R b) :
        H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
      have hinv_HL : killVarBT v H * L = H * killVarBT v L := by
        refine MvPolynomial.funext fun w ↦ ?_
        rw [map_mul, map_mul, eval_killVarBT, eval_killVarBT]
        have he : (-w v) • (Pi.single v (1 : K) : Vertex 4 → K) ∈ kerImgClosure Finset.univ R b :=
          Submodule.smul_mem _ (-w v) hv_ker
        have h := invariant_of_mem_kerImgClosure b hL_ne hH_top_ev hL_top_ev hSURJ hpair he w
        have hupd : w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K) = update w v 0 := by
          funext u; by_cases hu : u = v
          · subst hu; simp [update_self]
          · simp [hu]
        rwa [hupd] at h
      have hinv_H'L' : killVarBT v H' * L' = H' * killVarBT v L' := by
        have hcancel : (killVarBT v G * G) * (killVarBT v H' * L' - H' * killVarBT v L') = 0 := by
          have hkH : killVarBT v H = killVarBT v G * killVarBT v H' := by
            rw [hH_eq]; unfold killVarBT; simp only [eval₂_mul]
          have hkL : killVarBT v L = killVarBT v G * killVarBT v L' := by
            rw [hL_eq]; unfold killVarBT; simp only [eval₂_mul]
          rw [hkH, hkL, hH_eq, hL_eq] at hinv_HL
          linear_combination hinv_HL
        by_cases hkG : killVarBT v G = 0
        · -- `killVarBT v G = 0` → `X v ∣ G`, so `G.degreeOf v ≥ 1` → `H'.degreeOf v = L'.degreeOf v = 0` directly!
          have hGv1 : 1 ≤ G.degreeOf v := by
            by_contra h0
            have hGv0 : G.degreeOf v = 0 := by omega
            have hkeq : killVarBT v G = G := by
              ext s; rw [coeff_killVarBT]; split_ifs with hs
              · rfl
              · by_contra hne
                have := monomial_le_degreeOf v (mem_support_iff.mpr (Ne.symm hne)); omega
            exact hG_ne (hkeq.symm.trans hkG)
          have hH'0 : H'.degreeOf v = 0 := by
            have h1 := hH_MA v; rw [hH_eq, degreeOf_mul_eq_aw3 v hG_ne hH'_ne] at h1; omega
          have hL'0 : L'.degreeOf v = 0 := by
            have h1 := hL_MA v; rw [hL_eq, degreeOf_mul_eq_aw3 v hG_ne hL'_ne] at h1; omega
          have hkH' : killVarBT v H' = H' := by
            ext s; rw [coeff_killVarBT]; split_ifs with hs
            · rfl
            · by_contra hne
              have := monomial_le_degreeOf v (mem_support_iff.mpr (Ne.symm hne)); omega
          have hkL' : killVarBT v L' = L' := by
            ext s; rw [coeff_killVarBT]; split_ifs with hs
            · rfl
            · by_contra hne
              have := monomial_le_degreeOf v (mem_support_iff.mpr (Ne.symm hne)); omega
          rw [hkH', hkL']
        · exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero hkG hG_ne))
      exact degreeOf_eq_zero_of_relPrime_killVarBT hH'_ne hL'_ne hrel v (hH'_MA v) (hL'_MA v) hinv_H'L'
    obtain ⟨hH'_bot, hL'_bot⟩ := hdeg0_of_ker bot4V hbot_ker
    have hH'_w1 (p : Fin 4) : H'.degreeOf (singV p) = 0 := (hdeg0_of_ker (singV p) (hsing_ker p)).1
    have hL'_w1 (p : Fin 4) : L'.degreeOf (singV p) = 0 := (hdeg0_of_ker (singV p) (hsing_ker p)).2
    -- Step 4: Restrict `H', L'` to `P_H, P_L : MvPolynomial (Fin 10) K` and get `Γ`-semi-invariance!
    set P_H := restrictW23 H'
    set P_L := restrictW23 L'
    have hH'_ren : rename w23V P_H = H' := rename_w23V_restrictW23 hH'_bot hH'_top hH'_w1
    have hL'_ren : rename w23V P_L = L' := rename_w23V_restrictW23 hL'_bot hL'_top hL'_w1
    have hPH_ne : P_H ≠ 0 := fun h0 ↦ hH'_ne (by rw [← hH'_ren, h0, map_zero])
    have hPL_ne : P_L ≠ 0 := fun h0 ↦ hL'_ne (by rw [← hL'_ren, h0, map_zero])
    have hPH_hom : P_H.IsHomogeneous dH' := isHomogeneous_of_rename_w23V (by rw [hH'_ren]; exact hH'hom)
    have hPL_hom : P_L.IsHomogeneous dL' := isHomogeneous_of_rename_w23V (by rw [hL'_ren]; exact hL'hom)
    have hPH_MA (k' : Fin 10) : P_H.degreeOf k' ≤ 1 := by
      rw [← degreeOf_rename_w23V, hH'_ren]; exact hH'_MA (w23V k')
    have hPL_MA (k' : Fin 10) : P_L.degreeOf k' ≤ 1 := by
      rw [← degreeOf_rename_w23V, hL'_ren]; exact hL'_MA (w23V k')
    have hrel10 : IsRelPrime P_H P_L := by
      intro D hDH hDL
      have hD_H' : rename w23V D ∣ H' := by
        obtain ⟨M, hM⟩ := hDH; exact ⟨rename w23V M, by rw [← map_mul, ← hM, hH'_ren]⟩
      have hD_L' : rename w23V D ∣ L' := by
        obtain ⟨M, hM⟩ := hDL; exact ⟨rename w23V M, by rw [← map_mul, ← hM, hL'_ren]⟩
      have hu := hrel hD_H' hD_L'
      obtain ⟨W, hW⟩ := hu.exists_right_inv
      refine isUnit_iff_exists_inv.mpr ⟨restrictW23 W, ?_⟩
      have h1 := congrArg restrictW23 hW
      have hmul_r : restrictW23 (rename w23V D * W) = restrictW23 (rename w23V D) * restrictW23 W := by
        unfold restrictW23; exact eval₂_mul _ _
      have hone_r : restrictW23 (1 : MvPolynomial (Vertex 4) K) = 1 := by
        unfold restrictW23; exact eval₂_one _ _
      rw [hmul_r, hone_r, restrictW23_rename_w23V] at h1; exact h1
    -- `P_H(A_i z) * P_L(A_0 z) = P_H(A_0 z) * P_L(A_i z)` in `MvPolynomial (Fin 10) K`!
    have hcross10 (i : Fin 5) :
        aeval (A10Poly g i) P_H * aeval (A10Poly g 0) P_L =
          aeval (A10Poly g 0) P_H * aeval (A10Poly g i) P_L := by
      -- First cancel `G(tauUp R b η i) * G(tauUp R b η 0)` in `MvPolynomial (Vertex 5) K`!
      have hG_poly_ne (m : Fin 5) : aeval (tauUpPoly R b m) G ≠ 0 := by
        obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
        obtain ⟨η, hη⟩ := hSURJ m (Finset.mem_univ m) w
        intro h0
        have hev := congrArg (MvPolynomial.eval η) h0
        rw [map_zero, AllW3Shared.eval_aeval_aw3] at hev
        have hτ_eq : (fun v ↦ eval η (tauUpPoly R b m v)) = tauUp R b η m :=
          funext fun v ↦ eval_tauUpPoly R b η m v
        rw [hτ_eq] at hev
        have hG_top_ev (w₁ w₂ : Vertex 4 → K) (hag : ∀ v, v ≠ top4V → w₁ v = w₂ v) :
            eval w₁ G = eval w₂ G := by
          rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
          congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
          by_cases hvt : v = top4V
          · subst hvt; have := monomial_le_degreeOf top4V hs; rw [hG_top] at this
            have h0 : s top4V = 0 := by omega
            rw [h0, pow_zero, pow_zero]
          · rw [hag v hvt]
        rw [hG_top_ev (tauUp R b η m) w hη] at hev
        exact hw hev
      have hH'L'_poly :
          aeval (tauUpPoly R b i) H' * aeval (tauUpPoly R b 0) L' =
            aeval (tauUpPoly R b 0) H' * aeval (tauUpPoly R b i) L' := by
        have hfull : (aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b 0) G) *
            (aeval (tauUpPoly R b i) H' * aeval (tauUpPoly R b 0) L' -
              aeval (tauUpPoly R b 0) H' * aeval (tauUpPoly R b i) L') = 0 := by
          refine MvPolynomial.funext fun η ↦ ?_
          simp only [map_zero, map_mul, map_sub, AllW3Shared.eval_aeval_aw3, eval_tauUpPoly]
          have hp := hpair i (Finset.mem_univ i) 0 (Finset.mem_univ 0) η
          rw [hH_eq, hL_eq] at hp
          simp only [map_mul] at hp
          linear_combination hp
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfull).resolve_left (mul_ne_zero (hG_poly_ne i) (hG_poly_ne 0)))
      refine MvPolynomial.funext fun z ↦ ?_
      have hev := congrArg (MvPolynomial.eval (embedEdge z)) hH'L'_poly
      simp only [map_mul, AllW3Shared.eval_aeval_aw3, eval_tauUpPoly,
        tauUp_embedEdge_eq R b (fun _ ↦ 0) g hW23 z, ← eval_restrictW23] at hev
      simp only [map_mul, eval_aeval_A10Poly]
      exact hev
    -- Invertibility of `A10Poly g 0` preserves `IsRelPrime` → `aeval (A10Poly g i) P_L = C (c i) * aeval (A10Poly g 0) P_L`!
    have hrel0 : IsRelPrime (aeval (A10Poly g 0) P_H) (aeval (A10Poly g 0) P_L) := by
      intro D hDH hDL
      have hDH' : aeval (A10InvPoly g 0) D ∣ P_H := by
        obtain ⟨M, hM⟩ := hDH
        refine ⟨aeval (A10InvPoly g 0) M, ?_⟩
        have h1 := congrArg (aeval (A10InvPoly g 0)) hM
        rw [aeval_A10InvPoly_A10Poly hg_ne 0, map_mul] at h1; exact h1
      have hDL' : aeval (A10InvPoly g 0) D ∣ P_L := by
        obtain ⟨M, hM⟩ := hDL
        refine ⟨aeval (A10InvPoly g 0) M, ?_⟩
        have h1 := congrArg (aeval (A10InvPoly g 0)) hM
        rw [aeval_A10InvPoly_A10Poly hg_ne 0, map_mul] at h1; exact h1
      obtain ⟨W, hW⟩ := (hrel10 hDH' hDL').exists_right_inv
      refine isUnit_iff_exists_inv.mpr ⟨aeval (A10Poly g 0) W, ?_⟩
      have h1 := congrArg (aeval (A10Poly g 0)) hW
      rw [map_mul, map_one, aeval_A10Poly_A10InvPoly hg_ne 0] at h1; exact h1
    have hA_hom (i : Fin 5) (P : MvPolynomial (Fin 10) K) (d : ℕ) (hP : P.IsHomogeneous d) :
        (aeval (A10Poly g i) P).IsHomogeneous d := by
      have hlin (k' : Fin 10) : (A10Poly g i k').IsHomogeneous 1 := by
        unfold A10Poly linPoly10
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
        have hX : (X j : MvPolynomial (Fin 10) K).IsHomogeneous 1 := isHomogeneous_X K j
        have hC : (C (A10Mat g i (e10 j) k') : MvPolynomial (Fin 10) K).IsHomogeneous 0 := isHomogeneous_C _ _
        simpa using hC.mul hX
      rw [MvPolynomial.as_sum P, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
      have hsd : s.sum (fun _ e ↦ e) = d := AllW3Shared.isHomog_sum_eq_aw3 hP (Finsupp.mem_support_iff.mp hs)
      rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      have hprod : (∏ j ∈ s.support, A10Poly g i j ^ s j).IsHomogeneous d := by
        rw [← hsd, Finsupp.sum]
        have : ∀ S : Finset (Fin 10), (∏ j ∈ S, A10Poly g i j ^ s j).IsHomogeneous (∑ j ∈ S, s j) := by
          intro S; induction S using Finset.induction with
          | empty => simp [isHomogeneous_one]
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            have hpow : (A10Poly g i a ^ s a).IsHomogeneous (s a) := by
              simpa using (hlin a).pow (s a)
            exact hpow.mul ih
        exact this s.support
      simpa using (isHomogeneous_C _ (P.coeff s)).mul hprod
    have hA0L_ne : aeval (A10Poly g 0) P_L ≠ 0 := fun h0 ↦ hPL_ne (by
      have := congrArg (aeval (A10InvPoly g 0)) h0
      rwa [aeval_A10InvPoly_A10Poly hg_ne 0, map_zero] at this)
    have hsemi_ex (i : Fin 5) : ∃ ci : K, ci ≠ 0 ∧
        aeval (A10Poly g i) P_L = C ci * aeval (A10Poly g 0) P_L ∧
        aeval (A10Poly g i) P_H = C ci * aeval (A10Poly g 0) P_H := by
      have hdvd : aeval (A10Poly g 0) P_L ∣ aeval (A10Poly g i) P_L :=
        hrel0.symm.dvd_of_dvd_mul_left ⟨aeval (A10Poly g i) P_H, by
          rw [mul_comm (aeval (A10Poly g 0) P_L)]; exact (hcross10 i).symm⟩
      obtain ⟨Q_i, hQi⟩ := hdvd
      have hAiL_ne : aeval (A10Poly g i) P_L ≠ 0 := fun h0 ↦ hPL_ne (by
        have := congrArg (aeval (A10InvPoly g i)) h0
        rwa [aeval_A10InvPoly_A10Poly hg_ne i, map_zero] at this)
      have hQi_ne : Q_i ≠ 0 := fun h0 ↦ hAiL_ne (by rw [hQi, h0, mul_zero])
      obtain ⟨d0, dQ, hdsum, hd0_hom, hdQ_hom⟩ :=
        isHomogeneous_of_mul_isHomogeneous hA0L_ne hQi_ne (by rw [← hQi]; exact hA_hom i P_L dL' hPL_hom)
      have hd0_eq : d0 = dL' := by
        obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hA0L_ne
        have h1 := AllW3Shared.isHomog_sum_eq_aw3 hd0_hom (Finsupp.mem_support_iff.mp hs)
        have h2 := AllW3Shared.isHomog_sum_eq_aw3 (hA_hom 0 P_L dL' hPL_hom) (Finsupp.mem_support_iff.mp hs)
        exact h1.symm.trans h2
      have hdQ0 : dQ = 0 := by omega
      rw [hdQ0] at hdQ_hom
      have hQi_C := eq_C_of_isHomogeneous_zero hdQ_hom
      set ci := Q_i.coeff 0
      have hci_ne : ci ≠ 0 := fun h0 ↦ hQi_ne (by rw [hQi_C, h0, map_zero])
      have hL_eq_i : aeval (A10Poly g i) P_L = C ci * aeval (A10Poly g 0) P_L := by
        rw [hQi, hQi_C, mul_comm]
      have hH_eq_i : aeval (A10Poly g i) P_H = C ci * aeval (A10Poly g 0) P_H := by
        have hc' := hcross10 i
        rw [hL_eq_i] at hc'
        have hsub : (aeval (A10Poly g i) P_H - C ci * aeval (A10Poly g 0) P_H) *
            aeval (A10Poly g 0) P_L = 0 := by linear_combination hc'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hA0L_ne)
      exact ⟨ci, hci_ne, hL_eq_i, hH_eq_i⟩
    choose c_fac hc_ne hsemi_L hsemi_H using hsemi_ex
    -- Step 5: Classify BOTH `P_H` and `P_L` via `multiaffine_gamma_semiInv_classify`!
    have hcls_H := multiaffine_gamma_semiInv_classify hg_ne hsum_ne hPH_ne hPH_hom hPH_MA hc_ne hsemi_H
    have hcls_L := multiaffine_gamma_semiInv_classify hg_ne hsum_ne hPL_ne hPL_hom hPL_MA hc_ne hsemi_L
    -- Step 6: Order-`(k + a + r - 1)` `Dr` identity via `s = 1` vs `s = -1`!
    have hDr_pair : ∀ (i j : Fin 5) (η : Vertex 5 → K),
        ∑ q : Fin 4,
          (eval (tauUp R b η j) L * eval (tauUp R b η i) (pderiv (lagW3 q) H) -
            eval (tauUp R b η j) H * eval (tauUp R b η i) (pderiv (lagW3 q) L)) *
          eval (lowEta η (i.succAbove q)) Dr =
        ∑ q : Fin 4,
          (eval (tauUp R b η i) L * eval (tauUp R b η j) (pderiv (lagW3 q) H) -
            eval (tauUp R b η i) H * eval (tauUp R b η j) (pderiv (lagW3 q) L)) *
          eval (lowEta η (j.succAbove q)) Dr := by
      intro i j η
      have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
      let d_s (s : K) (m : Fin 5) (v : Vertex 4) : PowerSeries K :=
        genUpSer R (xShift0 R x s) (etaSer η) m 0 v - PowerSeries.C (U v)
      let d_inf (m : Fin 5) (v : Vertex 4) : PowerSeries K :=
        infUpSer R x (etaSer η) m 0 v - PowerSeries.C (U v)
      have hlow_eq (m : Fin 5) :
          (fun v : Vertex 4 ↦ if hv : v ≠ top4V then
            PowerSeries.coeff 1 (etaSer η ⟨Fin.insertNth m false v, lower4_of_ne_top m hv⟩) else 0) =
          lowEta η m := by
        funext v; unfold lowEta etaSer; by_cases hv : v = top4V <;> simp [hv]
      have hd_lt (s : K) (hs : s ≠ 0) (m : Fin 5) (v : Vertex 4) (n : ℕ) (hn : n < r) :
          PowerSeries.coeff n (d_s s m v) = PowerSeries.coeff n (d_inf m v) := by
        dsimp only [d_s, d_inf]; rw [map_sub, map_sub]; congr 1
        unfold genUpSer infUpSer
        split_ifs with hlt4 heq4
        · have hne0 : Cube.weight (Fin.insertNth m true v : Vertex 5) ≠ 0 := by
            have : Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1 := by revert m v; decide
            omega
          rw [oneStepBg5_xShift0_eq R x s ⟨Fin.insertNth m true v, hlt4⟩ hne0]
        · exact (coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van hs hu0 _).1 n hn
        · rfl
      have hd_inf0 (m : Fin 5) (v : Vertex 4) : PowerSeries.coeff 0 (d_inf m v) = 0 := by
        rw [← hd_lt 1 one_ne_zero m v 0 (by omega)]; exact hd_coeff0 1 one_ne_zero η m v
      have hd_inf1 (m : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (d_inf m v)) = tauUp R b η m := by
        funext v
        rw [← hd_lt 1 one_ne_zero m v 1 (by omega)]
        exact congrFun (hd_coeff1 1 one_ne_zero η m) v
      have hd_r (s : K) (hs : s ≠ 0) (m : Fin 5) (v : Vertex 4) :
          PowerSeries.coeff r (d_s s m v) - PowerSeries.coeff r (d_inf m v) =
            if Cube.weight v = 3 then
              -(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
                eval (lowEta η (missCoord (Fin.insertNth m true v))) Dr)
            else 0 := by
        dsimp only [d_s, d_inf]
        have hsub : PowerSeries.coeff r (genUpSer R (xShift0 R x s) (etaSer η) m 0 v - PowerSeries.C (U v)) -
            PowerSeries.coeff r (infUpSer R x (etaSer η) m 0 v - PowerSeries.C (U v)) =
            PowerSeries.coeff r (genUpSer R (xShift0 R x s) (etaSer η) m 0 v) -
            PowerSeries.coeff r (infUpSer R x (etaSer η) m 0 v) := by simp only [map_sub]; ring
        rw [hsub]; unfold genUpSer infUpSer
        have hwt : Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1 :=
          (by decide : ∀ (m : Fin 5) (v : Vertex 4),
            Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1) m v
        by_cases hw3 : Cube.weight v = 3
        · have hlt4 : ¬ Cube.weight (Fin.insertNth m true v : Vertex 5) < 4 := by omega
          have heq4 : Cube.weight (Fin.insertNth m true v : Vertex 5) = 4 := by omega
          rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4, ite_eq_left hw3]
          have hcr := (coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van hs hu0
            (missCoord (Fin.insertNth m true v))).2
          rw [hlow_eq] at hcr; linear_combination hcr
        · rw [ite_eq_right hw3]
          have hle4 : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
          by_cases hlt4 : Cube.weight (Fin.insertNth m true v : Vertex 5) < 4
          · have hne0 : Cube.weight (Fin.insertNth m true v : Vertex 5) ≠ 0 := by omega
            rw [dite_eq_left hlt4, dite_eq_left hlt4,
              oneStepBg5_xShift0_eq R x s ⟨Fin.insertNth m true v, hlt4⟩ hne0, sub_self]
          · have heq4 : Cube.weight (Fin.insertNth m true v : Vertex 5) ≠ 4 := by omega
            rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_right heq4, ite_eq_right heq4, sub_self]
      let SH (m : Fin 5) : K :=
        ∑ q : Fin 4, eval (tauUp R b η m) (pderiv (lagW3 q) H) * eval (lowEta η (m.succAbove q)) Dr
      let SL (m : Fin 5) : K :=
        ∑ q : Fin 4, eval (tauUp R b η m) (pderiv (lagW3 q) L) * eval (lowEta η (m.succAbove q)) Dr
      have hsum_w3 (m : Fin 5) (s : K) (hs : s ≠ 0) (F : MvPolynomial (Vertex 4) K) :
          (∑ v : Vertex 4, eval (tauUp R b η m) (pderiv v F) *
            (PowerSeries.coeff r (d_s s m v) - PowerSeries.coeff r (d_inf m v))) =
          -(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
            ∑ q : Fin 4, eval (tauUp R b η m) (pderiv (lagW3 q) F) *
              eval (lowEta η (m.succAbove q)) Dr) := by
        have hfilt :
            (∑ v : Vertex 4, eval (tauUp R b η m) (pderiv v F) *
              (PowerSeries.coeff r (d_s s m v) - PowerSeries.coeff r (d_inf m v))) =
            ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3),
              eval (tauUp R b η m) (pderiv v F) *
                (-(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
                  eval (lowEta η (missCoord (Fin.insertNth m true v))) Dr)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hd_r s hs m v]; split_ifs <;> simp
        rw [hfilt]
        have hset : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) =
            Finset.image lagW3 Finset.univ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          revert v; decide
        rw [hset, Finset.sum_image (fun a' _ b' _ hab ↦ by revert a' b' hab; decide),
          Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hmiss : missCoord (Fin.insertNth m true (lagW3 q)) = m.succAbove q :=
          (by decide : ∀ (m : Fin 5) (q : Fin 4),
            missCoord (Fin.insertNth m true (lagW3 q)) = m.succAbove q) m q
        rw [hmiss]; ring
      have hprod_diff (s : K) (hs : s ≠ 0) (i₁ i₂ : Fin 5) :
          PowerSeries.coeff (k + a + r - 1)
            (eval₂ PowerSeries.C (d_s s i₁) (shiftPolyBT U (topAt c R)) *
              eval₂ PowerSeries.C (d_s s i₂) (shiftPolyBT U (pderiv top4V R))) -
          PowerSeries.coeff (k + a + r - 1)
            (eval₂ PowerSeries.C (d_inf i₁) (shiftPolyBT U (topAt c R)) *
              eval₂ PowerSeries.C (d_inf i₂) (shiftPolyBT U (pderiv top4V R))) =
          -(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
            (SH i₁ * eval (tauUp R b η i₂) L + eval (tauUp R b η i₁) H * SL i₂)) := by
        obtain ⟨hH_lt, hH_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (topAt c R)) hk1 hr2 hk_lt
          (hd_coeff0 s hs η i₁) (hd_inf0 i₁) (hd_lt s hs i₁)
        obtain ⟨hL_lt, hL_top_d⟩ := coeff_eval₂_PS_diff_minOrder (shiftPolyBT U (pderiv top4V R)) ha1 hr2 ha_lt
          (hd_coeff0 s hs η i₂) (hd_inf0 i₂) (hd_lt s hs i₂)
        obtain ⟨hHs_low, hHs_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 s hs η i₁)
        obtain ⟨hHi_low, hHi_k⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_inf0 i₁)
        obtain ⟨hLs_low, hLs_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd_coeff0 s hs η i₂)
        obtain ⟨hLi_low, hLi_a⟩ := coeff_eval₂_PS_of_minOrder ha_lt (hd_inf0 i₂)
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
        have hpair_mem1 : (k + r - 1, a) ∈ Finset.antidiagonal (k + a + r - 1) :=
          Finset.mem_antidiagonal.mpr (by omega)
        have hpair_mem2 : (k, a + r - 1) ∈ Finset.antidiagonal (k + a + r - 1) :=
          Finset.mem_antidiagonal.mpr (by omega)
        have hpair_ne : (k + r - 1, a) ≠ (k, a + r - 1) := fun h ↦ by
          have := congrArg Prod.fst h; dsimp only at this; omega
        have hsub_pair : ({(k + r - 1, a), (k, a + r - 1)} : Finset (ℕ × ℕ)) ⊆
            Finset.antidiagonal (k + a + r - 1) := by
          intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
          · exact hpair_mem1
          · rw [Finset.mem_singleton.mp hp]; exact hpair_mem2
        rw [← Finset.sum_sdiff hsub_pair]
        have hsdiff0 : ∑ p ∈ Finset.antidiagonal (k + a + r - 1) \ {(k + r - 1, a), (k, a + r - 1)},
            (PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_s s i₁) (shiftPolyBT U (topAt c R))) *
                PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_s s i₂) (shiftPolyBT U (pderiv top4V R))) -
              PowerSeries.coeff p.1 (eval₂ PowerSeries.C (d_inf i₁) (shiftPolyBT U (topAt c R))) *
                PowerSeries.coeff p.2 (eval₂ PowerSeries.C (d_inf i₂) (shiftPolyBT U (pderiv top4V R)))) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          rcases p with ⟨p₁, p₂⟩; dsimp only at hp ⊢
          by_cases hp1 : p₁ < k
          · rw [hHs_low p₁ hp1, hHi_low p₁ hp1, zero_mul, zero_mul, sub_self]
          · by_cases hp2 : p₂ < a
            · rw [hLs_low p₂ hp2, hLi_low p₂ hp2, mul_zero, mul_zero, sub_self]
            · have hp1_lt : p₁ < k + r - 1 := by
                by_contra hge
                have hp2_eq : p₂ = a := by omega
                have hp1_eq : p₁ = k + r - 1 := by omega
                exact hp.2.1 (Prod.ext hp1_eq hp2_eq)
              have hp2_lt : p₂ < a + r - 1 := by
                by_contra hge
                have hp1_eq : p₁ = k := by omega
                have hp2_eq : p₂ = a + r - 1 := by omega
                exact hp.2.2 (Prod.ext hp1_eq hp2_eq)
              rw [hH_lt p₁ hp1_lt, hL_lt p₂ hp2_lt, sub_self]
        rw [hsdiff0, zero_add, Finset.sum_pair hpair_ne]
        rw [hLs_a, hLi_a, hHs_k, hHi_k, hd_coeff1 s hs η i₁, hd_coeff1 s hs η i₂,
          hd_inf1 i₁, hd_inf1 i₂, ← sub_mul, ← mul_sub, hH_top_d, hL_top_d,
          hd_inf1 i₁, hd_inf1 i₂, hsum_w3 i₁ s hs H, hsum_w3 i₂ s hs L]
        dsimp only [SH, SL]; ring
      have h1 := congrArg (PowerSeries.coeff (k + a + r - 1)) (hcross_topAt c 1 one_ne_zero η i j)
      have hm1 := congrArg (PowerSeries.coeff (k + a + r - 1))
        (hcross_topAt c (-1) (neg_ne_zero.mpr one_ne_zero) η i j)
      have hd1_ij := hprod_diff 1 one_ne_zero i j
      have hd1_ji := hprod_diff 1 one_ne_zero j i
      have hdm1_ij := hprod_diff (-1) (neg_ne_zero.mpr one_ne_zero) i j
      have hdm1_ji := hprod_diff (-1) (neg_ne_zero.mpr one_ne_zero) j i
      have hcomb : (2 : K) * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
          ((SH i * eval (tauUp R b η j) L + eval (tauUp R b η i) H * SL j) -
            (SH j * eval (tauUp R b η i) L + eval (tauUp R b η j) H * SL i)) = 0 := by
        simp only [inv_one, inv_neg] at hd1_ij hd1_ji hdm1_ij hdm1_ji
        linear_combination (hd1_ij - hd1_ji - h1) - (hdm1_ij - hdm1_ji - hm1)
      have hnz : (2 : K) * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ ≠ 0 :=
        mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 2 hαx))
      have heq_S : SH i * eval (tauUp R b η j) L - SL i * eval (tauUp R b η j) H =
          SH j * eval (tauUp R b η i) L - SL j * eval (tauUp R b η i) H := by
        have h0 := (mul_eq_zero.mp hcomb).resolve_left hnz
        linear_combination h0
      dsimp only [SH, SL] at heq_S
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
        Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib] at heq_S
      have hcongr (i₁ i₂ : Fin 5) :
          ∑ q : Fin 4,
            (eval (tauUp R b η i₁) (pderiv (lagW3 q) H) * eval (lowEta η (i₁.succAbove q)) Dr *
                eval (tauUp R b η i₂) L -
              eval (tauUp R b η i₁) (pderiv (lagW3 q) L) * eval (lowEta η (i₁.succAbove q)) Dr *
                eval (tauUp R b η i₂) H) =
          ∑ q : Fin 4,
            (eval (tauUp R b η i₂) L * eval (tauUp R b η i₁) (pderiv (lagW3 q) H) -
              eval (tauUp R b η i₂) H * eval (tauUp R b η i₁) (pderiv (lagW3 q) L)) *
            eval (lowEta η (i₁.succAbove q)) Dr :=
        Finset.sum_congr rfl fun q _ ↦ by ring
      rwa [hcongr i j, hcongr j i] at heq_S
    -- Step 7: Cancel `G(tauUp R b η i) * G(tauUp R b η j)` from `hDr_pair` when `c_i = 1`!
    have hDr_reduced (hc1 : ∀ m : Fin 5, aeval (A10Poly g m) P_H = aeval (A10Poly g 0) P_H ∧
        aeval (A10Poly g m) P_L = aeval (A10Poly g 0) P_L) :
        ∀ (i j : Fin 5) (η : Vertex 5 → K),
          ∑ q : Fin 4,
            eval (A10Mat g i (fun k' ↦ η (edgeV k')))
                (P_L * pderiv ⟨q.1 + 6, by omega⟩ P_H - P_H * pderiv ⟨q.1 + 6, by omega⟩ P_L) *
              eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) Dr =
          ∑ q : Fin 4,
            eval (A10Mat g j (fun k' ↦ η (edgeV k')))
                (P_L * pderiv ⟨q.1 + 6, by omega⟩ P_H - P_H * pderiv ⟨q.1 + 6, by omega⟩ P_L) *
              eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) Dr := by
      intro i j
      -- Express `eval (tauUp R b η m) H'` = `eval (A10Mat g m z) P_H` for ALL `η : Vertex 5 → K`!
      have htau_w23 (η : Vertex 5 → K) (m : Fin 5) (k' : Fin 10) :
          tauUp R b η m (w23V k') = A10Mat g m (fun idx ↦ η (edgeV idx)) k' := by
        have h := tauUp_embedEdge_eq R b (fun _ ↦ 0) g hW23 (fun idx ↦ η (edgeV idx)) m
        have hk' := congrFun h (w23V k')
        rw [embed10_apply_w23V] at hk'
        rw [← hk']
        by_cases hk6 : k'.1 < 6
        · set r' : Fin 6 := ⟨k'.1, hk6⟩
          have hw : w23V k' = w2V r' := by fin_cases k' <;> dsimp only at hk6 ⊢ <;> first | rfl | omega
          rw [hw]
          have hle2 : Cube.weight (w2V r') ≤ 2 := by rw [wt_w2V]
          have hlt4 : Cube.weight (Fin.insertNth m true (w2V r') : Vertex 5) < 4 :=
            (by decide : ∀ (m : Fin 5) (r' : Fin 6),
              Cube.weight (Fin.insertNth m true (w2V r') : Vertex 5) < 4) m r'
          unfold tauUp; rw [ite_eq_left hlt4, ite_eq_left hlt4]
          have hins : ∃ idx : Fin 10, Fin.insertNth m true (w2V r') = edgeV idx :=
            (by decide : ∀ (m : Fin 5) (r' : Fin 6),
              ∃ idx : Fin 10, Fin.insertNth m true (w2V r') = edgeV idx) m r'
          obtain ⟨idx, hidx⟩ := hins
          rw [hidx, embedEdge_apply_edgeV]
        · set q' : Fin 4 := ⟨k'.1 - 6, by omega⟩
          have hw : w23V k' = lagW3 q' := by fin_cases k' <;> dsimp only at hk6 ⊢ <;> first | rfl | omega
          rw [hw, hW23_simp, hW23_simp]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [ins_false_lagW3_eq_edgeV, embedEdge_apply_edgeV]
      have hev_H' (η : Vertex 5 → K) (m : Fin 5) :
          eval (tauUp R b η m) H' = eval (A10Mat g m (fun idx ↦ η (edgeV idx))) P_H := by
        rw [← hH'_ren, eval_rename]; exact congrArg (fun f ↦ eval f P_H) (funext (htau_w23 η m))
      have hev_L' (η : Vertex 5 → K) (m : Fin 5) :
          eval (tauUp R b η m) L' = eval (A10Mat g m (fun idx ↦ η (edgeV idx))) P_L := by
        rw [← hL'_ren, eval_rename]; exact congrArg (fun f ↦ eval f P_L) (funext (htau_w23 η m))
      have hev_pH' (η : Vertex 5 → K) (m : Fin 5) (q : Fin 4) :
          eval (tauUp R b η m) (pderiv (lagW3 q) H') =
            eval (A10Mat g m (fun idx ↦ η (edgeV idx))) (pderiv ⟨q.1 + 6, by omega⟩ P_H) := by
        have hq : lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := by fin_cases q <;> rfl
        rw [← hH'_ren, hq, pderiv_rename_w23V, eval_rename]
        exact congrArg (fun f ↦ MvPolynomial.eval f _) (funext (htau_w23 η m))
      have hev_pL' (η : Vertex 5 → K) (m : Fin 5) (q : Fin 4) :
          eval (tauUp R b η m) (pderiv (lagW3 q) L') =
            eval (A10Mat g m (fun idx ↦ η (edgeV idx))) (pderiv ⟨q.1 + 6, by omega⟩ P_L) := by
        have hq : lagW3 q = w23V ⟨q.1 + 6, by omega⟩ := by fin_cases q <;> rfl
        rw [← hL'_ren, hq, pderiv_rename_w23V, eval_rename]
        exact congrArg (fun f ↦ MvPolynomial.eval f _) (funext (htau_w23 η m))
      -- Also `eval (lowEta η m) Dr = eval (fun v ↦ η (Fin.insertNth m false v)) Dr` (since `Dr` is `top4V`-free)!
      have hDr_low (η : Vertex 5 → K) (m : Fin 5) :
          eval (lowEta η m) Dr = eval (fun v ↦ η (Fin.insertNth m false v)) Dr := by
        have hk : killVarBT top4V Dr = Dr := by
          ext s; rw [coeff_killVarBT]; split_ifs with hs
          · rfl
          · by_contra hne
            have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne)); omega
        rw [← hk, eval_killVarBT, eval_killVarBT]
        refine congrArg (fun f ↦ MvPolynomial.eval f Dr) (funext fun v ↦ ?_)
        by_cases hv : v = top4V
        · subst hv; simp [update_self]
        · rw [update_of_ne hv, update_of_ne hv]; unfold lowEta; rw [ite_eq_right hv]
      -- Now form the polynomial identity in `MvPolynomial (Vertex 5) K` and cancel `G(τ_i) * G(τ_j) ≠ 0`!
      let D10 : Fin 4 → MvPolynomial (Fin 10) K := fun q ↦
        P_L * pderiv ⟨q.1 + 6, by omega⟩ P_H - P_H * pderiv ⟨q.1 + 6, by omega⟩ P_L
      let mkSum (m : Fin 5) : MvPolynomial (Vertex 5) K :=
        ∑ q : Fin 4,
          aeval (fun k' ↦ aeval (fun idx ↦ (X (edgeV idx) : MvPolynomial (Vertex 5) K)) (A10Poly g m k')) (D10 q) *
          aeval (fun v ↦ (X (Fin.insertNth (m.succAbove q) false v) : MvPolynomial (Vertex 5) K)) Dr
      have hmk_eval (m : Fin 5) (η : Vertex 5 → K) :
          eval η (mkSum m) =
            ∑ q : Fin 4,
              eval (A10Mat g m (fun idx ↦ η (edgeV idx))) (D10 q) *
                eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr := by
        dsimp only [mkSum]
        simp only [map_sum, map_mul, AllW3Shared.eval_aeval_aw3]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        congr 1
        · refine congrArg (fun f ↦ MvPolynomial.eval f (D10 q)) (funext fun k' ↦ ?_)
          have h1 := eval_aeval_A10Poly g m (X k') (fun idx ↦ η (edgeV idx))
          simp only [aeval_X, eval_X] at h1
          simp only [eval_X]; exact h1
        · exact congrArg (fun f ↦ MvPolynomial.eval f Dr) (funext fun v ↦ by simp)
      have hG_poly_ne (m : Fin 5) : aeval (tauUpPoly R b m) G ≠ 0 := by
        obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
        obtain ⟨η, hη⟩ := hSURJ m (Finset.mem_univ m) w
        intro h0
        have hev := congrArg (MvPolynomial.eval η) h0
        rw [map_zero, AllW3Shared.eval_aeval_aw3] at hev
        have hτ_eq : (fun v ↦ eval η (tauUpPoly R b m v)) = tauUp R b η m :=
          funext fun v ↦ eval_tauUpPoly R b η m v
        rw [hτ_eq] at hev
        have hG_top_ev : eval (tauUp R b η m) G = eval w G := by
          rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
          congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
          by_cases hvt : v = top4V
          · subst hvt; have hle := monomial_le_degreeOf top4V hs; rw [hG_top] at hle
            rw [Nat.eq_zero_of_le_zero hle, pow_zero, pow_zero]
          · rw [hη v hvt]
        rw [hG_top_ev] at hev; exact hw hev
      have hpoly_eq : mkSum i = mkSum j := by
        have hmul0 : (aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b j) G) * (mkSum i - mkSum j) = 0 := by
          refine MvPolynomial.funext fun η ↦ ?_
          rw [map_zero, map_mul, map_mul, map_sub, hmk_eval i η, hmk_eval j η]
          have hGi : eval η (aeval (tauUpPoly R b i) G) = eval (tauUp R b η i) G := by
            rw [AllW3Shared.eval_aeval_aw3]
            exact congrArg (fun f ↦ MvPolynomial.eval f G) (funext fun v ↦ eval_tauUpPoly R b η i v)
          have hGj : eval η (aeval (tauUpPoly R b j) G) = eval (tauUp R b η j) G := by
            rw [AllW3Shared.eval_aeval_aw3]
            exact congrArg (fun f ↦ MvPolynomial.eval f G) (funext fun v ↦ eval_tauUpPoly R b η j v)
          rw [hGi, hGj]
          have hH'_eq : eval (tauUp R b η j) H' = eval (tauUp R b η i) H' := by
            rw [hev_H' η j, hev_H' η i, ← eval_aeval_A10Poly, ← eval_aeval_A10Poly,
              (hc1 j).1, (hc1 i).1]
          have hL'_eq : eval (tauUp R b η j) L' = eval (tauUp R b η i) L' := by
            rw [hev_L' η j, hev_L' η i, ← eval_aeval_A10Poly, ← eval_aeval_A10Poly,
              (hc1 j).2, (hc1 i).2]
          have hterm_eq (i₁ i₂ : Fin 5) (hH'12 : eval (tauUp R b η i₂) H' = eval (tauUp R b η i₁) H')
              (hL'12 : eval (tauUp R b η i₂) L' = eval (tauUp R b η i₁) L') :
              eval (tauUp R b η i₁) G * eval (tauUp R b η i₂) G *
                (∑ q : Fin 4,
                  eval (A10Mat g i₁ (fun idx ↦ η (edgeV idx))) (D10 q) *
                    eval (fun v ↦ η (Fin.insertNth (i₁.succAbove q) false v)) Dr) =
              ∑ q : Fin 4,
                (eval (tauUp R b η i₂) L * eval (tauUp R b η i₁) (pderiv (lagW3 q) H) -
                  eval (tauUp R b η i₂) H * eval (tauUp R b η i₁) (pderiv (lagW3 q) L)) *
                eval (lowEta η (i₁.succAbove q)) Dr := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [hDr_low η (i₁.succAbove q), hH_eq, hL_eq]
            simp only [pderiv_mul, map_add, map_mul, map_sub, D10]
            rw [← hev_H' η i₁, ← hev_L' η i₁, ← hev_pH' η i₁ q, ← hev_pL' η i₁ q, hH'12, hL'12]
            ring
          have hL_side := hterm_eq i j hH'_eq hL'_eq
          have hR_side := hterm_eq j i hH'_eq.symm hL'_eq.symm
          have hdp := hDr_pair i j η
          linear_combination hL_side - hR_side + hdp
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero (hG_poly_ne i) (hG_poly_ne j)))
      intro η
      have hev := congrArg (MvPolynomial.eval η) hpoly_eq
      rwa [hmk_eval i η, hmk_eval j η] at hev
    -- Helper: `P1Poly g` and `P2Poly g₀` are strictly `A_i`-invariant (`c_i = 1`)!
    have hP1_inv (m : Fin 5) : aeval (A10Poly g m) (P1Poly g) = aeval (A10Poly g 0) (P1Poly g) := by
      refine MvPolynomial.funext fun z ↦ ?_
      rw [eval_aeval_A10Poly, eval_aeval_A10Poly]
      unfold P1Poly
      simp only [map_sum, map_mul, eval_C, eval_X, uCov10_dot_A10Mat]
    have hP2_inv {g₀ : K} (hg_eq : ∀ q : Fin 4, g q = g₀) (m : Fin 5) :
        aeval (A10Poly g m) (P2Poly g₀) = aeval (A10Poly g 0) (P2Poly g₀) := by
      refine MvPolynomial.funext fun z ↦ ?_
      rw [eval_aeval_A10Poly, eval_aeval_A10Poly]
      fin_cases m
      · rfl
      all_goals
        simp only [P2Poly, map_sub, map_add, map_mul, map_pow, eval_C, eval_X, map_ofNat]
        dsimp [A10Mat]; rw [hg_eq 0, hg_eq 1, hg_eq 2, hg_eq 3]; ring
    -- Case analysis on the 3 × 3 classification of `(P_H, P_L)`!
    have hD_P1_eq (q : Fin 4) : pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g) = C (g q) := by
      unfold P1Poly
      rw [map_sum, Finset.sum_eq_single ⟨q.1 + 6, by omega⟩]
      · simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero,
          Pi.single_eq_same, mul_one]
        fin_cases q <;> rfl
      · intro k' _ hk'
        simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero,
          Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Fin 10) K) hk', mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rcases hcls_H with ⟨_, αH, hαH, hPH_eq⟩ | ⟨_, αH, hαH, hPH_eq⟩ | ⟨_, hg01, hg12, hg23, αH, hαH, hPH_eq⟩
    · -- `P_H = C αH`
      rcases hcls_L with ⟨_, αL, hαL, hPL_eq⟩ | ⟨_, αL, hαL, hPL_eq⟩ | ⟨_, hg01, hg12, hg23, αL, hαL, hPL_eq⟩
      · -- `(0, 0)` → `H = C (αH / αL) * L`!
        refine ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩
        have h1 : P_H = C (αH / αL) * P_L := by
          rw [hPH_eq, hPL_eq, ← map_mul, div_mul_cancel₀ _ hαL]
        have h2 := congrArg (rename w23V) h1
        rw [hH'_ren, map_mul, rename_C, hL'_ren] at h2
        rw [hH_eq, hL_eq, h2]; ring
      · -- `(0, 1)` → killed by `false_of_dr_P1`!
        exfalso
        have hred := hDr_reduced (fun m ↦ ⟨by simp only [hPH_eq, aeval_C],
          by simp only [hPL_eq, map_mul, aeval_C, hP1_inv m]⟩)
        refine false_of_dr_P1 hg_ne hDr_ne hDr_bot hDr_top hDr_van3 fun i j η ↦ ?_
        have h1 := hred i j η
        have hD (q : Fin 4) : P_L * pderiv ⟨q.1 + 6, by omega⟩ P_H - P_H * pderiv ⟨q.1 + 6, by omega⟩ P_L =
            C (-(αH * αL) * g q) := by
          rw [hPH_eq, hPL_eq, pderiv_C, mul_zero, zero_sub, Derivation.leibniz, pderiv_C,
            smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hD_P1_eq q, ← map_mul, ← map_mul, ← map_neg]
          congr 1; ring
        have hfac (m : Fin 5) :
            ∑ q : Fin 4, eval (A10Mat g m (fun k' ↦ η (edgeV k'))) (C (-(αH * αL) * g q)) *
                eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr =
              (-(αH * αL)) * ∑ q : Fin 4, g q * eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by rw [eval_C]; ring
        simp_rw [hD] at h1; rw [hfac i, hfac j] at h1
        exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hαH hαL)) h1
      · -- `(0, 2)` → killed by `false_of_dr_P2`!
        exfalso
        have hg_eq (q : Fin 4) : g q = g 0 := by
          fin_cases q; rfl; exact hg01.symm; exact (hg01.trans hg12).symm; exact (hg01.trans (hg12.trans hg23)).symm
        have hred := hDr_reduced (fun m ↦ ⟨by simp only [hPH_eq, aeval_C],
          by simp only [hPL_eq, map_mul, aeval_C, hP2_inv hg_eq m]⟩)
        refine false_of_dr_P2 (hg_ne 0) hg_eq hDr_ne hDr_bot hDr_top hDr_van3 fun i j η ↦ ?_
        have h1 := hred i j η
        have hD (q : Fin 4) : P_L * pderiv ⟨q.1 + 6, by omega⟩ P_H - P_H * pderiv ⟨q.1 + 6, by omega⟩ P_L =
            C (-(αH * αL)) * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0)) := by
          rw [hPH_eq, hPL_eq, pderiv_C, mul_zero, zero_sub, Derivation.leibniz, pderiv_C,
            smul_eq_mul, smul_eq_mul, mul_zero, add_zero, ← mul_assoc, ← map_mul, ← neg_mul, ← map_neg]
        have hfac (m : Fin 5) :
            ∑ q : Fin 4, eval (A10Mat g m (fun k' ↦ η (edgeV k')))
                (C (-(αH * αL)) * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0))) *
                eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr =
              (-(αH * αL)) * ∑ q : Fin 4, eval (A10Mat g m (fun k' ↦ η (edgeV k')))
                (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0))) *
                eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by rw [map_mul, eval_C]; ring
        simp_rw [hD] at h1; rw [hfac i, hfac j] at h1
        exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hαH hαL)) h1
    · -- `P_H = C αH * P1Poly g`
      rcases hcls_L with ⟨_, αL, hαL, hPL_eq⟩ | ⟨_, αL, hαL, hPL_eq⟩ | ⟨_, hg01, hg12, hg23, αL, hαL, hPL_eq⟩
      · -- `(1, 0)` → killed by `false_of_dr_P1`!
        exfalso
        have hred := hDr_reduced (fun m ↦ ⟨by simp only [hPH_eq, map_mul, aeval_C, hP1_inv m],
          by simp only [hPL_eq, aeval_C]⟩)
        refine false_of_dr_P1 hg_ne hDr_ne hDr_bot hDr_top hDr_van3 fun i j η ↦ ?_
        have h1 := hred i j η
        have hD (q : Fin 4) : P_L * pderiv ⟨q.1 + 6, by omega⟩ P_H - P_H * pderiv ⟨q.1 + 6, by omega⟩ P_L =
            C (αL * αH * g q) := by
          rw [hPH_eq, hPL_eq, pderiv_C, mul_zero, sub_zero, Derivation.leibniz, pderiv_C,
            smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hD_P1_eq q, ← map_mul, ← map_mul]
          congr 1; ring
        have hfac (m : Fin 5) :
            ∑ q : Fin 4, eval (A10Mat g m (fun k' ↦ η (edgeV k'))) (C (αL * αH * g q)) *
                eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr =
              (αL * αH) * ∑ q : Fin 4, g q * eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by rw [eval_C]; ring
        simp_rw [hD] at h1; rw [hfac i, hfac j] at h1
        exact mul_left_cancel₀ (mul_ne_zero hαL hαH) h1
      · -- `(1, 1)` → `H = C (αH / αL) * L`!
        refine ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩
        have h1 : P_H = C (αH / αL) * P_L := by
          rw [hPH_eq, hPL_eq, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hαL]
        have h2 := congrArg (rename w23V) h1
        rw [hH'_ren, map_mul, rename_C, hL'_ren] at h2
        rw [hH_eq, hL_eq, h2]; ring
      · -- `(1, 2)` → killed by `false_of_dr_P2_P1`!
        exfalso
        have hg_eq (q : Fin 4) : g q = g 0 := by
          fin_cases q; rfl; exact hg01.symm; exact (hg01.trans hg12).symm; exact (hg01.trans (hg12.trans hg23)).symm
        have hred := hDr_reduced (fun m ↦ ⟨by simp only [hPH_eq, map_mul, aeval_C, hP1_inv m],
          by simp only [hPL_eq, map_mul, aeval_C, hP2_inv hg_eq m]⟩)
        refine false_of_dr_P2_P1 (hg_ne 0) hg_eq hDr_ne hDr_bot hDr_top hDr_van3 fun i j η ↦ ?_
        have h1 := hred i j η
        have hD (q : Fin 4) : P_L * pderiv ⟨q.1 + 6, by omega⟩ P_H - P_H * pderiv ⟨q.1 + 6, by omega⟩ P_L =
            C (-(αH * αL)) * (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0)) -
              P2Poly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) := by
          rw [hPH_eq, hPL_eq, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero, add_zero,
            map_neg, map_mul]
          ring
        have hfac (m : Fin 5) :
            ∑ q : Fin 4, eval (A10Mat g m (fun k' ↦ η (edgeV k')))
                (C (-(αH * αL)) * (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0)) -
                  P2Poly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
                eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr =
              (-(αH * αL)) * ∑ q : Fin 4, eval (A10Mat g m (fun k' ↦ η (edgeV k')))
                (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0)) -
                  P2Poly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
                eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by rw [map_mul, eval_C]; ring
        simp_rw [hD] at h1; rw [hfac i, hfac j] at h1
        exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hαH hαL)) h1
    · -- `P_H = C αH * P2Poly (g 0)` (`g 0 = g 1 = g 2 = g 3`)
      have hg_eq (q : Fin 4) : g q = g 0 := by
        fin_cases q; rfl; exact hg01.symm; exact (hg01.trans hg12).symm; exact (hg01.trans (hg12.trans hg23)).symm
      rcases hcls_L with ⟨_, αL, hαL, hPL_eq⟩ | ⟨_, αL, hαL, hPL_eq⟩ | ⟨_, _, _, _, αL, hαL, hPL_eq⟩
      · -- `(2, 0)` → killed by `false_of_dr_P2`!
        exfalso
        have hred := hDr_reduced (fun m ↦ ⟨by simp only [hPH_eq, map_mul, aeval_C, hP2_inv hg_eq m],
          by simp only [hPL_eq, aeval_C]⟩)
        refine false_of_dr_P2 (hg_ne 0) hg_eq hDr_ne hDr_bot hDr_top hDr_van3 fun i j η ↦ ?_
        have h1 := hred i j η
        have hD (q : Fin 4) : P_L * pderiv ⟨q.1 + 6, by omega⟩ P_H - P_H * pderiv ⟨q.1 + 6, by omega⟩ P_L =
            C (αL * αH) * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0)) := by
          rw [hPH_eq, hPL_eq, pderiv_C, mul_zero, sub_zero, Derivation.leibniz, pderiv_C,
            smul_eq_mul, smul_eq_mul, mul_zero, add_zero, ← mul_assoc, ← map_mul]
        have hfac (m : Fin 5) :
            ∑ q : Fin 4, eval (A10Mat g m (fun k' ↦ η (edgeV k')))
                (C (αL * αH) * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0))) *
                eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr =
              (αL * αH) * ∑ q : Fin 4, eval (A10Mat g m (fun k' ↦ η (edgeV k')))
                (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0))) *
                eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by rw [map_mul, eval_C]; ring
        simp_rw [hD] at h1; rw [hfac i, hfac j] at h1
        exact mul_left_cancel₀ (mul_ne_zero hαL hαH) h1
      · -- `(2, 1)` → killed by `false_of_dr_P2_P1`!
        exfalso
        have hred := hDr_reduced (fun m ↦ ⟨by simp only [hPH_eq, map_mul, aeval_C, hP2_inv hg_eq m],
          by simp only [hPL_eq, map_mul, aeval_C, hP1_inv m]⟩)
        refine false_of_dr_P2_P1 (hg_ne 0) hg_eq hDr_ne hDr_bot hDr_top hDr_van3 fun i j η ↦ ?_
        have h1 := hred i j η
        have hD (q : Fin 4) : P_L * pderiv ⟨q.1 + 6, by omega⟩ P_H - P_H * pderiv ⟨q.1 + 6, by omega⟩ P_L =
            C (αH * αL) * (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0)) -
              P2Poly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) := by
          rw [hPH_eq, hPL_eq, Derivation.leibniz, Derivation.leibniz, pderiv_C, pderiv_C,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero, add_zero, map_mul]
          ring
        have hfac (m : Fin 5) :
            ∑ q : Fin 4, eval (A10Mat g m (fun k' ↦ η (edgeV k')))
                (C (αH * αL) * (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0)) -
                  P2Poly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g))) *
                eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr =
              (αH * αL) * ∑ q : Fin 4, eval (A10Mat g m (fun k' ↦ η (edgeV k')))
                (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly (g 0)) -
                  P2Poly (g 0) * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
                eval (fun v ↦ η (Fin.insertNth (m.succAbove q) false v)) Dr := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by rw [map_mul, eval_C]; ring
        simp_rw [hD] at h1; rw [hfac i, hfac j] at h1
        exact mul_left_cancel₀ (mul_ne_zero hαH hαL) h1
      · -- `(2, 2)` → `H = C (αH / αL) * L`!
        refine ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩
        have h1 : P_H = C (αH / αL) * P_L := by
          rw [hPH_eq, hPL_eq, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hαL]
        have h2 := congrArg (rename w23V) h1
        rw [hH'_ren, map_mul, rename_C, hL'_ren] at h2
        rw [hH_eq, hL_eq, h2]; ring
  -- Step 8: Deduce `∃ c', topAt c' R = 0` → contradict `false_of_topAt_eq_zero hCR`!
  have hdeg_eq (c : K) (k : ℕ) (μ : K) (hμ : μ ≠ 0)
      (heq : homogPartBT k (shiftPolyBT U (topAt c R)) = C μ * L) : k = a := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hL_ne
    have hcs : (C μ * L).coeff s ≠ 0 := by
      rw [coeff_C_mul]; exact mul_ne_zero hμ (Finsupp.mem_support_iff.mp hs)
    have h1 : s.sum (fun _ e ↦ e) = k :=
      AllW3Shared.isHomog_sum_eq_aw3 (homogPartBT_isHomogeneous k (shiftPolyBT U (topAt c R))) (by rw [heq]; exact hcs)
    have h2 : s.sum (fun _ e ↦ e) = a := AllW3Shared.isHomog_sum_eq_aw3 hLhom (Finsupp.mem_support_iff.mp hs)
    exact h1.symm.trans h2
  by_cases htop0 : topAt (0 : K) R = 0
  · exact false_of_topAt_eq_zero hCR 0 htop0
  · have hex0 : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (topAt (0 : K) R)) ≠ 0 :=
      exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U htop0)
    set k₀ := Nat.find hex0
    have hk₀_ne : homogPartBT k₀ (shiftPolyBT U (topAt (0 : K) R)) ≠ 0 := Nat.find_spec hex0
    have hk₀_lt : ∀ m < k₀, homogPartBT m (shiftPolyBT U (topAt (0 : K) R)) = 0 := fun m hm ↦ by
      by_contra hne; exact Nat.find_min hex0 hm hne
    obtain ⟨μ, hμ, hH0_eq⟩ := hcore 0 k₀ hk₀_ne hk₀_lt
    have hk₀_eq : k₀ = a := hdeg_eq 0 k₀ μ hμ hH0_eq
    -- Shift to `c' := -μ`: `homogPartBT m (shiftPolyBT U (topAt (-μ) R)) = 0` for all `m ≤ a`!
    have htop_c'_eq : topAt (-μ) R = topAt (0 : K) R + C (-μ) * pderiv top4V R := by
      unfold topAt; simp
    have hle_zero (m : ℕ) (hm : m ≤ a) :
        homogPartBT m (shiftPolyBT U (topAt (-μ) R)) = 0 := by
      have hsh : shiftPolyBT U (topAt (-μ) R) =
          shiftPolyBT U (topAt (0 : K) R) + C (-μ) * shiftPolyBT U (pderiv top4V R) := by
        rw [htop_c'_eq]; unfold shiftPolyBT; simp only [eval₂_add, eval₂_mul, eval₂_C]
      have hadd : homogPartBT m (shiftPolyBT U (topAt (-μ) R)) =
          homogPartBT m (shiftPolyBT U (topAt (0 : K) R)) +
          C (-μ) * homogPartBT m (shiftPolyBT U (pderiv top4V R)) := by
        rw [hsh]; ext s
        rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_C_mul, coeff_homogPartBT, coeff_homogPartBT]
        split_ifs <;> ring
      rw [hadd]
      rcases lt_or_eq_of_le hm with hlt | rfl
      · rw [hk₀_lt m (by omega), ha_lt m hlt, mul_zero, add_zero]
      · have h0a : homogPartBT a (shiftPolyBT U (topAt (0 : K) R)) =
            C μ * homogPartBT a (shiftPolyBT U (pderiv top4V R)) := by
          conv_lhs => rw [← hk₀_eq]
          exact hH0_eq
        rw [h0a, map_neg]; ring
    by_cases htop' : topAt (-μ) R = 0
    · exact false_of_topAt_eq_zero hCR (-μ) htop'
    · have hex' : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (topAt (-μ) R)) ≠ 0 :=
        exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U htop')
      set k' := Nat.find hex'
      have hk'_ne : homogPartBT k' (shiftPolyBT U (topAt (-μ) R)) ≠ 0 := Nat.find_spec hex'
      have hk'_lt : ∀ m < k', homogPartBT m (shiftPolyBT U (topAt (-μ) R)) = 0 := fun m hm ↦ by
        by_contra hne; exact Nat.find_min hex' hm hne
      have hk'_gt : a < k' := by
        by_contra hle; push Not at hle; exact hk'_ne (hle_zero k' hle)
      obtain ⟨μ', hμ', hH'_eq⟩ := hcore (-μ) k' hk'_ne hk'_lt
      have hk'_eq : k' = a := hdeg_eq (-μ) k' μ' hμ' hH'_eq
      omega

/-! ### 5. Main Exported Theorems -/

/-- **Main All-`W₃` Exclusion in `DoublePoleVanish`:**
inside `HypWorldIIS2DoublePoleVanish K`, the four weight-3 lower gradients
`clearedGradX (complementPoly Q) (lagW3 q)` (`q = 0, 1, 2, 3`) CANNOT all be nonzero! -/
theorem exists_clearedGradX_lagW3_eq_zero_of_doublePoleVanish [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0) (hB1R : clearedB1 (complementPoly Q) = 0)
    (hW2R : wronskian2 (complementPoly Q) ≠ 0)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      topA (complementPoly Q) x₀ x₁ x₂ = 0 ∧ topB (complementPoly Q) x₀ x₁ x₂ = 0) :
    ∃ n₀ : Fin 4, clearedGradX (complementPoly Q) (lagW3 n₀) = 0 := by
  by_contra hall
  push Not at hall
  by_cases hW2 : ∃ r : Fin 6, clearedGradX (complementPoly Q) (w2V r) ≠ 0
  · obtain ⟨r₀, hr₀⟩ := hW2
    exact false_of_allW3_and_w2_ne_zero hQ hα hΔ hW0R hA1R hB1R hW2R hvanQ hall hr₀
  · push Not at hW2
    exact false_of_allW3_and_w2_zero hQ hα hΔ hW0R hA1R hB1R hW2R hvanQ hvanR hall hW2

set_option maxHeartbeats 800000 in
/-- **Symmetric Both-Sides `W₃`-Vanishing in `DoublePoleVanish`:**
by self-duality `Q ↔ complementPoly Q`, BOTH `complementPoly Q` AND `Q` each have at least one
vanishing weight-3 lower gradient! -/
theorem exists_both_clearedGradX_lagW3_eq_zero_of_doublePoleVanish [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (hA1R : clearedA1 (complementPoly Q) = 0) (hB1R : clearedB1 (complementPoly Q) = 0)
    (hW2 : wronskian2 Q ≠ 0) (hW2R : wronskian2 (complementPoly Q) ≠ 0)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      topA (complementPoly Q) x₀ x₁ x₂ = 0 ∧ topB (complementPoly Q) x₀ x₁ x₂ = 0) :
    (∃ n₀ : Fin 4, clearedGradX (complementPoly Q) (lagW3 n₀) = 0) ∧
    (∃ m₀ : Fin 4, clearedGradX Q (lagW3 m₀) = 0) := by
  refine ⟨exists_clearedGradX_lagW3_eq_zero_of_doublePoleVanish hQ hα hΔ hW0R hA1R hB1R hW2R hvanQ hvanR, ?_⟩
  have hQR : IsBHCCPoly (complementPoly Q) := isBHCCPoly_complementPoly_iff.mpr hQ
  have hαR : allDegAlpha (complementPoly Q) ≠ 0 := allDegAlpha_rev_ne_aw3 hα
  have hΔR : allDegDisc (complementPoly Q) = 0 := allDegDisc_rev_aw3 hΔ
  have hRR : complementPoly (complementPoly Q) = Q := complementPoly_involutive Q
  have h := exists_clearedGradX_lagW3_eq_zero_of_doublePoleVanish hQR hαR hΔR
    (hRR.symm ▸ hW0) (hRR.symm ▸ hA1) (hRR.symm ▸ hB1) (hRR.symm ▸ hW2) hvanR (hRR.symm ▸ hvanQ)
  rwa [hRR] at h

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
