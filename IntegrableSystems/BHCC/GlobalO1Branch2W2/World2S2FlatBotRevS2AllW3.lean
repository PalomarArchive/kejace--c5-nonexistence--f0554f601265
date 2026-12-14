module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Sub1b
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Split

/-!
# World II, Subcase S2, `DoublePoleVanish`: Complete Exclusion of All-Four-`W₃` Nonvanishing (`World2S2FlatBotRevS2AllW3`)

Wires `World2S2FlatBotRevS2AllW3Sub1a` (`a ≠ 0` 15D/14D `kerImgClosure` dichotomy) and
`World2S2FlatBotRevS2AllW3Sub1b` (multiaffine `Γ`-semi-invariant classification + universal `Dr`
kills) into `HypWorldIIS2DoublePoleVanish K` (`World2S2FlatBotRevS2Split`).

Main theorems exported:
- **`exists_clearedGradX_lagW3_eq_zero_of_doublePoleVanish`:** inside `HypWorldIIS2DoublePoleVanish K`,
  the four weight-3 lower gradients `clearedGradX (complementPoly Q) (lagW3 q)` (`q = 0, 1, 2, 3`)
  CANNOT all be nonzero — at least one `n₀ : Fin 4` satisfies
  `clearedGradX (complementPoly Q) (lagW3 n₀) = 0`.
- **`exists_both_clearedGradX_lagW3_eq_zero_of_doublePoleVanish`:** by self-duality
  (`Q ↔ complementPoly Q`), BOTH `R := complementPoly Q` AND `Q` each have at least one vanishing
  weight-3 lower gradient!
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
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### 1. General Polynomial / UFD / Restriction Helpers -/

theorem allDegAlpha_rev_ne_aw3 {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

theorem allDegDisc_rev_aw3 {Q : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc Q = 0) : allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

theorem allDegA_ne_zero_of_alpha_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) : allDegA P ≠ 0 := by
  intro h0
  have h1 : pderiv (0 : Fin 4) (allDegA P) = rename Fin.succ (allDegAlpha P) := by
    unfold allDegA
    rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_same, mul_one]
    have hr (F : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ F) = 0 := by
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq, add_zero]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, pderiv_mul, pderiv_X, ih, mul_zero, add_zero,
          Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Fin 4) K) (Fin.succ_ne_zero i), zero_mul]
    rw [hr, hr, zero_mul, zero_add, add_zero]
  rw [h0, map_zero] at h1
  exact hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _)
    (h1.symm.trans (map_zero _).symm))

theorem pderiv_top4V_ne_zero_aw3 {P : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate P) :
    pderiv top4V P ≠ 0 := by
  intro h0
  have hmem : top4V ∈ P.vars := hC.fullSupport top4V
  rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
  obtain ⟨m, hm_supp, hm_pos⟩ := hmem
  have hm1 : m top4V = 1 :=
    le_antisymm ((MvPolynomial.monomial_le_degreeOf top4V hm_supp).trans (hC.multiAffine top4V))
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos))
  have hcoeff : (pderiv top4V P).coeff (m - Finsupp.single top4V 1) = P.coeff m := by
    rw [MvPolynomial.coeff_pderiv]
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext v; by_cases hv : v = top4V
      · subst hv; simp [hm1]
      · simp [hv]
    rw [hadd]; simp [hm1]
  rw [h0] at hcoeff
  change (0 : K) = P.coeff m at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hm_supp) hcoeff.symm

private theorem isHomog_sum_eq_aw3 {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (h : P.IsHomogeneous d) {s : σ →₀ ℕ} (hs : P.coeff s ≠ 0) :
    s.sum (fun _ e ↦ e) = d := by
  simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using h hs

private theorem sum_eq_isHomog_aw3 {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (h : ∀ s : σ →₀ ℕ, P.coeff s ≠ 0 → s.sum (fun _ e ↦ e) = d) : P.IsHomogeneous d := by
  intro s hs
  simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using h s hs

private theorem eval_aeval_aw3 {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (x : τ → K) :
    MvPolynomial.eval x (aeval f P) = MvPolynomial.eval (fun a ↦ MvPolynomial.eval x (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem v4_cases_aw3 (v : Vertex 4) :
    v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) ∨ v = top4V := by
  revert v; decide

private theorem v4_cases_ne_top_aw3 (v : Vertex 4) (hv : v ≠ top4V) :
    v = bot4V ∨ (∃ p : Fin 4, v = singV p) ∨ (∃ k : Fin 10, v = w23V k) := by
  revert v hv; decide

private theorem wt_singV_not_w23_aw3 (p : Fin 4) :
    Cube.weight (singV p) ≠ 2 ∧ Cube.weight (singV p) ≠ 3 := by
  revert p; decide

/-- `degreeOf` is additive on products of nonzero multivariate polynomials over a field `K`. -/
theorem degreeOf_mul_eq_aw3 {σ : Type*} [DecidableEq σ] (v : σ)
    {A B : MvPolynomial σ K} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).degreeOf v = A.degreeOf v + B.degreeOf v :=
  MvPolynomial.degreeOf_mul_eq hA hB

/-- Every factor of a nonzero homogeneous multivariate polynomial over a field `K` is homogeneous! -/
theorem isHomogeneous_of_mul_isHomogeneous {σ : Type*} [DecidableEq σ]
    {A B : MvPolynomial σ K} {d : ℕ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : (A * B).IsHomogeneous d) :
    ∃ dA dB : ℕ, dA + dB = d ∧ A.IsHomogeneous dA ∧ B.IsHomogeneous dB := by
  classical
  let degM (s : σ →₀ ℕ) : ℕ := s.sum (fun _ e ↦ e)
  have hAs : A.support.Nonempty := MvPolynomial.support_nonempty.mpr hA
  have hBs : B.support.Nonempty := MvPolynomial.support_nonempty.mpr hB
  obtain ⟨sA_min, hsA_min, hminA⟩ := A.support.exists_min_image degM hAs
  obtain ⟨sA_max, hsA_max, hmaxA⟩ := A.support.exists_max_image degM hAs
  obtain ⟨sB_min, hsB_min, hminB⟩ := B.support.exists_min_image degM hBs
  obtain ⟨sB_max, hsB_max, hmaxB⟩ := B.support.exists_max_image degM hBs
  set mA := degM sA_min; set MA := degM sA_max
  set mB := degM sB_min; set MB := degM sB_max
  have hhom_ne (P : MvPolynomial σ K) (s : σ →₀ ℕ) (hs : s ∈ P.support) :
      homogPartBT (degM s) P ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff s) h0
    rw [coeff_homogPartBT, ite_eq_left rfl] at hc
    change P.coeff s = (0 : K) at hc
    exact MvPolynomial.mem_support_iff.mp hs hc
  have hmul_min : homogPartBT (mA + mB) (A * B) = homogPartBT mA A * homogPartBT mB B := by
    ext s
    rw [coeff_homogPartBT, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    split_ifs with hs
    · refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hadd := Finset.mem_antidiagonal.mp hab
      have hdeg_add : degM ab.1 + degM ab.2 = mA + mB := by
        rw [← hs, ← hadd]; exact (Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm
      rw [coeff_homogPartBT, coeff_homogPartBT]
      by_cases ha : ab.1 ∈ A.support
      · by_cases hb : ab.2 ∈ B.support
        · have h1 := hminA ab.1 ha; have h2 := hminB ab.2 hb
          dsimp only [degM] at h1 h2 hdeg_add
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · have hb0 : B.coeff ab.2 = 0 := MvPolynomial.notMem_support_iff.mp hb
          simp [hb0]
      · have ha0 : A.coeff ab.1 = 0 := MvPolynomial.notMem_support_iff.mp ha
        simp [ha0]
    · symm; refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hadd := Finset.mem_antidiagonal.mp hab
      rw [coeff_homogPartBT, coeff_homogPartBT]
      split_ifs with h1 h2
      · exfalso; apply hs
        rw [← hadd, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; omega
      · simp
      · simp
      · simp
  have hmul_max : homogPartBT (MA + MB) (A * B) = homogPartBT MA A * homogPartBT MB B := by
    ext s
    rw [coeff_homogPartBT, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    split_ifs with hs
    · refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hadd := Finset.mem_antidiagonal.mp hab
      have hdeg_add : degM ab.1 + degM ab.2 = MA + MB := by
        rw [← hs, ← hadd]; exact (Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm
      rw [coeff_homogPartBT, coeff_homogPartBT]
      by_cases ha : ab.1 ∈ A.support
      · by_cases hb : ab.2 ∈ B.support
        · have h1 := hmaxA ab.1 ha; have h2 := hmaxB ab.2 hb
          dsimp only [degM] at h1 h2 hdeg_add
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · have hb0 : B.coeff ab.2 = 0 := MvPolynomial.notMem_support_iff.mp hb
          simp [hb0]
      · have ha0 : A.coeff ab.1 = 0 := MvPolynomial.notMem_support_iff.mp ha
        simp [ha0]
    · symm; refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hadd := Finset.mem_antidiagonal.mp hab
      rw [coeff_homogPartBT, coeff_homogPartBT]
      split_ifs with h1 h2
      · exfalso; apply hs
        rw [← hadd, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; omega
      · simp
      · simp
      · simp
  have hmin_eq : mA + mB = d := by
    have hne : homogPartBT (mA + mB) (A * B) ≠ 0 := by
      rw [hmul_min]; exact mul_ne_zero (hhom_ne A sA_min hsA_min) (hhom_ne B sB_min hsB_min)
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne
    have hc := MvPolynomial.mem_support_iff.mp hs
    rw [coeff_homogPartBT] at hc
    split_ifs at hc with hdeg
    · have := isHomog_sum_eq_aw3 hAB hc; omega
    · exact absurd rfl hc
  have hmax_eq : MA + MB = d := by
    have hne : homogPartBT (MA + MB) (A * B) ≠ 0 := by
      rw [hmul_max]; exact mul_ne_zero (hhom_ne A sA_max hsA_max) (hhom_ne B sB_max hsB_max)
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne
    have hc := MvPolynomial.mem_support_iff.mp hs
    rw [coeff_homogPartBT] at hc
    split_ifs at hc with hdeg
    · have := isHomog_sum_eq_aw3 hAB hc; omega
    · exact absurd rfl hc
  have hleA : mA ≤ MA := hminA sA_max hsA_max
  have hleB : mB ≤ MB := hminB sB_max hsB_max
  refine ⟨mA, mB, hmin_eq, sum_eq_isHomog_aw3 ?_, sum_eq_isHomog_aw3 ?_⟩
  · intro s hs
    have h1 := hminA s (MvPolynomial.mem_support_iff.mpr hs)
    have h2 := hmaxA s (MvPolynomial.mem_support_iff.mpr hs)
    dsimp only [degM] at h1 h2; omega
  · intro s hs
    have h1 := hminB s (MvPolynomial.mem_support_iff.mpr hs)
    have h2 := hmaxB s (MvPolynomial.mem_support_iff.mpr hs)
    dsimp only [degM] at h1 h2; omega

theorem eq_C_of_isHomogeneous_zero {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} (h : P.IsHomogeneous 0) : P = C (P.coeff 0) := by
  ext s
  rw [coeff_C]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs)]
    by_contra hne
    have hdeg := isHomog_sum_eq_aw3 h hne
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs
    have hle : s v ≤ s.sum (fun _ e ↦ e) :=
      Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hv
    have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    omega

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
  have hs_deg : s.sum (fun _ e ↦ e) = d := isHomog_sum_eq_aw3 (homogPartBT_isHomogeneous d (shiftPolyBT U F)) hs_ne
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

/-- Univariate Wronskian proportionality over `[CharZero K]`: if `pα ≠ 0` and
`pα * pβ' = pβ * pα'`, then `∃ c : K, pβ = C c * pα`. -/
private theorem poly_wronskian_prop [CharZero K] {pα pβ : Polynomial K} (hpα : pα ≠ 0)
    (hwr : pα * pβ.derivative = pβ * pα.derivative) :
    ∃ c : K, pβ = Polynomial.C c * pα := by
  suffices h : ∀ n : ℕ, ∀ q : Polynomial K, q.natDegree ≤ n →
      pα * q.derivative = q * pα.derivative → ∃ c : K, q = Polynomial.C c * pα from
    h pβ.natDegree pβ le_rfl hwr
  intro n
  induction n with
  | zero =>
    intro q hdeg hq
    rw [Polynomial.natDegree_le_iff_degree_le] at hdeg
    have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_degree_le_zero hdeg
    by_cases hq0 : q = 0
    · exact ⟨0, by simp [hq0]⟩
    · have hqd : q.derivative = 0 := by rw [hq_eq, Polynomial.derivative_C]
      rw [hqd, mul_zero] at hq
      have hpαd : pα.derivative = 0 := (mul_eq_zero.mp hq.symm).resolve_left hq0
      have hpα_deg : pα.natDegree = 0 := by
        by_contra hpos
        have h1 : (pα.natDegree : K) * pα.leadingCoeff ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hpos) (Polynomial.leadingCoeff_ne_zero.mpr hpα)
        have hc := congrArg (fun p : Polynomial K ↦ p.coeff (pα.natDegree - 1)) hpαd
        have hcast : ((pα.natDegree - 1 : ℕ) : K) + 1 = (pα.natDegree : K) := by
          exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos), hcast] at hc
        exact h1 (by rw [Polynomial.leadingCoeff]; linear_combination hc)
      have hpα_eq : pα = Polynomial.C (pα.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hpα_deg
      have hc0 : pα.coeff 0 ≠ 0 := fun h0 ↦ hpα (by rw [hpα_eq, h0, map_zero])
      refine ⟨q.coeff 0 / pα.coeff 0, ?_⟩
      conv_lhs => rw [hq_eq]
      conv_rhs => rw [hpα_eq]
      rw [← map_mul, Polynomial.coeff_C_zero, div_mul_cancel₀ _ hc0]
  | succ n ih =>
    intro q hdeg hq
    by_cases hq_le : q.natDegree ≤ n
    · exact ih q hq_le hq
    · have hq_eq_deg : q.natDegree = n + 1 := by omega
      have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hq_eq_deg; omega
      have hd_eq : q.natDegree = pα.natDegree := by
        by_contra hne
        have hlt_or_gt : q.natDegree < pα.natDegree ∨ pα.natDegree < q.natDegree := lt_or_gt_of_ne hne
        have hcoeff_top :
            ((q.natDegree : K) - (pα.natDegree : K)) * (pα.leadingCoeff * q.leadingCoeff) = 0 := by
          have hc := congrArg (fun p : Polynomial K ↦ p.coeff (pα.natDegree + q.natDegree - 1)) hq
          have h1 : (pα * q.derivative).coeff (pα.natDegree + q.natDegree - 1) =
              pα.leadingCoeff * ((q.natDegree : K) * q.leadingCoeff) := by
            rw [Polynomial.coeff_mul]
            rw [Finset.sum_eq_single (pα.natDegree, q.natDegree - 1)]
            · have hcast : ((q.natDegree - 1 : ℕ) : K) + 1 = (q.natDegree : K) := by
                exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ q.natDegree)
              rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega), hcast,
                Polynomial.leadingCoeff, Polynomial.leadingCoeff]; ring
            · rintro ⟨a, b⟩ hab hne'
              have hsum := Finset.mem_antidiagonal.mp hab
              by_cases ha : pα.natDegree < a
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha, zero_mul]
              · have hb : q.natDegree < b + 1 := by
                  simp only [ne_eq, Prod.mk.injEq, not_and] at hne'
                  by_cases ha' : a = pα.natDegree
                  · exfalso; apply hne' ha'; omega
                  · omega
                rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hb,
                  zero_mul, mul_zero]
            · intro hmem; exfalso; apply hmem; rw [Finset.mem_antidiagonal]; omega
          have h2 : (q * pα.derivative).coeff (pα.natDegree + q.natDegree - 1) =
              q.leadingCoeff * ((pα.natDegree : K) * pα.leadingCoeff) := by
            by_cases hp0 : pα.natDegree = 0
            · have hpα_c : pα = Polynomial.C (pα.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
              conv_lhs => rw [hpα_c]
              rw [Polynomial.derivative_C, mul_zero, Polynomial.coeff_zero, hp0, Nat.cast_zero,
                zero_mul, mul_zero]
            · rw [Polynomial.coeff_mul, Finset.sum_eq_single (q.natDegree, pα.natDegree - 1)]
              · have hcast : ((pα.natDegree - 1 : ℕ) : K) + 1 = (pα.natDegree : K) := by
                  exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ pα.natDegree)
                rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega), hcast,
                  Polynomial.leadingCoeff, Polynomial.leadingCoeff]; ring
              · rintro ⟨a, b⟩ hab hne'
                have hsum := Finset.mem_antidiagonal.mp hab
                by_cases ha : q.natDegree < a
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha, zero_mul]
                · have hb : pα.natDegree < b + 1 := by
                    simp only [ne_eq, Prod.mk.injEq, not_and] at hne'
                    by_cases ha' : a = q.natDegree
                    · exfalso; apply hne' ha'; omega
                    · omega
                  rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hb,
                    zero_mul, mul_zero]
              · intro hmem; exfalso; apply hmem; rw [Finset.mem_antidiagonal]; omega
          rw [h1, h2] at hc; linear_combination hc
        have hdiff_ne : (q.natDegree : K) - (pα.natDegree : K) ≠ 0 := by
          intro h0
          exact hne (Nat.cast_injective (sub_eq_zero.mp h0))
        exact mul_ne_zero hdiff_ne
          (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
            (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)) hcoeff_top
      set c₁ : K := q.leadingCoeff / pα.leadingCoeff
      set q₁ : Polynomial K := q - Polynomial.C c₁ * pα
      have hq₁_wr : pα * q₁.derivative = q₁ * pα.derivative := by
        dsimp only [q₁]
        rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul]
        linear_combination hq
      have hq₁_deg : q₁.natDegree ≤ n := by
        by_cases hq₁_0 : q₁ = 0
        · rw [hq₁_0, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · have hle1 : q₁.natDegree ≤ n + 1 := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) ?_)
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
          have htop0 : q₁.coeff (n + 1) = 0 := by
            dsimp only [q₁, c₁]
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hq_eq_deg, ← Polynomial.leadingCoeff,
              hd_eq, ← Polynomial.leadingCoeff,
              div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hpα), sub_self]
          by_contra hgt
          have heq' : q₁.natDegree = n + 1 := by omega
          exact Polynomial.leadingCoeff_ne_zero.mpr hq₁_0
            (by rw [Polynomial.leadingCoeff, heq']; exact htop0)
      obtain ⟨c₂, hc₂⟩ := ih q₁ hq₁_deg hq₁_wr
      exact ⟨c₁ + c₂, by rw [map_add, add_mul]; dsimp only [q₁] at hc₂; linear_combination hc₂⟩

/-- Restriction of a `Vertex 4`-polynomial to the 10 variables `W₂ ∪ W₃` (`w23V`). -/
def restrictW23 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 10) K :=
  aeval (fun v : Vertex 4 ↦ ∑ k : Fin 10, if v = w23V k then (X k : MvPolynomial (Fin 10) K) else 0) P

theorem restrictW23_rename_w23V (Q : MvPolynomial (Fin 10) K) :
    restrictW23 (rename w23V Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [restrictW23]
  | add p q hp hq => simp only [map_add, restrictW23] at hp hq ⊢; rw [hp, hq]
  | mul_X p k ih =>
    simp only [map_mul, rename_X, restrictW23] at ih ⊢
    rw [ih, aeval_X, Finset.sum_eq_single k]
    · rw [ite_eq_left rfl]
    · intro j _ hjk; exact ite_eq_right (fun h ↦ hjk (w23V_injective h.symm))
    · intro h; exact absurd (Finset.mem_univ k) h

theorem eval_restrictW23 (P : MvPolynomial (Vertex 4) K) (w : Fin 10 → K) :
    MvPolynomial.eval w (restrictW23 P) = MvPolynomial.eval (embed10 w) P := by
  unfold restrictW23
  rw [eval_aeval_aw3]
  refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun v ↦ ?_)
  simp only [map_sum]
  rcases v4_cases_aw3 v with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩ | rfl
  · rw [embed10_apply_of_not_w23 w (u := bot4V) (by decide)]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [ite_eq_right (by revert k; decide : bot4V ≠ w23V k), map_zero]
  · rw [embed10_apply_of_not_w23 w (wt_singV_not_w23_aw3 p)]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [ite_eq_right (by revert p k; decide : singV p ≠ w23V k), map_zero]
  · rw [embed10_apply_w23V, Finset.sum_eq_single k]
    · rw [ite_eq_left rfl, eval_X]
    · intro j _ hjk; rw [ite_eq_right (fun h ↦ hjk (w23V_injective h.symm)), map_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  · rw [embed10_apply_of_not_w23 w (u := top4V) (by decide)]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [ite_eq_right (by revert k; decide : top4V ≠ w23V k), map_zero]

private theorem eval_eq_of_deg0_outside_w23 {P : MvPolynomial (Vertex 4) K}
    (hbot : P.degreeOf bot4V = 0) (htop : P.degreeOf top4V = 0)
    (hw1 : ∀ p : Fin 4, P.degreeOf (singV p) = 0)
    {w₁ w₂ : Vertex 4 → K} (hag : ∀ k : Fin 10, w₁ (w23V k) = w₂ (w23V k)) :
    MvPolynomial.eval w₁ P = MvPolynomial.eval w₂ P := by
  rw [eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rcases v4_cases_aw3 v with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩ | rfl
  · have hle := monomial_le_degreeOf bot4V hs; rw [hbot] at hle
    have h0 : s bot4V = 0 := by omega
    rw [h0, pow_zero, pow_zero]
  · have hle := monomial_le_degreeOf (singV p) hs; rw [hw1 p] at hle
    have h0 : s (singV p) = 0 := by omega
    rw [h0, pow_zero, pow_zero]
  · rw [hag k]
  · have hle := monomial_le_degreeOf top4V hs; rw [htop] at hle
    have h0 : s top4V = 0 := by omega
    rw [h0, pow_zero, pow_zero]

theorem rename_w23V_restrictW23 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hbot : P.degreeOf bot4V = 0) (htop : P.degreeOf top4V = 0)
    (hw1 : ∀ p : Fin 4, P.degreeOf (singV p) = 0) :
    rename w23V (restrictW23 P) = P := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_rename, eval_restrictW23]
  exact eval_eq_of_deg0_outside_w23 hbot htop hw1 fun k ↦ embed10_apply_w23V _ k

theorem pderiv_rename_w23V (Q : MvPolynomial (Fin 10) K) (k : Fin 10) :
    pderiv (w23V k) (rename w23V Q) = rename w23V (pderiv k Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih =>
    simp only [map_mul, rename_X, pderiv_mul, pderiv_X, ih, map_add]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : w23V j ≠ w23V k := fun h ↦ hjk (w23V_injective h)
      simp [hjk, hne]

theorem degreeOf_rename_w23V (Q : MvPolynomial (Fin 10) K) (k : Fin 10) :
    (rename w23V Q).degreeOf (w23V k) = Q.degreeOf k := by
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  apply le_antisymm
  · refine Finset.sup_le fun s hs ↦ ?_
    have hex : ∃ t : Fin 10 →₀ ℕ, Finsupp.mapDomain w23V t = s ∧ Q.coeff t ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (rename w23V Q).coeff s = 0 := by
        rw [Q.as_sum, map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [rename_monomial, coeff_monomial, ite_eq_right]
        intro heq; exact (MvPolynomial.mem_support_iff.mp ht) (hall t heq)
      exact MvPolynomial.mem_support_iff.mp hs h0
    obtain ⟨t, rfl, ht⟩ := hex
    rw [Finsupp.mapDomain_apply_of_injective w23V_injective]
    exact Finset.le_sup (f := fun m : Fin 10 →₀ ℕ ↦ m k) (MvPolynomial.mem_support_iff.mpr ht)
  · refine Finset.sup_le fun t ht ↦ ?_
    have h1 : (rename w23V Q).coeff (Finsupp.mapDomain w23V t) = Q.coeff t :=
      coeff_rename_mapDomain w23V w23V_injective Q t
    have hmem : Finsupp.mapDomain w23V t ∈ (rename w23V Q).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [h1]; exact MvPolynomial.mem_support_iff.mp ht)
    have hle := Finset.le_sup (f := fun m : Vertex 4 →₀ ℕ ↦ m (w23V k)) hmem
    rwa [Finsupp.mapDomain_apply_of_injective w23V_injective] at hle

theorem isHomogeneous_of_rename_w23V {Q : MvPolynomial (Fin 10) K} {d : ℕ}
    (h : (rename w23V Q).IsHomogeneous d) : Q.IsHomogeneous d := by
  refine sum_eq_isHomog_aw3 fun t ht ↦ ?_
  have h1 : (rename w23V Q).coeff (Finsupp.mapDomain w23V t) = Q.coeff t :=
    coeff_rename_mapDomain w23V w23V_injective Q t
  have hdeg := isHomog_sum_eq_aw3 h (by rw [h1]; exact ht)
  rwa [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hdeg

/-- Coprime cancellation of `killVarBT v`: if `H', L'` are coprime multiaffine nonzero polynomials
satisfying `killVarBT v H' * L' = H' * killVarBT v L'`, then BOTH are independent of `v`! -/
theorem degreeOf_eq_zero_of_relPrime_killVarBT
    {H' L' : MvPolynomial (Vertex 4) K} (hH' : H' ≠ 0) (hL' : L' ≠ 0)
    (hrel : IsRelPrime H' L') (v : Vertex 4)
    (hMA_H : H'.degreeOf v ≤ 1) (hMA_L : L'.degreeOf v ≤ 1)
    (hinv : killVarBT v H' * L' = H' * killVarBT v L') :
    H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
  have hkH_ne : killVarBT v H' ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hinv
    have hkL0 : killVarBT v L' = 0 := (mul_eq_zero.mp hinv.symm).resolve_left hH'
    have hdH : (X v : MvPolynomial (Vertex 4) K) ∣ H' := by
      refine ⟨pderiv v H', ?_⟩
      have h := eq_killVarBT_add_X_mul_pderiv hMA_H
      rw [h0, zero_add] at h; exact h
    have hdL : (X v : MvPolynomial (Vertex 4) K) ∣ L' := by
      refine ⟨pderiv v L', ?_⟩
      have h := eq_killVarBT_add_X_mul_pderiv hMA_L
      rw [hkL0, zero_add] at h; exact h
    have hu : IsUnit (X v : MvPolynomial (Vertex 4) K) := hrel hdH hdL
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have hev := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hw
    simp at hev
  have hkL_ne : killVarBT v L' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hinv
    exact hkH_ne ((mul_eq_zero.mp hinv).resolve_right hL')
  have hdH : H' ∣ killVarBT v H' :=
    hrel.dvd_of_dvd_mul_right ⟨killVarBT v L', hinv⟩
  have hdL : L' ∣ killVarBT v L' :=
    hrel.symm.dvd_of_dvd_mul_left ⟨killVarBT v H', by rw [← hinv, mul_comm]⟩
  obtain ⟨MH, hMH⟩ := hdH
  obtain ⟨ML, hML⟩ := hdL
  have hMH_ne : MH ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hMH; exact hkH_ne hMH
  have hML_ne : ML ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hML; exact hkL_ne hML
  have h0H : (H' * MH).degreeOf v = 0 := by rw [← hMH]; exact degreeOf_killVarBT_self v H'
  have h0L : (L' * ML).degreeOf v = 0 := by rw [← hML]; exact degreeOf_killVarBT_self v L'
  rw [degreeOf_mul_eq_aw3 v hH' hMH_ne] at h0H
  rw [degreeOf_mul_eq_aw3 v hL' hML_ne] at h0L
  exact ⟨by omega, by omega⟩

/-! ### 2. `DoublePoleVanish` Foundational Lemmas (`G_R[bot4V] = G_R[W₁] = 0`, `tauUp`, Line Vanishing) -/

private theorem eval_splitProfX_pderiv_bot4V_eq_zero_aw3
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {x : Fin 4 → K} (hαR : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0) :
    eval (splitProfX (complementPoly Q) x) (pderiv bot4V (complementPoly Q)) = 0 := by
  have heq : splitProfX (complementPoly Q) x =
      revPoleProf (x 0) (fun _ ↦ x 1) (x 2) (x 3) (x4Val (complementPoly Q) x) := by
    rw [splitProfX_eq_weightFin5]
    funext v
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · have hw : weightFin5 v = 0 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 1 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 2 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 3 := Fin.ext h; simp [revPoleProf, hw, h]
    · have hw : weightFin5 v = 4 := Fin.ext h; simp [revPoleProf, hw, h]
  rw [heq]
  exact eval_revPoleProf_pderiv_bot4V_eq_zero hMA hvanQ hαR (x 0) (fun _ ↦ x 1)

private theorem lower4_layB_aw3 (x : Fin 4 → K) (m : Fin 5) :
    lower4 (layB (x 0) (x 1) (x 2) (x 3)) m = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hw4 : Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by revert m; decide
    simp [lower4, ext0, hw4, topProfile_top4V]
  · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]
    simp

theorem eval_layB_A_B {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (x : Fin 4 → K) (m : Fin 5) :
    MvPolynomial.eval (lower4 (layB (x 0) (x 1) (x 2) (x 3)) m) (pderiv top4V R) = MvPolynomial.eval x (allDegA R) ∧
    MvPolynomial.eval (lower4 (layB (x 0) (x 1) (x 2) (x 3)) m) (killVarBT top4V R) = MvPolynomial.eval x (allDegB R) := by
  have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
  rw [lower4_layB_aw3, ← eval_topA, eval_killVarBT, topProfile_update_top4V, ← eval_topB]
  have h := eval_diag_topA_topB_eq_allDeg hMAR (x 0) (x 1) (x 2) (x 3)
  rwa [hx] at h

theorem lowVal_layB_eq_x4Val {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαR : MvPolynomial.eval (midTriple x) (allDegAlpha R) ≠ 0) (hAR : MvPolynomial.eval x (allDegA R) ≠ 0) (m : Fin 5) :
    lowVal R (layB (x 0) (x 1) (x 2) (x 3)) m = x4Val R x := by
  unfold lowVal
  obtain ⟨hA, hB⟩ := eval_layB_A_B hMAR x m
  rw [hA, hB]
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  have hAe : MvPolynomial.eval x (allDegA R) = MvPolynomial.eval (midTriple x) (allDegAlpha R) * x 0 + MvPolynomial.eval (midTriple x) (allDegGamma R) := by
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hmid]
  have hBe : MvPolynomial.eval x (allDegB R) = MvPolynomial.eval (midTriple x) (allDegBeta R) * x 0 + MvPolynomial.eval (midTriple x) (allDegDelta R) := by
    simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hmid]
  have hd : MvPolynomial.eval (midTriple x) (allDegDisc R) = 0 := by rw [hΔR, map_zero]
  simp only [allDegDisc, map_sub, map_mul] at hd
  rw [hAe] at hAR ⊢
  rw [hBe, x4Val, div_eq_div_iff hAR hαR]
  linear_combination -hd

theorem upLimB_layB_eq_layU {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαR : MvPolynomial.eval (midTriple x) (allDegAlpha R) ≠ 0) (hAR : MvPolynomial.eval x (allDegA R) ≠ 0) (i : Fin 5) :
    upLimB (layB (x 0) (x 1) (x 2) (x 3)) (lowVal R (layB (x 0) (x 1) (x 2) (x 3))) i =
      layU R (x 0) (x 1) (x 2) (x 3) := by
  have hx : ![x 0, x 1, x 2, x 3] = x := by funext j; fin_cases j <;> rfl
  funext v
  have hwt : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by revert i v; decide
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  unfold upLimB layU topProfile
  rw [hx]
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hwt, h]
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hwt, h]
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hwt, h]
  · rw [dite_eq_right (by omega), ite_eq_left (by omega), lowVal_layB_eq_x4Val hMAR hΔR hαR hAR]; simp [h]
  · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h]

/-- Exact `hW23` formula for `tauUp R (layB (x 0) (x 1) (x 2) (x 3))` when `G_R[bot4V] = G_R[W₁] = 0`! -/
theorem tauUp_layB_lagW3_eq_w23
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {x : Fin 4 → K}
    (hαR : MvPolynomial.eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAR : MvPolynomial.eval x (allDegA (complementPoly Q)) ≠ 0)
    (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4) :
    let R := complementPoly Q
    tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
      ∑ r : Fin 6, (-MvPolynomial.eval (splitProfX R x) (pderiv (w2V r) R) / MvPolynomial.eval x (allDegA R)) *
          η (Fin.insertNth (i.succAbove q) false (w2V r)) +
      ∑ p : Fin 4, (-MvPolynomial.eval (splitProfX R x) (pderiv (lagW3 p) R) / MvPolynomial.eval x (allDegA R)) *
          η (Fin.insertNth (i.succAbove q) false (lagW3 p)) := by
  intro R
  have hMAR : IsMultiAffine R := isMultiAffine_complementPoly hMA
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 hΔ
  set b := layB (x 0) (x 1) (x 2) (x 3)
  have hwt4 : Cube.weight (Fin.insertNth i true (lagW3 q) : Vertex 5) = 4 := by revert i q; decide
  have hmiss : missCoord (Fin.insertNth i true (lagW3 q)) = i.succAbove q := by revert i q; decide
  unfold tauUp
  rw [ite_eq_right (by omega : ¬ Cube.weight (Fin.insertNth i true (lagW3 q) : Vertex 5) < 4),
    ite_eq_left hwt4, hmiss]
  set m := i.succAbove q
  obtain ⟨hA, hB⟩ := eval_layB_A_B hMAR x m
  have hlow := lowVal_layB_eq_x4Val hMAR hΔR hαR hAR m
  unfold lowVal at hlow
  rw [hA, hB] at hlow
  have hlow_prof : update (lower4 b m) top4V (x4Val R x) = splitProfX R x := by
    rw [lower4_layB_aw3, splitProfX_eq_weightFin5]
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [update_self]; simp [show weightFin5 top4V = 4 by decide]
    · rw [update_of_ne hv]
      have hle : Cube.weight v ≤ 3 := by revert v hv; decide
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with h | h | h | h
      · have hw : weightFin5 v = 0 := Fin.ext h; simp [topProfile, hw, h]
      · have hw : weightFin5 v = 1 := Fin.ext h; simp [topProfile, hw, h]
      · have hw : weightFin5 v = 2 := Fin.ext h; simp [topProfile, hw, h]
      · have hw : weightFin5 v = 3 := Fin.ext h; simp [topProfile, hw, h]
  have hterm (v : Vertex 4) (hv : v ≠ top4V) :
      MvPolynomial.eval (lower4 b m) (pderiv v (killVarBT top4V R)) +
        x4Val R x * MvPolynomial.eval (lower4 b m) (pderiv v (pderiv top4V R)) =
      MvPolynomial.eval (splitProfX R x) (pderiv v R) := by
    have hpd : pderiv v R = killVarBT top4V (pderiv v R) + X top4V * pderiv top4V (pderiv v R) :=
      eq_killVarBT_add_X_mul_pderiv ((pderiv_degreeOf_le_bt v top4V R).trans (hMAR top4V))
    have hcomm : pderiv top4V (pderiv v R) = pderiv v (pderiv top4V R) := pderiv_comm_s1b top4V v R
    have hkcomm : killVarBT top4V (pderiv v R) = pderiv v (killVarBT top4V R) := by
      ext s; rw [coeff_killVarBT, coeff_pderiv, coeff_pderiv, coeff_killVarBT]
      have heq : (s + Finsupp.single v 1 : Vertex 4 →₀ ℕ) top4V = s top4V := by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hv), add_zero]
      rw [heq]; split_ifs <;> simp
    have htop0 : lower4 b m top4V = 0 := by rw [lower4_layB_aw3, topProfile_top4V]
    have hupd0 : update (lower4 b m) top4V 0 = lower4 b m := by
      funext u; by_cases hu : u = top4V
      · subst hu; rw [update_self, htop0]
      · rw [update_of_ne hu]
    rw [← hlow_prof, hpd, hkcomm, hcomm, map_add, map_mul, eval_X, update_self]
    have hk_ev : MvPolynomial.eval (update (lower4 b m) top4V (x4Val R x)) (pderiv v (killVarBT top4V R)) =
        MvPolynomial.eval (lower4 b m) (pderiv v (killVarBT top4V R)) := by
      conv_lhs => rw [← hkcomm, eval_killVarBT, update_idem, hupd0]
      rw [← hkcomm, eval_killVarBT, hupd0]
    have hp_ev : MvPolynomial.eval (update (lower4 b m) top4V (x4Val R x)) (pderiv v (pderiv top4V R)) =
        MvPolynomial.eval (lower4 b m) (pderiv v (pderiv top4V R)) := by
      have hd0 : (pderiv v (pderiv top4V R)).degreeOf top4V = 0 := by
        rw [← hcomm]
        exact degreeOf_pderiv_self_eq_zero_bt ((pderiv_degreeOf_le_bt v top4V R).trans (hMAR top4V))
      have hkill : killVarBT top4V (pderiv v (pderiv top4V R)) = pderiv v (pderiv top4V R) := by
        ext s; rw [coeff_killVarBT]
        split_ifs with hs
        · rfl
        · by_contra hne
          have hle := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))
          omega
      conv_lhs => rw [← hkill, eval_killVarBT, update_idem, hupd0]
    rw [hk_ev, hp_ev]
  have hcomb :
      -(offM R b η m * MvPolynomial.eval (lower4 b m) (pderiv top4V R) -
          MvPolynomial.eval (lower4 b m) (killVarBT top4V R) * offN R b η m) /
        MvPolynomial.eval (lower4 b m) (pderiv top4V R) ^ 2 =
      ∑ v ∈ Finset.univ.erase top4V,
        (-MvPolynomial.eval (splitProfX R x) (pderiv v R) / MvPolynomial.eval x (allDegA R)) *
          η (Fin.insertNth m false v) := by
    rw [hA, hB]
    have hB_eq : MvPolynomial.eval x (allDegB R) = -(x4Val R x * MvPolynomial.eval x (allDegA R)) := by
      have h1 := congrArg (· * MvPolynomial.eval x (allDegA R)) hlow
      rw [div_mul_cancel₀ _ hAR] at h1
      linear_combination -h1
    rw [hB_eq]
    unfold offM offN
    have hsum_low (f : Vertex 4 → K) :
        ∑ v : Vertex 4, f v * lowEta η m v =
          ∑ v ∈ Finset.univ.erase top4V, f v * η (Fin.insertNth m false v) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
      have htop_low : lowEta η m top4V = 0 := by simp [lowEta]
      rw [htop_low, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
      simp [lowEta, hvt]
    rw [hsum_low, hsum_low]
    have hnum :
        -((∑ v ∈ Finset.univ.erase top4V,
            eval (lower4 b m) (pderiv v (killVarBT top4V R)) * η (Fin.insertNth m false v)) *
            eval x (allDegA R) -
          -(x4Val R x * eval x (allDegA R)) *
            (∑ v ∈ Finset.univ.erase top4V,
              eval (lower4 b m) (pderiv v (pderiv top4V R)) * η (Fin.insertNth m false v))) =
        eval x (allDegA R) *
          ∑ v ∈ Finset.univ.erase top4V,
            (-eval (splitProfX R x) (pderiv v R)) * η (Fin.insertNth m false v) := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
      have ht := hterm v hvt
      linear_combination -(eval x (allDegA R) * η (Fin.insertNth m false v)) * ht
    rw [hnum]
    have hsum_div :
        eval x (allDegA R) *
          (∑ v ∈ Finset.univ.erase top4V,
            (-eval (splitProfX R x) (pderiv v R)) * η (Fin.insertNth m false v)) /
          eval x (allDegA R) ^ 2 =
        (∑ v ∈ Finset.univ.erase top4V,
          (-eval (splitProfX R x) (pderiv v R)) * η (Fin.insertNth m false v)) /
          eval x (allDegA R) := by
      field_simp [hAR]
    rw [hsum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hcomb]
  have hpart : (Finset.univ.erase top4V : Finset (Vertex 4)) =
      ({bot4V} ∪ Finset.univ.image singV) ∪ (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by
    decide
  have hd1 : Disjoint ({bot4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
      (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by decide
  have hd2 : Disjoint ({bot4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
  have hd3 : Disjoint (Finset.univ.image w2V) (Finset.univ.image lagW3) := by decide
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
  have hbot0 :
      ∑ v ∈ ({bot4V} : Finset (Vertex 4)),
        (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) *
          η (Fin.insertNth m false v) = 0 := by
    rw [Finset.sum_singleton, eval_splitProfX_pderiv_bot4V_eq_zero_aw3 hMA hvanQ hαR]; ring
  have hw1_0 :
      ∑ v ∈ Finset.univ.image singV,
        (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) *
          η (Fin.insertNth m false v) = 0 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by revert a b h; decide)]
    exact Finset.sum_eq_zero fun p _ ↦ by
      rw [eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hMA hvanQ hαR p]; ring
  rw [hbot0, hw1_0, zero_add, zero_add,
    Finset.sum_image (fun a _ b _ h ↦ by revert a b h; decide),
    Finset.sum_image (fun a _ b _ h ↦ by revert a b h; decide)]

/-- Along `t ↦ update (layU R (x 0) (x 1) (x 2) (x 3)) bot4V t`, BOTH `pderiv top4V R` and
`killVarBT top4V R` vanish identically (from `wronskian0 R = 0`, `clearedA1 R = 0`, `clearedB1 R = 0`)! -/
theorem eval_update_layU_bot4V_eq_zero [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hW0R : wronskian0 R = 0) (hA1R : clearedA1 R = 0) (hB1R : clearedB1 R = 0)
    {x : Fin 4 → K} (hαR : MvPolynomial.eval (midTriple x) (allDegAlpha R) ≠ 0) (t : K) :
    MvPolynomial.eval (update (layU R (x 0) (x 1) (x 2) (x 3)) bot4V t) (pderiv top4V R) = 0 ∧
    MvPolynomial.eval (update (layU R (x 0) (x 1) (x 2) (x 3)) bot4V t) (killVarBT top4V R) = 0 := by
  classical
  have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
  have hmid_x : midTriple x = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  set φ := x4Val R x
  have hupd (s : K) : update (layU R (x 0) (x 1) (x 2) (x 3)) bot4V s =
      topProfile s (x 2) (x 3) (fun _ ↦ φ) 0 := by
    funext v
    by_cases hv : v = bot4V
    · subst hv; rw [update_self]; simp [topProfile, show Cube.weight bot4V = 0 by decide]
    · rw [update_of_ne hv]; unfold layU topProfile
      have hne0 : Cube.weight v ≠ 0 := by revert v hv; decide
      rw [hx]; split_ifs with h0
      · exact absurd h0 hne0
      · rfl
      · rfl
      · rfl
      · rfl
  have hevA (s : K) : MvPolynomial.eval (update (layU R (x 0) (x 1) (x 2) (x 3)) bot4V s) (pderiv top4V R) =
      MvPolynomial.eval ![s, x 2, x 3, φ] (allDegA R) := by
    rw [hupd s, ← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMAR s (x 2) (x 3) φ).1
  have hevB (s : K) : MvPolynomial.eval (update (layU R (x 0) (x 1) (x 2) (x 3)) bot4V s) (killVarBT top4V R) =
      MvPolynomial.eval ![s, x 2, x 3, φ] (allDegB R) := by
    rw [hupd s, eval_killVarBT, topProfile_update_top4V, ← eval_topB]
    exact (eval_diag_topA_topB_eq_allDeg hMAR s (x 2) (x 3) φ).2
  -- Restrict `α, β` to the univariate line `s ↦ ![s, x 2, x 3]`
  let lm3 : Fin 3 → Polynomial K := ![Polynomial.X, Polynomial.C (x 2), Polynomial.C (x 3)]
  have hlm3_eval (G : MvPolynomial (Fin 3) K) (s : K) :
      (aeval lm3 G).eval s = MvPolynomial.eval ![s, x 2, x 3] G := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
      congr 1; fin_cases i <;> simp [lm3]
  have hlm3_deriv (G : MvPolynomial (Fin 3) K) :
      (aeval lm3 G).derivative = aeval lm3 (pderiv (0 : Fin 3) G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
        pderiv_X, smul_eq_mul, ih, map_add]
      fin_cases i <;> simp [lm3] <;> ring
  set pα : Polynomial K := aeval lm3 (allDegAlpha R)
  set pβ : Polynomial K := aeval lm3 (allDegBeta R)
  have hpα_ne : pα ≠ 0 := fun h0 ↦ hαR (by
    rw [hmid_x, ← hlm3_eval (allDegAlpha R) (x 1)]
    dsimp only [pα] at h0; rw [h0, Polynomial.eval_zero])
  have hwr_poly : pα * pβ.derivative = pβ * pα.derivative := by
    apply sub_eq_zero.mp
    rw [hlm3_deriv (allDegBeta R), hlm3_deriv (allDegAlpha R), ← map_mul, ← map_mul, ← map_sub]
    have h0 : allDegAlpha R * pderiv (0 : Fin 3) (allDegBeta R) -
        allDegBeta R * pderiv (0 : Fin 3) (allDegAlpha R) = 0 := hW0R
    rw [h0, map_zero]
  obtain ⟨c, hc⟩ := poly_wronskian_prop hpα_ne hwr_poly
  have hc_eq : -c = φ := by
    have h1 := congrArg (Polynomial.eval (x 1)) hc
    rw [Polynomial.eval_mul, Polynomial.eval_C, hlm3_eval, hlm3_eval] at h1
    dsimp only [φ, x4Val]
    rw [hmid_x] at hαR ⊢
    rw [h1]; field_simp [hαR]
  -- On the Zariski-open locus `pα.eval s ≠ 0`, `x4Val R ![x 0, s, x 2, x 3] = φ` and `A1 = B1 = 0`!
  have hgood (s : K) (hαs : pα.eval s ≠ 0) :
      eval ![s, x 2, x 3, φ] (allDegA R) = 0 ∧ eval ![s, x 2, x 3, φ] (allDegB R) = 0 := by
    have hαs' : eval (midTriple ![x 0, s, x 2, x 3]) (allDegAlpha R) ≠ 0 := by
      have hm : midTriple ![x 0, s, x 2, x 3] = ![s, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [hm, ← hlm3_eval]; exact hαs
    have hφs : x4Val R ![x 0, s, x 2, x 3] = φ := by
      have hm : midTriple ![x 0, s, x 2, x 3] = ![s, x 2, x 3] := by funext i; fin_cases i <;> rfl
      have h1 := congrArg (Polynomial.eval s) hc
      rw [Polynomial.eval_mul, Polynomial.eval_C, hlm3_eval, hlm3_eval] at h1
      dsimp only [x4Val]; rw [hm] at hαs' ⊢
      rw [h1, ← hc_eq]; field_simp [hαs']
    have hsh : shift4Val R ![x 0, s, x 2, x 3] = ![s, x 2, x 3, φ] := by
      funext i; fin_cases i <;> simp [shift4Val, hφs]
    have hA0 := eval_clearedA1 R ![x 0, s, x 2, x 3] hαs'
    rw [hA1R, map_zero, hsh] at hA0
    have hB0 := eval_clearedB1 R ![x 0, s, x 2, x 3] hαs'
    rw [hB1R, map_zero, hsh] at hB0
    exact ⟨(mul_eq_zero.mp hA0.symm).resolve_left (pow_ne_zero _ hαs'),
      (mul_eq_zero.mp hB0.symm).resolve_left (pow_ne_zero _ hαs')⟩
  -- Extend from `{s | pα.eval s ≠ 0}` to ALL `s : K` via univariate polynomial vanishing!
  let lm4 : Fin 4 → Polynomial K :=
    ![Polynomial.X, Polynomial.C (x 2), Polynomial.C (x 3), Polynomial.C φ]
  have hlm4_eval (G : MvPolynomial (Fin 4) K) (s : K) :
      (aeval lm4 G).eval s = eval ![s, x 2, x 3, φ] G := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
      congr 1; fin_cases i <;> simp [lm4]
  have hvan_poly (G : MvPolynomial (Fin 4) K)
      (hG : ∀ s : K, pα.eval s ≠ 0 → eval ![s, x 2, x 3, φ] G = 0) :
      eval ![t, x 2, x 3, φ] G = 0 := by
    have hq0 : aeval lm4 G = 0 := by
      by_contra hne
      obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ((aeval lm4 G).roots.toFinset ∪ pα.roots.toFinset)
      have hαs : pα.eval s ≠ 0 := fun h0 ↦
        hs (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpα_ne).mpr h0)))
      have hGs : (aeval lm4 G).eval s = 0 := by rw [hlm4_eval]; exact hG s hαs
      exact hs (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hGs)))
    rw [← hlm4_eval, hq0, Polynomial.eval_zero]
  rw [hevA t, hevB t]
  exact ⟨hvan_poly (allDegA R) fun s hs ↦ (hgood s hs).1,
    hvan_poly (allDegB R) fun s hs ↦ (hgood s hs).2⟩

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

/-! ### 4. Case B (`∀ r : Fin 6, clearedGradX R (w2V r) = 0`): Order `r ≥ 2` + `Sub1b` Exclusion -/

theorem degreeOf_shiftPolyBT_le_aw3 {σ : Type*} [DecidableEq σ] (U : σ → K)
    {F : MvPolynomial σ K} {v : σ} (hF : F.degreeOf v ≤ 1) :
    (shiftPolyBT U F).degreeOf v ≤ 1 := by
  have hdec := eq_killVarBT_add_X_mul_pderiv hF
  have hsh_eq : shiftPolyBT U F =
      shiftPolyBT U (killVarBT v F) + (X v + C (U v)) * shiftPolyBT U (pderiv v F) := by
    conv_lhs => rw [hdec]
    unfold shiftPolyBT; simp only [eval₂_add, eval₂_mul, eval₂_X]
  have hd1 : (shiftPolyBT U (killVarBT v F)).degreeOf v = 0 :=
    degreeOf_shiftPolyBT_eq_zero U (degreeOf_killVarBT_self v F)
  have hd2 : (shiftPolyBT U (pderiv v F)).degreeOf v = 0 :=
    degreeOf_shiftPolyBT_eq_zero U (degreeOf_pderiv_self_eq_zero_bt hF)
  rw [hsh_eq]
  refine (degreeOf_add_le v _ _).trans (max_le (by omega) ?_)
  refine (degreeOf_mul_le v _ _).trans ?_
  have hx1 : (X v + C (U v) : MvPolynomial σ K).degreeOf v ≤ 1 :=
    (degreeOf_add_le v _ _).trans (max_le (by simp) (by rw [degreeOf_C]; omega))
  omega

/-- When `∀ r : Fin 6, clearedGradX R (w2V r) = 0`, ALL 16 first partial derivatives of
`botTopDisc R` vanish at `midProf m`, forcing `2 ≤ globalMinOrderBT hR`! -/
theorem two_le_globalMinOrderBT_of_w2_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      topA (complementPoly Q) x₀ x₁ x₂ = 0 ∧ topB (complementPoly Q) x₀ x₁ x₂ = 0)
    (hW2_zero : ∀ r : Fin 6, clearedGradX (complementPoly Q) (w2V r) = 0) :
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1 := by
  classical
  set R := complementPoly Q
  have hCQ := (allDegCandidate_of_isBHCCPoly hQ).1
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 hΔ
  have hr_pos : 1 ≤ globalMinOrderBT hCR := globalMinOrderBT_pos hCR hαR hΔR
  by_contra hlt2
  have hr1 : globalMinOrderBT hCR = 1 := by omega
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hDp_ne hαR)
  simp only [map_mul, mul_ne_zero_iff] at hm
  have hDne : homogPartBT 1 (shiftPolyBT (midProf m) (botTopDisc R)) ≠ 0 := by
    rw [← hr1]; exact hDp_spec m hm.1
  let x : Fin 4 → K := ![0, m 0, m 1, m 2]
  have hmid : midTriple x = m := by funext i; fin_cases i <;> rfl
  have hαx : eval (midTriple x) (allDegAlpha R) ≠ 0 := by rw [hmid]; exact hm.2
  -- Show `eval (poleW0 R x) (pderiv v R) = 0` for ALL `v ≠ top4V`!
  have hpole_zero (v : Vertex 4) (hv : v ≠ top4V) : eval (poleW0 R x) (pderiv v R) = 0 := by
    have h_of_split (hsp : ∀ s : K, eval (splitProfX R (xShift0 R x s)) (pderiv v R) = 0) :
        eval (poleW0 R x) (pderiv v R) = 0 := by
      have h0 := hsp 0
      rwa [splitProfX_xShift0, add_zero, update_eq_self] at h0
    rcases v4_cases_ne_top_aw3 v hv with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩
    · exact h_of_split fun s ↦
        eval_splitProfX_pderiv_bot4V_eq_zero_aw3 hCQ.multiAffine hvanQ (by rwa [midTriple_xShift0])
    · exact h_of_split fun s ↦
        eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hCQ.multiAffine hvanQ
          (by rwa [midTriple_xShift0]) p
    · by_cases hk : k.1 < 6
      · set r : Fin 6 := ⟨k.1, hk⟩
        have hw : w23V k = w2V r := by fin_cases k <;> dsimp only at hk ⊢ <;> first | rfl | omega
        refine h_of_split fun s ↦ ?_
        rw [hw]
        have hαs : eval (midTriple (xShift0 R x s)) (allDegAlpha R) ≠ 0 := by rwa [midTriple_xShift0]
        have hcg := congrArg (MvPolynomial.eval (xShift0 R x s)) (hW2_zero r)
        rw [map_zero, eval_clearedGradX R (w2V r) (xShift0 R x s) hαs] at hcg
        exact (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hαs)
      · set q : Fin 4 := ⟨k.1 - 6, by omega⟩
        have hw : w23V k = lagW3 q := by fin_cases k <;> dsimp only at hk ⊢ <;> first | rfl | omega
        rw [hw]
        -- `poleW0 R x` sits at the `GenericPoleTriple R (-γ/α) (m 0) (m 1)`!
        set x₀_star : K := -eval m (allDegGamma R) / eval m (allDegAlpha R)
        have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) := by
          refine ⟨m 2, ?_, ?_⟩
          · have hm' : ![m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
            rw [hm']; exact hm.2
          · have hm' : ![m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
            rw [hm']; dsimp only [x₀_star]; field_simp [hm.2]; ring
        obtain ⟨hA0, hB0⟩ := hvanR x₀_star (m 0) (m 1) hgen
        have hpole_eq : poleW0 R x = topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) (x4Val R x) := by
          have h1 : poleW0 R x = splitProfX R (xShift0 R x 0) := by
            rw [splitProfX_xShift0, add_zero, update_eq_self]
          rw [h1, splitProfX_eq_weightFin5]
          have hxs0 : xShift0 R x 0 0 = x₀_star := by
            simp [xShift0, hmid, x₀_star]; ring
          have hxs1 : xShift0 R x 0 1 = m 0 := rfl
          have hxs2 : xShift0 R x 0 2 = m 1 := rfl
          have hxs3 : xShift0 R x 0 3 = m 2 := rfl
          have hφ : x4Val R (xShift0 R x 0) = x4Val R x := by
            unfold x4Val; rw [midTriple_xShift0]
          funext u
          have hle : Cube.weight u ≤ 4 := Cube.CountingCompletion.weight_le u
          rcases (show Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨
              Cube.weight u = 3 ∨ Cube.weight u = 4 by omega) with h | h | h | h | h
          · have hw' : weightFin5 u = 0 := Fin.ext h; simp [topProfile, hw', h, hxs0]
          · have hw' : weightFin5 u = 1 := Fin.ext h; simp [topProfile, hw', h, hxs1]
          · have hw' : weightFin5 u = 2 := Fin.ext h; simp [topProfile, hw', h, hxs2]
          · have hw' : weightFin5 u = 3 := Fin.ext h; simp [topProfile, hw', h, hxs3]
          · have hw' : weightFin5 u = 4 := Fin.ext h; simp [topProfile, hw', h, hφ]
        rw [hpole_eq]
        have hpd : pderiv (lagW3 q) R =
            killVarBT top4V (pderiv (lagW3 q) R) + X top4V * pderiv top4V (pderiv (lagW3 q) R) :=
          eq_killVarBT_add_X_mul_pderiv ((pderiv_degreeOf_le_bt (lagW3 q) top4V R).trans (hCR.multiAffine top4V))
        have hcomm : pderiv top4V (pderiv (lagW3 q) R) = pderiv (lagW3 q) (pderiv top4V R) :=
          pderiv_comm_s1b top4V (lagW3 q) R
        have hkcomm : killVarBT top4V (pderiv (lagW3 q) R) = pderiv (lagW3 q) (killVarBT top4V R) := by
          ext s; rw [coeff_killVarBT, coeff_pderiv, coeff_pderiv, coeff_killVarBT]
          have hne : lagW3 q ≠ top4V := (by decide : ∀ q' : Fin 4, lagW3 q' ≠ top4V) q
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hne), add_zero]; split_ifs <;> simp
        rw [hpd, hkcomm, hcomm, map_add, map_mul, eval_X]
        have hA_g : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) (x4Val R x))
            (pderiv (lagW3 q) (pderiv top4V R)) = 0 := by
          have h := layeredGradA_lagW3 hCR.multiAffine x₀_star (m 0) (m 1) (m 2) q
          rw [hA0] at h
          have h1 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) (x4Val R x))
              (pderiv (lagW3 q) (pderiv top4V R)) =
              eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0)
                (pderiv (lagW3 q) (pderiv top4V R)) := by
            have hd0 : (pderiv (lagW3 q) (pderiv top4V R)).degreeOf top4V = 0 := by
              rw [← hcomm]
              exact degreeOf_pderiv_self_eq_zero_bt
                ((pderiv_degreeOf_le_bt (lagW3 q) top4V R).trans (hCR.multiAffine top4V))
            have hkill : killVarBT top4V (pderiv (lagW3 q) (pderiv top4V R)) =
                pderiv (lagW3 q) (pderiv top4V R) := by
              ext s; rw [coeff_killVarBT]; split_ifs with hs
              · rfl
              · by_contra hne
                have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne)); omega
            rw [← hkill, eval_killVarBT, eval_killVarBT, topProfile_update_top4V, topProfile_update_top4V]
          rw [h1]; exact (by simpa [layeredGradA, diagTaylor1Vec] using h)
        have hB_g : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) (x4Val R x))
            (pderiv (lagW3 q) (killVarBT top4V R)) = 0 := by
          have h := layeredGradB_lagW3 hCR.multiAffine x₀_star (m 0) (m 1) (m 2) q
          rw [hB0] at h
          have h1 : eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) (x4Val R x))
              (pderiv (lagW3 q) (killVarBT top4V R)) =
              eval (topProfile x₀_star (m 0) (m 1) (fun _ ↦ m 2) 0)
                (pderiv (lagW3 q) R) := by
            rw [← hkcomm, eval_killVarBT, topProfile_update_top4V]
          rw [h1]; exact (by simpa [layeredGradB, diagTaylor1Vec] using h)
        rw [hA_g, hB_g, mul_zero, add_zero]
  -- Hence every degree-1 coefficient of `shiftPolyBT (midProf m) (botTopDisc R)` is `0`!
  apply hDne
  ext s
  rw [coeff_homogPartBT]
  change _ = (0 : K)
  split_ifs with hs1
  · have hsingle : ∃ v : Vertex 4, s = Finsupp.single v 1 := by
      have hsne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs1; simp at hs1
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hsne
      have hvpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hvle : s v ≤ 1 := by
        rw [← hs1, Finsupp.sum]
        exact Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _) hv
      refine ⟨v, Finsupp.ext fun w ↦ ?_⟩
      by_cases hw : w = v
      · subst hw; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hw)]
        by_contra hne
        have hws : w ∈ s.support := Finsupp.mem_support_iff.mpr hne
        have hsub : ({v, w} : Finset (Vertex 4)) ⊆ s.support := by
          intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hv
          · rw [Finset.mem_singleton.mp hy]; exact hws
        have h2 := Finset.sum_le_sum_of_subset (f := fun y ↦ s y) hsub
        rw [Finset.sum_pair (Ne.symm hw)] at h2
        have hsum : s.sum (fun _ e ↦ e) = ∑ y ∈ s.support, s y := rfl
        omega
    obtain ⟨v, rfl⟩ := hsingle
    have hcoeff_pd : (shiftPolyBT (midProf m) (botTopDisc R)).coeff (Finsupp.single v 1) =
        eval (midProf m) (pderiv v (botTopDisc R)) := by
      have hgen (F : MvPolynomial (Vertex 4) K) :
          (shiftPolyBT (midProf m) F).coeff (Finsupp.single v 1) = eval (midProf m) (pderiv v F) := by
        induction F using MvPolynomial.induction_on with
        | C a =>
          simp only [shiftPolyBT, eval₂_C, coeff_C, pderiv_C, map_zero]
          rw [ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))]
        | add p q hp hq =>
          simp only [shiftPolyBT, eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add] at hp hq ⊢
          rw [hp, hq]
        | mul_X p u ih =>
          have hsh : shiftPolyBT (midProf m) (p * X u) =
              shiftPolyBT (midProf m) p * (X u + C (midProf m u)) := by
            unfold shiftPolyBT; simp only [eval₂_mul, eval₂_X]
          have h0 (G : MvPolynomial (Vertex 4) K) : (shiftPolyBT (midProf m) G).coeff 0 = eval (midProf m) G := by
            rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, eval_shiftPolyBT_eq]
            simp
          rw [hsh, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_X',
            mul_comm (shiftPolyBT (midProf m) p) (C (midProf m u)), coeff_C_mul, pderiv_mul,
            map_add, map_mul, map_mul, pderiv_X, eval_X, ih]
          by_cases huv : u = v
          · subst huv
            simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
              not_false_eq_true, ↓reduceIte, tsub_self, h0, Pi.single_eq_same, map_one, mul_one]
            ring
          · simp only [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne huv, ne_eq,
              not_true_eq_false, ↓reduceIte, zero_add,
              Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) huv, map_zero,
              mul_zero, add_zero]
            ring
      exact hgen (botTopDisc R)
    rw [hcoeff_pd]
    by_cases hvt : v = top4V
    · subst hvt
      rw [pderiv_eq_zero_of_degreeOf_eq_zero (botTopDisc_deg_bot_top hCR.multiAffine).2, map_zero]
    · rw [← hmid, ← alpha_mul_pderiv_W0 hCR.multiAffine hΔR hαx v, hpole_zero v hvt, mul_zero]
  · rfl

/-- `Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))` vanishes on every
pure `W₃` displacement (`y v = 0` on `W₁ ∪ W₂`) because `topA R = topB R = 0` at `GenericPoleTriple R`! -/
theorem eval_Dr_van3_of_hvanR [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hvanR : ∀ x₀ x₁ x₂ : K, GenericPoleTriple R x₀ x₁ x₂ →
      topA R x₀ x₁ x₂ = 0 ∧ topB R x₀ x₁ x₂ = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (r : ℕ)
    (y : Vertex 4 → K) (hy : ∀ v : Vertex 4, Cube.weight v = 1 ∨ Cube.weight v = 2 → y v = 0) :
    eval y (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) = 0 := by
  set m := midTriple x
  set x₀_star : K := -eval m (allDegGamma R) / eval m (allDegAlpha R)
  have hm' : ![m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
  have hgen : GenericPoleTriple R x₀_star (m 0) (m 1) := by
    refine ⟨m 2, by rw [hm']; exact hαx, ?_⟩
    rw [hm']; dsimp only [x₀_star]; field_simp [hαx]; ring
  obtain ⟨hA0, hB0⟩ := hvanR x₀_star (m 0) (m 1) hgen
  -- For EVERY `t : K`, `eval (midProf m + t • y) (botTopDisc R) = 0`!
  have hall_t (t : K) : eval (fun v ↦ t * y v + midProf m v) (botTopDisc R) = 0 := by
    let w : Fin 4 → K := fun q ↦ t * y (lagW3 q) + m 2
    have hP_eq : update (update (fun v ↦ t * y v + midProf m v) bot4V 0) top4V 0 =
        topProfile 0 (m 0) (m 1) w 0 := by
      funext v
      rcases v4_cases_aw3 v with rfl | ⟨p, rfl⟩ | ⟨k, rfl⟩ | rfl
      · simp [update_self, update_of_ne (by decide : bot4V ≠ top4V), topProfile,
          show Cube.weight bot4V = 0 by decide]
      · have h1 : Cube.weight (singV p) = 1 := by revert p; decide
        have hnb : singV p ≠ bot4V := by revert p; decide
        have hnt : singV p ≠ top4V := by revert p; decide
        have hwf : weightFin5 (singV p) = 1 := Fin.ext h1
        rw [update_of_ne hnt, update_of_ne hnb, hy (singV p) (Or.inl h1), mul_zero, zero_add]
        simp [midProf, topProfile, h1, hwf]
      · by_cases hk : k.1 < 6
        · have h2 : Cube.weight (w23V k) = 2 := by fin_cases k <;> dsimp only at hk ⊢ <;> first | decide | omega
          have hnb : w23V k ≠ bot4V := by revert k; decide
          have hnt : w23V k ≠ top4V := by revert k; decide
          have hwf : weightFin5 (w23V k) = 2 := Fin.ext h2
          rw [update_of_ne hnt, update_of_ne hnb, hy (w23V k) (Or.inr h2), mul_zero, zero_add]
          simp [midProf, topProfile, h2, hwf]
        · set q : Fin 4 := ⟨k.1 - 6, by omega⟩
          have hw3 : w23V k = lagW3 q := by fin_cases k <;> dsimp only at hk ⊢ <;> first | rfl | omega
          have h3 : Cube.weight (lagW3 q) = 3 := wt_lagW3_eq3_s1a q
          have hnb : lagW3 q ≠ bot4V := (by decide : ∀ q' : Fin 4, lagW3 q' ≠ bot4V) q
          have hnt : lagW3 q ≠ top4V := (by decide : ∀ q' : Fin 4, lagW3 q' ≠ top4V) q
          have hidx : lagW3Idx (lagW3 q) = q := (by decide : ∀ q' : Fin 4, lagW3Idx (lagW3 q') = q') q
          have hwf : weightFin5 (lagW3 q) = 3 := Fin.ext h3
          rw [hw3, update_of_ne hnt, update_of_ne hnb]
          simp [midProf, topProfile, h3, hwf, hidx, w]
      · simp [update_self, topProfile, show Cube.weight top4V = 4 by decide]
    -- `botTopDisc R` is independent of `bot4V` and `top4V`!
    have hbt_inv (P : Vertex 4 → K) :
        eval P (botTopDisc R) = eval (update (update P bot4V 0) top4V 0) (botTopDisc R) := by
      have hk1 : killVarBT bot4V (botTopDisc R) = botTopDisc R := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs
        · rfl
        · by_contra hne
          have := monomial_le_degreeOf bot4V (mem_support_iff.mpr (Ne.symm hne))
          rw [(botTopDisc_deg_bot_top hMAR).1] at this; omega
      have hk2 : killVarBT top4V (botTopDisc R) = botTopDisc R := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs
        · rfl
        · by_contra hne
          have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))
          rw [(botTopDisc_deg_bot_top hMAR).2] at this; omega
      conv_lhs => rw [← hk2, eval_killVarBT, ← hk1, eval_killVarBT]
      refine congrArg (fun f ↦ MvPolynomial.eval f (botTopDisc R)) (funext fun v ↦ ?_)
      by_cases hv : v = top4V
      · subst hv; rw [update_of_ne (by decide : top4V ≠ bot4V), update_self, update_self]
      · by_cases hvb : v = bot4V
        · subst hvb; rw [update_self, update_of_ne (by decide : bot4V ≠ top4V), update_self]
        · rw [update_of_ne hv, update_of_ne hvb, update_of_ne hv, update_of_ne hvb]
    rw [hbt_inv, hP_eq]
    set P0 := topProfile 0 (m 0) (m 1) w 0
    have hPstar : update P0 bot4V x₀_star = topProfile x₀_star (m 0) (m 1) w 0 := by
      funext v; by_cases hv : v = bot4V
      · subst hv; rw [update_self]; simp [topProfile, show Cube.weight bot4V = 0 by decide]
      · rw [update_of_ne hv]; unfold P0 topProfile
        have hne0 : Cube.weight v ≠ 0 := by revert v hv; decide
        simp [hne0]
    have hA_star : eval (update P0 bot4V x₀_star) (pderiv top4V R) = 0 := by
      rw [hPstar, ← eval_topA, hA0, map_zero]
    have hB_star : eval (update P0 bot4V x₀_star) (killVarBT top4V R) = 0 := by
      rw [hPstar, eval_killVarBT, topProfile_update_top4V, ← eval_topB, hB0, map_zero]
    have hP0_bot : P0 bot4V = 0 := by simp [P0, topProfile, show Cube.weight bot4V = 0 by decide]
    have hupd0 : update P0 bot4V 0 = P0 := by
      funext u; by_cases hu : u = bot4V
      · subst hu; rw [update_self, hP0_bot]
      · rw [update_of_ne hu]
    have hA_lin : eval (update P0 bot4V x₀_star) (pderiv top4V R) =
        eval P0 (pderiv top4V R) + x₀_star * eval P0 (pderiv bot4V (pderiv top4V R)) := by
      have hdec := eq_killVarBT_add_X_mul_pderiv ((pderiv_degreeOf_le_bt top4V bot4V R).trans (hMAR bot4V))
      have h := congrArg (MvPolynomial.eval (update P0 bot4V x₀_star)) hdec
      simp only [map_add, map_mul, eval_X, update_self, eval_killVarBT, update_idem] at h
      have hd0 : (pderiv bot4V (pderiv top4V R)).degreeOf bot4V = 0 :=
        degreeOf_pderiv_self_eq_zero_bt ((pderiv_degreeOf_le_bt top4V bot4V R).trans (hMAR bot4V))
      have hkp : killVarBT bot4V (pderiv bot4V (pderiv top4V R)) = pderiv bot4V (pderiv top4V R) := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs
        · rfl
        · by_contra hne
          have := monomial_le_degreeOf bot4V (mem_support_iff.mpr (Ne.symm hne)); omega
      have hp_ev : eval (update P0 bot4V x₀_star) (pderiv bot4V (pderiv top4V R)) =
          eval P0 (pderiv bot4V (pderiv top4V R)) := by
        conv_lhs => rw [← hkp, eval_killVarBT, update_idem, hupd0]
      rw [hupd0, hp_ev] at h; exact h
    have hB_lin : eval (update P0 bot4V x₀_star) (killVarBT top4V R) =
        eval P0 (killVarBT top4V R) + x₀_star * eval P0 (pderiv bot4V (killVarBT top4V R)) := by
      have hdegB : (killVarBT top4V R).degreeOf bot4V ≤ 1 :=
        (degreeOf_killVarBT_le top4V bot4V R).trans (hMAR bot4V)
      have hdec := eq_killVarBT_add_X_mul_pderiv hdegB
      have h := congrArg (MvPolynomial.eval (update P0 bot4V x₀_star)) hdec
      simp only [map_add, map_mul, eval_X, update_self, eval_killVarBT, update_idem] at h
      have hd0 : (pderiv bot4V (killVarBT top4V R)).degreeOf bot4V = 0 :=
        degreeOf_pderiv_self_eq_zero_bt hdegB
      have hkp : killVarBT bot4V (pderiv bot4V (killVarBT top4V R)) = pderiv bot4V (killVarBT top4V R) := by
        ext s; rw [coeff_killVarBT]; split_ifs with hs
        · rfl
        · by_contra hne
          have := monomial_le_degreeOf bot4V (mem_support_iff.mpr (Ne.symm hne)); omega
      have hp_ev : eval (update P0 bot4V x₀_star) (pderiv bot4V (killVarBT top4V R)) =
          eval P0 (pderiv bot4V (killVarBT top4V R)) := by
        conv_lhs => rw [← hkp, eval_killVarBT, update_idem, hupd0]
      rw [hupd0, hp_ev] at h
      simpa only [eval_killVarBT] using h
    rw [hA_star] at hA_lin; rw [hB_star] at hB_lin
    -- Unfold `botTopDisc R` at `P0`!
    have hbt_eval : eval P0 (botTopDisc R) =
        eval P0 (pderiv bot4V (pderiv top4V R)) * eval P0 (killVarBT top4V R) -
        eval P0 (pderiv top4V R) * eval P0 (pderiv bot4V (killVarBT top4V R)) := by
      unfold botTopDisc botTopC11 botTopC00 botTopC10 botTopC01
      simp only [map_sub, map_mul, eval_killVarBT, hupd0]
      ring
    rw [hbt_eval]
    linear_combination eval P0 (pderiv bot4V (killVarBT top4V R)) * hA_lin -
      eval P0 (pderiv bot4V (pderiv top4V R)) * hB_lin
  -- Extract degree-`r` homogeneous part `eval y Dr = 0` from `t ↦ eval (t • y) (shiftPolyBT (midProf m) (botTopDisc R)) = 0`!
  let q : Polynomial K :=
    MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (y v) * Polynomial.X)
      (shiftPolyBT (midProf m) (botTopDisc R))
  have hq_eval (t : K) : q.eval t = 0 := by
    have hgen (F : MvPolynomial (Vertex 4) K) :
        (MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (y v) * Polynomial.X) F).eval t =
          eval (fun v ↦ t * y v) F := by
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [eval₂_add, Polynomial.eval_add, map_add, ha, hb]
      | mul_X a v ih =>
        simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          map_mul, eval_X, ih]; ring
    rw [hgen, eval_shiftPolyBT_eq]
    exact hall_t t
  have hq0 : q = 0 := Polynomial.funext fun t ↦ by rw [hq_eval t, Polynomial.eval_zero]
  have hq_coeff (F : MvPolynomial (Vertex 4) K) (d : ℕ) :
      (MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (y v) * Polynomial.X) F).coeff d =
        eval y (homogPartBT d F) := by
    have hsum_ev :
        MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (y v) * Polynomial.X) F =
          ∑ s ∈ F.support, MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (y v) * Polynomial.X)
            (monomial s (F.coeff s)) := by
      conv_lhs => rw [MvPolynomial.as_sum F]
      exact map_sum (MvPolynomial.eval₂Hom Polynomial.C (fun v ↦ Polynomial.C (y v) * Polynomial.X)) _ _
    rw [hsum_ev, Polynomial.finsetSum_coeff, eval_eq']
    have hmon (s : Vertex 4 →₀ ℕ) :
        (MvPolynomial.eval₂ Polynomial.C (fun v ↦ Polynomial.C (y v) * Polynomial.X)
          (monomial s (F.coeff s))).coeff d =
        if s.sum (fun _ e ↦ e) = d then F.coeff s * ∏ v ∈ s.support, y v ^ s v else 0 := by
      rw [eval₂_monomial, Finsupp.prod]
      have hprod : (∏ v ∈ s.support, (Polynomial.C (y v) * Polynomial.X) ^ s v) =
          Polynomial.C (∏ v ∈ s.support, y v ^ s v) * Polynomial.X ^ (s.sum fun _ e ↦ e) := by
        simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
        rfl
      rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hsd : s.sum (fun _ e ↦ e) = d
      · rw [ite_eq_left hsd.symm, ite_eq_left hsd]
      · rw [ite_eq_right (Ne.symm hsd), ite_eq_right hsd]
    simp_rw [hmon]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun s hs ↦ ?_
    · ext s; simp only [Finset.mem_filter, MvPolynomial.mem_support_iff, coeff_homogPartBT]
      by_cases hsd : s.sum (fun _ e ↦ e) = d
      · simp [hsd]
      · simp [hsd]
    · have hsd : s.sum (fun _ e ↦ e) = d :=
        isHomog_sum_eq_aw3 (homogPartBT_isHomogeneous d F) (MvPolynomial.mem_support_iff.mp hs)
      rw [coeff_homogPartBT, ite_eq_left hsd]
      congr 1
      exact Finset.prod_subset (Finset.subset_univ s.support) fun v _ hv ↦ by
        rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
  dsimp only [q] at hq0
  rw [← hq_coeff, hq0, Polynomial.coeff_zero]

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
      rw [Finset.sum_singleton, eval_splitProfX_pderiv_bot4V_eq_zero_aw3 hCQ.multiAffine hvanQ hαx]; ring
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
        rw [map_zero, eval_aeval_aw3] at hev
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
          simp only [map_zero, map_mul, map_sub, eval_aeval_aw3, eval_tauUpPoly]
          have hp := hpair i (Finset.mem_univ i) 0 (Finset.mem_univ 0) η
          rw [hH_eq, hL_eq] at hp
          simp only [map_mul] at hp
          linear_combination hp
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfull).resolve_left (mul_ne_zero (hG_poly_ne i) (hG_poly_ne 0)))
      refine MvPolynomial.funext fun z ↦ ?_
      have hev := congrArg (MvPolynomial.eval (embedEdge z)) hH'L'_poly
      simp only [map_mul, eval_aeval_aw3, eval_tauUpPoly,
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
      have hsd : s.sum (fun _ e ↦ e) = d := isHomog_sum_eq_aw3 hP (Finsupp.mem_support_iff.mp hs)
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
        have h1 := isHomog_sum_eq_aw3 hd0_hom (Finsupp.mem_support_iff.mp hs)
        have h2 := isHomog_sum_eq_aw3 (hA_hom 0 P_L dL' hPL_hom) (Finsupp.mem_support_iff.mp hs)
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
        simp only [map_sum, map_mul, eval_aeval_aw3]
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
        rw [map_zero, eval_aeval_aw3] at hev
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
            rw [eval_aeval_aw3]
            exact congrArg (fun f ↦ MvPolynomial.eval f G) (funext fun v ↦ eval_tauUpPoly R b η i v)
          have hGj : eval η (aeval (tauUpPoly R b j) G) = eval (tauUp R b η j) G := by
            rw [eval_aeval_aw3]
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
      isHomog_sum_eq_aw3 (homogPartBT_isHomogeneous k (shiftPolyBT U (topAt c R))) (by rw [heq]; exact hcs)
    have h2 : s.sum (fun _ e ↦ e) = a := isHomog_sum_eq_aw3 hLhom (Finsupp.mem_support_iff.mp hs)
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
