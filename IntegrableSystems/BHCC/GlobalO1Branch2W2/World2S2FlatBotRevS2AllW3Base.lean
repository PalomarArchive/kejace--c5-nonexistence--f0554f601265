module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Sub1a
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Sub1b
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Split

/-!
# Shared algebra for the singular and double-pole branches

Contains polynomial homogeneity, restriction, layer evaluation and minimal-order
lemmas used by the singular proofs. The standalone all-W3 exclusion remains in
`World2S2FlatBotRevS2AllW3` and is outside the solution's import cone.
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

theorem AllW3Shared.isHomog_sum_eq_aw3 {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (h : P.IsHomogeneous d) {s : σ →₀ ℕ} (hs : P.coeff s ≠ 0) :
    s.sum (fun _ e ↦ e) = d := by
  simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using h hs

private theorem sum_eq_isHomog_aw3 {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (h : ∀ s : σ →₀ ℕ, P.coeff s ≠ 0 → s.sum (fun _ e ↦ e) = d) : P.IsHomogeneous d := by
  intro s hs
  simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using h s hs

theorem AllW3Shared.eval_aeval_aw3 {σ τ : Type*} (f : σ → MvPolynomial τ K)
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
    · have := AllW3Shared.isHomog_sum_eq_aw3 hAB hc; omega
    · exact absurd rfl hc
  have hmax_eq : MA + MB = d := by
    have hne : homogPartBT (MA + MB) (A * B) ≠ 0 := by
      rw [hmul_max]; exact mul_ne_zero (hhom_ne A sA_max hsA_max) (hhom_ne B sB_max hsB_max)
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne
    have hc := MvPolynomial.mem_support_iff.mp hs
    rw [coeff_homogPartBT] at hc
    split_ifs at hc with hdeg
    · have := AllW3Shared.isHomog_sum_eq_aw3 hAB hc; omega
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
    have hdeg := AllW3Shared.isHomog_sum_eq_aw3 h hne
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs
    have hle : s v ≤ s.sum (fun _ e ↦ e) :=
      Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hv
    have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    omega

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
  rw [AllW3Shared.eval_aeval_aw3]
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
  have hdeg := AllW3Shared.isHomog_sum_eq_aw3 h (by rw [h1]; exact ht)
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

theorem AllW3Shared.eval_splitProfX_pderiv_bot4V_eq_zero_aw3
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
    rw [Finset.sum_singleton, AllW3Shared.eval_splitProfX_pderiv_bot4V_eq_zero_aw3 hMA hvanQ hαR]; ring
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
        AllW3Shared.eval_splitProfX_pderiv_bot4V_eq_zero_aw3 hCQ.multiAffine hvanQ (by rwa [midTriple_xShift0])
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
        AllW3Shared.isHomog_sum_eq_aw3 (homogPartBT_isHomogeneous d F) (MvPolynomial.mem_support_iff.mp hs)
      rw [coeff_homogPartBT, ite_eq_left hsd]
      congr 1
      exact Finset.prod_subset (Finset.subset_univ s.support) fun v _ hv ↦ by
        rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
  dsimp only [q] at hq0
  rw [← hq_coeff, hq0, Polynomial.coeff_zero]


end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
