module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1R2Rigid

/-!
# World II, Subcase S2, `FlatPropBotPoleVanishRevN1`: Unified `r ≥ 2` Setup & Exclusion (`World2S2FlatBotRevN1R2Setup`)

Derives the three unified `r ≥ 2` identities `(1)`, `(2)`, `(3')` and the `Dr` / `H` hypotheses
of `World2S2FlatBotRevN1R2Rigid` directly from `xShift0 R x s` (`s = 1` and `s = -1`), and
combines them with `rigid_revN1_r2_n0_zero`, `rigid_revN1_r2_n0_one`, and `revDirPoly` transport
to prove **`false_of_revN1_r2`** for **ALL `n₀ : Fin 4`** and **ALL `r ≥ 2`**!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.PoleJetGood
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### 1. General Order-`(k + r - 1)` PowerSeries Perturbation Lemma -/

private theorem coeff_eval₂_PS_monomial_diff_minOrder {σ : Type*} [Fintype σ] [DecidableEq σ]
    {r : ℕ} (hr : 2 ≤ r) {f g : σ → PowerSeries K}
    (hf0 : ∀ v, PowerSeries.coeff 0 (f v) = 0)
    (hg0 : ∀ v, PowerSeries.coeff 0 (g v) = 0)
    (hlt : ∀ v, ∀ n < r, PowerSeries.coeff n (f v) = PowerSeries.coeff n (g v)) :
    ∀ d : ℕ, ∀ s : σ →₀ ℕ, s.sum (fun _ e ↦ e) = d →
      (∀ n < d, PowerSeries.coeff n (eval₂ PowerSeries.C f (monomial s (1 : K))) = 0) ∧
      (∀ n < d, PowerSeries.coeff n (eval₂ PowerSeries.C g (monomial s (1 : K))) = 0) ∧
      PowerSeries.coeff d (eval₂ PowerSeries.C g (monomial s (1 : K))) =
        MvPolynomial.eval (fun w ↦ PowerSeries.coeff 1 (g w)) (monomial s (1 : K)) ∧
      (∀ n < d + r - 1,
        PowerSeries.coeff n (eval₂ PowerSeries.C f (monomial s (1 : K))) =
          PowerSeries.coeff n (eval₂ PowerSeries.C g (monomial s (1 : K)))) ∧
      (1 ≤ d →
        PowerSeries.coeff (d + r - 1) (eval₂ PowerSeries.C f (monomial s (1 : K))) -
          PowerSeries.coeff (d + r - 1) (eval₂ PowerSeries.C g (monomial s (1 : K))) =
        ∑ v : σ, MvPolynomial.eval (fun w ↦ PowerSeries.coeff 1 (g w))
          (pderiv v (monomial s (1 : K))) *
          (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v))) := by
  classical
  intro d
  induction d with
  | zero =>
    intro s hs
    have hs0 : s = 0 := by
      ext v
      by_contra hv
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hv
      have hmem : v ∈ s.support := Finsupp.mem_support_iff.mpr hv
      have hle : s v ≤ s.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (f := fun x ↦ s x) (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    subst hs0
    rw [show monomial (0 : σ →₀ ℕ) (1 : K) = 1 from by simp, eval₂_one, eval₂_one]
    exact ⟨fun n hn ↦ absurd hn (Nat.not_lt_zero n),
      fun n hn ↦ absurd hn (Nat.not_lt_zero n), by simp,
      fun _ _ ↦ rfl, fun h ↦ absurd h (by omega)⟩
  | succ d' ih =>
    intro s hs
    have hsne : s ≠ 0 := by
      intro h0; subst h0; simp at hs
    obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hsne
    have hsu : 1 ≤ s u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
    let s' : σ →₀ ℕ := s - Finsupp.single u 1
    have hs_eq : Finsupp.single u 1 + s' = s := by
      ext w
      by_cases hwu : w = u
      · subst hwu; simp only [Finsupp.add_apply, Finsupp.single_eq_same, s', Finsupp.tsub_apply]; omega
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hwu, s', Finsupp.tsub_apply,
          tsub_zero, zero_add]
    have hs'_sum : s'.sum (fun _ e ↦ e) = d' := by
      have h1 : (Finsupp.single u 1 + s').sum (fun _ e ↦ e) =
          (Finsupp.single u 1).sum (fun _ e ↦ e) + s'.sum (fun _ e ↦ e) :=
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [hs_eq, hs, Finsupp.sum_single_index rfl] at h1
      omega
    have hM_eq : monomial s (1 : K) = X u * monomial s' (1 : K) := by
      rw [show (X u : MvPolynomial σ K) = monomial (Finsupp.single u 1) 1 from rfl,
        monomial_mul_monomial, mul_one, hs_eq]
    set M' : MvPolynomial σ K := monomial s' (1 : K)
    set F : PowerSeries K := eval₂ PowerSeries.C f M'
    set G : PowerSeries K := eval₂ PowerSeries.C g M'
    set g₁ : σ → K := fun w ↦ PowerSeries.coeff 1 (g w)
    obtain ⟨hF_lt, hG_lt, hG_d', hFG_lt, hFG_top⟩ := ih s' hs'_sum
    have hevF : eval₂ PowerSeries.C f (monomial s (1 : K)) = f u * F := by
      rw [hM_eq, eval₂_mul, eval₂_X]
    have hevG : eval₂ PowerSeries.C g (monomial s (1 : K)) = g u * G := by
      rw [hM_eq, eval₂_mul, eval₂_X]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      rw [hevF, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases ha0 : ab.1 = 0
      · rw [ha0, hf0 u, zero_mul]
      · rw [hF_lt ab.2 (by omega), mul_zero]
    · intro n hn
      rw [hevG, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases ha0 : ab.1 = 0
      · rw [ha0, hg0 u, zero_mul]
      · rw [hG_lt ab.2 (by omega), mul_zero]
    · rw [hevG, PowerSeries.coeff_mul, Finset.sum_eq_single (1, d')]
      · rw [hM_eq, map_mul, eval_X, hG_d']
      · rintro ⟨a, b⟩ hab hne
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases ha0 : a = 0
        · rw [ha0, hg0 u, zero_mul]
        · have hb : b < d' := by
            simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
          rw [hG_lt b hb, mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
    · intro n hn
      rw [hevF, hevG, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases ha0 : ab.1 = 0
      · rw [ha0, hf0 u, hg0 u, zero_mul, zero_mul]
      · by_cases hb_lt : ab.2 < d'
        · rw [hF_lt ab.2 hb_lt, hG_lt ab.2 hb_lt, mul_zero, mul_zero]
        · rw [hlt u ab.1 (by omega), hFG_lt ab.2 (by omega)]
    · intro _
      have htop_eq : d' + 1 + r - 1 = d' + r := by omega
      rw [htop_eq, hevF, hevG, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        ← Finset.sum_sub_distrib]
      rcases Nat.eq_zero_or_pos d' with rfl | hd'_pos
      · -- `d' = 0`: `M' = 1`, `s' = 0`, `monomial s 1 = X u`!
        have hs'0 : s' = 0 := by
          ext v
          by_contra hv
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hv
          have hle : s' v ≤ s'.sum (fun _ e ↦ e) :=
            Finset.single_le_sum (f := fun x ↦ s' x) (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hv)
          omega
        have hM'1 : M' = 1 := by simp [M', hs'0]
        have hF1 : F = 1 := by simp [F, hM'1]
        have hG1 : G = 1 := by simp [G, hM'1]
        rw [zero_add, Finset.sum_eq_single (r, 0)]
        · rw [hF1, hG1, PowerSeries.coeff_zero_eq_constantCoeff, map_one, mul_one, mul_one,
            hM_eq, hM'1, mul_one]
          symm
          rw [Finset.sum_eq_single u]
          · simp
          · intro v _ hvu; simp [pderiv_X, Pi.single_eq_of_ne (Ne.symm hvu)]
          · intro h; exact absurd (Finset.mem_univ u) h
        · rintro ⟨a, b⟩ hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          have hb : b ≠ 0 := by
            intro hb0; apply hne; ext <;> [omega; exact hb0]
          rw [hF1, hG1, PowerSeries.coeff_one, if_neg hb, mul_zero, mul_zero, sub_self]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero r)) h
      · -- `d' ≥ 1`: split out `(r, d')` and `(1, d' + r - 1)`!
        have hm1 : (r, d') ∈ Finset.antidiagonal (d' + r) :=
          Finset.mem_antidiagonal.mpr (by omega)
        have hne12 : (1, d' + r - 1) ≠ (r, d') := by
          intro h; have := congrArg Prod.fst h; dsimp at this; omega
        have hm2 : (1, d' + r - 1) ∈ (Finset.antidiagonal (d' + r)).erase (r, d') :=
          Finset.mem_erase.mpr ⟨hne12, Finset.mem_antidiagonal.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
        have hrest0 : ∑ ab ∈ ((Finset.antidiagonal (d' + r)).erase (r, d')).erase (1, d' + r - 1),
            (PowerSeries.coeff ab.1 (f u) * PowerSeries.coeff ab.2 F -
             PowerSeries.coeff ab.1 (g u) * PowerSeries.coeff ab.2 G) = 0 := by
          refine Finset.sum_eq_zero fun ab hab ↦ ?_
          have hne2 := Finset.ne_of_mem_erase hab
          have hab1 := Finset.mem_of_mem_erase hab
          have hne1 := Finset.ne_of_mem_erase hab1
          have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab1)
          rcases ab with ⟨a, b⟩
          simp only [ne_eq, Prod.mk.injEq, not_and] at hne1 hne2
          by_cases ha0 : a = 0
          · rw [ha0, hf0 u, hg0 u, zero_mul, zero_mul, sub_self]
          · by_cases hb_lt : b < d'
            · rw [hF_lt b hb_lt, hG_lt b hb_lt, mul_zero, mul_zero, sub_self]
            · have ha_lt : a < r := by omega
              have hb_lt2 : b < d' + r - 1 := by omega
              rw [hlt u a ha_lt, hFG_lt b hb_lt2, sub_self]
        rw [hrest0, add_zero, hlt u 1 (by omega), hFG_lt d' (by omega)]
        have hdiff_split :
            (PowerSeries.coeff r (f u) * PowerSeries.coeff d' G -
              PowerSeries.coeff r (g u) * PowerSeries.coeff d' G) +
            (PowerSeries.coeff 1 (g u) * PowerSeries.coeff (d' + r - 1) F -
              PowerSeries.coeff 1 (g u) * PowerSeries.coeff (d' + r - 1) G) =
            MvPolynomial.eval g₁ M' * (PowerSeries.coeff r (f u) - PowerSeries.coeff r (g u)) +
            g₁ u * (PowerSeries.coeff (d' + r - 1) F - PowerSeries.coeff (d' + r - 1) G) := by
          rw [hG_d']; dsimp only [g₁]; ring
        rw [hdiff_split, hFG_top hd'_pos, hM_eq]
        have hpd (v : σ) :
            MvPolynomial.eval g₁ (pderiv v (X u * M')) =
              (if u = v then MvPolynomial.eval g₁ M' else 0) +
                g₁ u * MvPolynomial.eval g₁ (pderiv v M') := by
          simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
            Pi.single_apply]
          split_ifs <;> simp [g₁] <;> ring
        simp_rw [hpd, add_mul, Finset.sum_add_distrib]
        congr 1
        · symm
          rw [Finset.sum_eq_single u]
          · simp
          · intro v _ hvu; simp [Ne.symm hvu]
          · intro h; exact absurd (Finset.mem_univ u) h
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring

/-- **Order-`(k + r - 1)` Perturbation Formula for Minimum-Order Polynomials:**
if `homogPartBT m Ξ = 0` for all `m < k` (`1 ≤ k`), `r ≥ 2`, `f, g` vanish at order `0` and agree at
all orders `< r`, then `eval₂ C f Ξ` and `eval₂ C g Ξ` agree at all orders `< k + r - 1`, and at
order `k + r - 1` their difference is the exact directional derivative of `homogPartBT k Ξ` at
`g₁ := coeff 1 ∘ g` along `coeff r ∘ f - coeff r ∘ g`! -/
theorem coeff_eval₂_PS_diff_minOrder {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Ξ : MvPolynomial σ K) {k r : ℕ} (hk1 : 1 ≤ k) (hr : 2 ≤ r)
    (hk : ∀ m < k, homogPartBT m Ξ = 0)
    {f g : σ → PowerSeries K}
    (hf0 : ∀ v, PowerSeries.coeff 0 (f v) = 0)
    (hg0 : ∀ v, PowerSeries.coeff 0 (g v) = 0)
    (hlt : ∀ v, ∀ n < r, PowerSeries.coeff n (f v) = PowerSeries.coeff n (g v)) :
    (∀ n < k + r - 1,
      PowerSeries.coeff n (eval₂ PowerSeries.C f Ξ) =
        PowerSeries.coeff n (eval₂ PowerSeries.C g Ξ)) ∧
    PowerSeries.coeff (k + r - 1) (eval₂ PowerSeries.C f Ξ) -
      PowerSeries.coeff (k + r - 1) (eval₂ PowerSeries.C g Ξ) =
    ∑ v : σ, MvPolynomial.eval (fun w ↦ PowerSeries.coeff 1 (g w))
      (pderiv v (homogPartBT k Ξ)) *
      (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v)) := by
  classical
  have hge_k : ∀ s ∈ Ξ.support, k ≤ s.sum (fun _ e ↦ e) := by
    intro s hs
    by_contra hlt_k
    push Not at hlt_k
    have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff s) (hk (s.sum (fun _ e ↦ e)) hlt_k)
    rw [coeff_homogPartBT, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at hc
    exact mem_support_iff.mp hs hc
  have hdecomp (h : σ → PowerSeries K) (n : ℕ) :
      PowerSeries.coeff n (eval₂ PowerSeries.C h Ξ) =
        ∑ s ∈ Ξ.support, Ξ.coeff s *
          PowerSeries.coeff n (eval₂ PowerSeries.C h (monomial s (1 : K))) := by
    conv_lhs => rw [Ξ.as_sum, eval₂_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmon : monomial s (Ξ.coeff s) = C (Ξ.coeff s) * monomial s (1 : K) := by
      rw [C_mul_monomial, mul_one]
    rw [hmon, eval₂_mul, eval₂_C, PowerSeries.coeff_C_mul]
  constructor
  · intro n hn
    rw [hdecomp f n, hdecomp g n]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hds := hge_k s hs
    have hmo := coeff_eval₂_PS_monomial_diff_minOrder hr hf0 hg0 hlt (s.sum (fun _ e ↦ e)) s rfl
    rw [hmo.2.2.2.1 n (by omega)]
  · rw [hdecomp f (k + r - 1), hdecomp g (k + r - 1), ← Finset.sum_sub_distrib]
    have hsplit :
        ∑ s ∈ Ξ.support,
          (Ξ.coeff s * PowerSeries.coeff (k + r - 1) (eval₂ PowerSeries.C f (monomial s (1 : K))) -
           Ξ.coeff s * PowerSeries.coeff (k + r - 1) (eval₂ PowerSeries.C g (monomial s (1 : K)))) =
        ∑ s ∈ Ξ.support.filter (fun s ↦ s.sum (fun _ e ↦ e) = k),
          Ξ.coeff s *
            (PowerSeries.coeff (k + r - 1) (eval₂ PowerSeries.C f (monomial s (1 : K))) -
             PowerSeries.coeff (k + r - 1) (eval₂ PowerSeries.C g (monomial s (1 : K)))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Ξ.support (fun s ↦ s.sum (fun _ e ↦ e) = k)]
      have hrest0 : ∑ s ∈ Ξ.support.filter (fun s ↦ ¬ s.sum (fun _ e ↦ e) = k),
          (Ξ.coeff s * PowerSeries.coeff (k + r - 1) (eval₂ PowerSeries.C f (monomial s (1 : K))) -
           Ξ.coeff s * PowerSeries.coeff (k + r - 1) (eval₂ PowerSeries.C g (monomial s (1 : K)))) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hge := hge_k s (Finset.mem_filter.mp hs).1
        have hne := (Finset.mem_filter.mp hs).2
        have hmo := coeff_eval₂_PS_monomial_diff_minOrder hr hf0 hg0 hlt (s.sum (fun _ e ↦ e)) s rfl
        rw [hmo.2.2.2.1 (k + r - 1) (by omega), sub_self]
      rw [hrest0, add_zero]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsplit]
    have hterm :
        ∑ s ∈ Ξ.support.filter (fun s ↦ s.sum (fun _ e ↦ e) = k),
          Ξ.coeff s *
            (PowerSeries.coeff (k + r - 1) (eval₂ PowerSeries.C f (monomial s (1 : K))) -
             PowerSeries.coeff (k + r - 1) (eval₂ PowerSeries.C g (monomial s (1 : K)))) =
        ∑ s ∈ Ξ.support.filter (fun s ↦ s.sum (fun _ e ↦ e) = k),
          ∑ v : σ,
            Ξ.coeff s * MvPolynomial.eval (fun w ↦ PowerSeries.coeff 1 (g w))
              (pderiv v (monomial s (1 : K))) *
              (PowerSeries.coeff r (f v) - PowerSeries.coeff r (g v)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : s.sum (fun _ e ↦ e) = k := (Finset.mem_filter.mp hs).2
      have hmo := coeff_eval₂_PS_monomial_diff_minOrder hr hf0 hg0 hlt k s hsk
      rw [hmo.2.2.2.2 hk1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    unfold homogPartBT
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmon : monomial s (Ξ.coeff s) = C (Ξ.coeff s) * monomial s (1 : K) := by
      rw [C_mul_monomial, mul_one]
    rw [hmon, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      map_mul, eval_C]

/-! ### 2. `Dr`, `H`, and `theta1` Structural Helpers -/

private theorem allDegAlpha_rev_ne_r2s {Q : MvPolynomial (Vertex 4) K} (hα : allDegAlpha Q ≠ 0) :
    allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_r2s {Q : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc Q = 0) :
    allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

private theorem deriv_eval₂_poly_shift {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ K) (y : σ → K) (e : σ → K) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (y v) + Polynomial.C (e v) * Polynomial.X) P).derivative =
      eval₂ Polynomial.C (fun v ↦ Polynomial.C (y v) + Polynomial.C (e v) * Polynomial.X)
        (∑ v : σ, C (e v) * pderiv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [eval₂_add, map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p u ih =>
    simp only [eval₂_mul, eval₂_X, Polynomial.derivative_mul, ih, Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_mul, Polynomial.derivative_X, zero_add,
      zero_mul, mul_one]
    have hsum :
        (∑ v : σ, C (e v) * pderiv v (p * X u)) =
          (∑ v : σ, C (e v) * pderiv v p) * X u + C (e u) * p := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Pi.single_apply]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ ↦ by ring
      · rw [Finset.sum_eq_single u]
        · simp
        · intro v _ hvu; simp [Ne.symm hvu]
        · intro h; exact absurd (Finset.mem_univ u) h
    rw [hsum, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, eval₂_C]
    ring

private theorem eval_Dr_tr_of_layer_deriv_zero [CharZero K]
    {Dr : MvPolynomial (Vertex 4) K}
    (hlay : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), pderiv v Dr = 0)
    (y : Vertex 4 → K) (c : K) :
    eval (fun v ↦ y v + if Cube.weight v = 2 then c else 0) Dr = eval y Dr := by
  let e : Vertex 4 → K := fun v ↦ if Cube.weight v = 2 then 1 else 0
  let q : Polynomial K :=
    eval₂ Polynomial.C (fun v ↦ Polynomial.C (y v) + Polynomial.C (e v) * Polynomial.X) Dr
  have hq_eval (t : K) : q.eval t = eval (fun v ↦ y v + if Cube.weight v = 2 then t else 0) Dr := by
    rw [poly_eval_eval₂]
    refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
    dsimp only [e]
    split_ifs <;> simp
  have hq_deriv : q.derivative = 0 := by
    rw [deriv_eval₂_poly_shift]
    have hsum0 : (∑ v : Vertex 4, C (e v) * pderiv v Dr) = 0 := by
      have hfilt : (∑ v : Vertex 4, C (e v) * pderiv v Dr) =
          ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2), pderiv v Dr := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp only [e]; split_ifs <;> simp
      rw [hfilt, hlay]
    rw [hsum0, eval₂_zero]
  have hq_const : q = Polynomial.C (q.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_derivative_eq_zero hq_deriv)
  have h1 := congrArg (Polynomial.eval c) hq_const
  have h0 := congrArg (Polynomial.eval 0) hq_const
  simp only [Polynomial.eval_C, hq_eval] at h1 h0
  rw [h1, ← h0]
  refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
  split_ifs <;> simp

private theorem degreeOf_shiftPolyBT_le_one {σ : Type*} [DecidableEq σ]
    (base : σ → K) {P : MvPolynomial σ K} {v : σ} (hdeg : P.degreeOf v ≤ 1) :
    (shiftPolyBT base P).degreeOf v ≤ 1 := by
  classical
  unfold shiftPolyBT
  conv_lhs => rw [P.as_sum, eval₂_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  have hsv : s v ≤ 1 := (monomial_le_degreeOf v hs).trans hdeg
  have hprod_le : ∀ T : Finset σ,
      (∏ w ∈ T, (X w + C (base w) : MvPolynomial σ K) ^ s w).degreeOf v ≤
        if v ∈ T then s v else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha]
      refine (degreeOf_mul_le v _ _).trans ?_
      have hpow : ((X a + C (base a) : MvPolynomial σ K) ^ s a).degreeOf v ≤
          if a = v then s a else 0 := by
        refine (degreeOf_pow_le v _ _).trans ?_
        have h1 : (X a + C (base a) : MvPolynomial σ K).degreeOf v ≤ if a = v then 1 else 0 := by
          refine (degreeOf_add_le v _ _).trans (max_le ?_ (by simp))
          by_cases hav : a = v
          · subst hav; simp [degreeOf_X]
          · simp [degreeOf_X, hav, Ne.symm hav]
        calc s a * (X a + C (base a) : MvPolynomial σ K).degreeOf v
            ≤ s a * (if a = v then 1 else 0) := Nat.mul_le_mul_left _ h1
          _ = if a = v then s a else 0 := by split_ifs <;> simp
      refine (Nat.add_le_add hpow ih).trans ?_
      by_cases hav : a = v
      · subst hav; simp [ha]
      · simp [hav, Ne.symm hav]
  exact (hprod_le s.support).trans (by split_ifs <;> omega)

private theorem degreeOf_defY_le_one {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (Y : Vertex 4 → K) (n₀ : Fin 4) {v : Vertex 4} (hv : v ≠ lagW3 n₀) :
    (defY P Y (lagW3 n₀)).degreeOf v ≤ 1 := by
  have hbar0 (F : MvPolynomial (Vertex 4) K) : (barMap (lagW3 n₀) F).degreeOf v = 0 := by
    classical
    rw [degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
    have hc := mem_support_iff.mp hs
    rw [coeff_barMap] at hc
    split_ifs at hc with honly
    · exact Nat.le_of_eq (honly v hv)
    · exact absurd rfl hc
  have hB : (bsY P Y).degreeOf v ≤ 1 :=
    degreeOf_shiftPolyBT_le_one Y ((degreeOf_killVarBT_le top4V v P).trans (hMA v))
  have hA : (asY P Y).degreeOf v ≤ 1 :=
    degreeOf_shiftPolyBT_le_one Y ((pderiv_degreeOf_le_bt top4V v P).trans (hMA v))
  unfold defY defectPoly
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by rw [hbar0]; omega)
  · exact (degreeOf_mul_le v _ _).trans (by rw [hbar0]; omega)

private theorem w2Triple_mem_iff (n₀ : Fin 4) (v : Vertex 4) :
    let (u₀, u₁, u₂) := w2Triple n₀
    (v = u₀ ∨ v = u₁ ∨ v = u₂) ↔ (Cube.weight v = 2 ∧ v n₀ = false) := by
  revert n₀ v; decide

private theorem w2Triple_ne (n₀ : Fin 4) :
    (w2Triple n₀).1 ≠ (w2Triple n₀).2.1 ∧ (w2Triple n₀).1 ≠ (w2Triple n₀).2.2 ∧
    (w2Triple n₀).2.1 ≠ (w2Triple n₀).2.2 ∧
    (w2Triple n₀).1 ≠ top4V ∧ (w2Triple n₀).2.1 ≠ top4V ∧ (w2Triple n₀).2.2 ≠ top4V ∧
    (w2Triple n₀).1 ≠ lagW3 n₀ ∧ (w2Triple n₀).2.1 ≠ lagW3 n₀ ∧ (w2Triple n₀).2.2 ≠ lagW3 n₀ ∧
    lagW3 n₀ ≠ top4V := by
  revert n₀; decide

private theorem not_w2_or_lagW3_iff (n₀ : Fin 4) (v : Vertex 4) (hv : v ≠ top4V) :
    v ≠ lagW3 n₀ → v ≠ (w2Triple n₀).1 → v ≠ (w2Triple n₀).2.1 → v ≠ (w2Triple n₀).2.2 →
      Cube.weight v ≤ 1 ∨ v n₀ = true := by
  revert n₀ v hv; decide

private theorem theta1_xShift0_eq_thE1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (htopAB : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1)
    {x : Fin 4 → K} (hsr : IsSplitRegular (complementPoly Q) x)
    (hgn0 : eval (splitProfY (complementPoly Q) x) (pderiv (lagW3 n₀) (complementPoly Q)) ≠ 0)
    {s : K} (hs : s ≠ 0) (η : V5 → K) (m : Fin 5) :
    let R := complementPoly Q
    let L0 : Vertex 4 → K := fun v ↦ -eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)
    theta1 R (xShift0 R x s) η m =
      thE1 n₀ (L0 (lagW3 n₀)) (L0 (w2Triple n₀).1) (L0 (w2Triple n₀).2.1) m η := by
  intro R L0
  set u₀ := (w2Triple n₀).1
  set u₁ := (w2Triple n₀).2.1
  set u₂ := (w2Triple n₀).2.2
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMAR : IsMultiAffine R := hR.multiAffine
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_r2s hΔ
  have hα : eval (midTriple x) (allDegAlpha R) ≠ 0 := hsr.1
  have hAx : eval x (allDegA R) ≠ 0 := hsr.2.2.1
  -- First, relate `L0 v` to `-eval (poleW0 R x) (pderiv bot4V (pderiv v R)) / α`!
  have hL0_eq (v : Vertex 4) :
      -(eval (poleW0 R x) (pderiv bot4V (pderiv v R))) / eval (midTriple x) (allDegAlpha R) = L0 v := by
    set t : K := x 0 + eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R)
    have hx_eq : xShift0 R x t = x := by
      funext i; fin_cases i <;> simp [xShift0, t]
    have hAt : eval x (allDegA R) = eval (midTriple x) (allDegAlpha R) * t := by
      conv_lhs => rw [← hx_eq]
      exact eval_allDegA_xShift0 R hα t
    have hdeg : (pderiv v R).degreeOf bot4V ≤ 1 := (pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)
    have h1 := eval_update_of_degreeOf_le_one hdeg (poleW0 R x) (poleW0 R x bot4V + t)
    have h2 := eval_update_of_degreeOf_le_one hdeg (poleW0 R x) (poleW0 R x bot4V)
    rw [update_eq_self] at h2
    have hW0_0 : eval (poleW0 R x) (pderiv v R) = 0 :=
      eval_poleW0_pderiv_eq_zero_of_revN1_r2 hQ hΔ hr2 hα v
    have hsp : eval (splitProfX R x) (pderiv v R) =
        t * eval (poleW0 R x) (pderiv bot4V (pderiv v R)) := by
      conv_lhs => rw [← hx_eq]
      rw [splitProfX_xShift0, h1]
      linear_combination -h2 + hW0_0
    dsimp only [L0]
    rw [hsp, hAt]
    have ht : t ≠ 0 := fun ht0 ↦ hAx (by rw [hAt, ht0, mul_zero])
    field_simp [hα, ht]
  -- Second, `L0 v = 0` outside `{lagW3 n₀, u₀, u₁, u₂}` (for `v ≠ top4V`)!
  have hL0_zero (v : Vertex 4) (hvtop : v ≠ top4V)
      (h1 : v ≠ lagW3 n₀) (h2 : v ≠ u₀) (h3 : v ≠ u₁) (h4 : v ≠ u₂) : L0 v = 0 := by
    have hdisj := not_w2_or_lagW3_iff n₀ v hvtop h1 h2 h3 h4
    dsimp only [L0]
    rw [eval_splitProfX_pderiv_eq_zero_of_revN1 hQ hΔ hW0R htopAB hregR hother hsr hgn0 hvtop hdisj,
      neg_zero, zero_div]
  -- Third, `L0 u₀ + L0 u₁ + L0 u₂ = 0` from `wronskian1 R = 0`!
  have hsum_w2 : L0 u₂ = -(L0 u₀ + L0 u₁) := by
    have hW1 : wronskian1 R = 0 :=
      (wronskian1_zero_and_wronskian2_ne_zero_of_revN1 hQ hΔ hregR hn₀ hother).1
    have hlay := sum_layer_pderiv_splitProfX_eq_wronskian hMAR hΔR (1 : Fin 3) hα
    have hW1' : allDegAlpha R * pderiv 1 (allDegBeta R) -
        allDegBeta R * pderiv 1 (allDegAlpha R) = 0 := hW1
    rw [hW1', map_zero, mul_zero] at hlay
    have hsum0 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 (1 : Fin 3)),
        eval (splitProfX R x) (pderiv v R) = 0 :=
      (mul_eq_zero.mp hlay).resolve_left (pow_ne_zero 2 hα)
    have hfilt_eq :
        Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 (1 : Fin 3)) =
          Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; revert v; decide
    rw [hfilt_eq] at hsum0
    have hsub : ({u₀, u₁, u₂} : Finset (Vertex 4)) ⊆
        Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((w2Triple_mem_iff n₀ v).mp hv).1
    rw [← Finset.sum_sdiff hsub] at hsum0
    have hsdiff0 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) \
        ({u₀, u₁, u₂} : Finset (Vertex 4)), eval (splitProfX R x) (pderiv v R) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [Finset.mem_sdiff] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hv
      have hvt : v ≠ top4V := by rintro rfl; exact absurd hv.1 (by decide)
      have htrue : v n₀ = true := by
        cases h : v n₀
        · exfalso
          have hm := (w2Triple_mem_iff n₀ v).mpr ⟨hv.1, h⟩
          rcases hm with rfl | rfl | rfl
          · exact hv.2.1 rfl
          · exact hv.2.2.1 rfl
          · exact hv.2.2.2 rfl
        · rfl
      exact eval_splitProfX_pderiv_eq_zero_of_revN1 hQ hΔ hW0R htopAB hregR hother hsr hgn0 hvt
        (Or.inr htrue)
    rw [hsdiff0, zero_add] at hsum0
    obtain ⟨h01, h02, h12, _⟩ := w2Triple_ne n₀
    have h01' : u₀ ≠ u₁ := h01
    have h02' : u₀ ≠ u₂ := h02
    have h12' : u₁ ≠ u₂ := h12
    rw [Finset.sum_insert (by simp [h01', h02']), Finset.sum_pair h12'] at hsum0
    dsimp only [L0]
    field_simp [hAx]
    linear_combination -hsum0
  -- Combine with `theta1_xShift0`!
  rw [theta1_xShift0 hMAR hΔR hα hs η m]
  have hrew : (∑ v : Vertex 4, if v = top4V then (0 : K) else
      (-(eval (poleW0 R x) (pderiv bot4V (pderiv v R))) / eval (midTriple x) (allDegAlpha R) +
        s⁻¹ * (-(eval (poleW0 R x) (pderiv v R)) / eval (midTriple x) (allDegAlpha R))) *
        η (Fin.insertNth m false v)) =
      ∑ v : Vertex 4, if v = top4V then (0 : K) else L0 v * η (Fin.insertNth m false v) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v = top4V
    · simp [hv]
    · rw [ite_eq_right hv, ite_eq_right hv, eval_poleW0_pderiv_eq_zero_of_revN1_r2 hQ hΔ hr2 hα v,
        neg_zero, zero_div, mul_zero, add_zero, hL0_eq v]
  rw [hrew]
  obtain ⟨h01, h02, h12, h0t, h1t, h2t, h0l, h1l, h2l, hlt⟩ := w2Triple_ne n₀
  have h01' : u₀ ≠ u₁ := h01
  have h02' : u₀ ≠ u₂ := h02
  have h12' : u₁ ≠ u₂ := h12
  have h0t' : u₀ ≠ top4V := h0t
  have h1t' : u₁ ≠ top4V := h1t
  have h2t' : u₂ ≠ top4V := h2t
  have h0l' : u₀ ≠ lagW3 n₀ := h0l
  have h1l' : u₁ ≠ lagW3 n₀ := h1l
  have h2l' : u₂ ≠ lagW3 n₀ := h2l
  have hsub4 : ({lagW3 n₀, u₀, u₁, u₂} : Finset (Vertex 4)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hsub4]
  have hrest0 : ∑ v ∈ Finset.univ \ ({lagW3 n₀, u₀, u₁, u₂} : Finset (Vertex 4)),
      (if v = top4V then (0 : K) else L0 v * η (Fin.insertNth m false v)) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Finset.mem_sdiff] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    by_cases hvt : v = top4V
    · simp [hvt]
    · rw [ite_eq_right hvt, hL0_zero v hvt hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2, zero_mul]
  rw [hrest0, zero_add]
  rw [Finset.sum_insert (by simp [h0l'.symm, h1l'.symm, h2l'.symm]),
    Finset.sum_insert (by simp [h01', h02']),
    Finset.sum_pair h12',
    ite_eq_right hlt, ite_eq_right h0t', ite_eq_right h1t', ite_eq_right h2t', hsum_w2]
  unfold thE1 PoleJetGood.lo
  dsimp only [u₀, u₁, u₂]
  ring

/-! ### 3. Unified `r ≥ 2` Contradiction for `n₀ = 0` and `n₀ = 1` -/

private theorem wt_ins_true_r2s (j : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth j true v : Vertex 5) = Cube.weight v + 1 := by
  revert j v; decide

private theorem miss_ins_true_r2s (j : Fin 5) (v : Vertex 4) (h : Cube.weight v = 3) :
    missCoord (Fin.insertNth j true v) = j.succAbove (PoleJetGood.lagIdx v) := by
  revert j v; decide

private theorem wt_lagW3_r2s (n : Fin 4) : Cube.weight (lagW3 n) = 3 := by
  revert n; decide

private theorem lagIdx_lagW3_r2s (n : Fin 4) : PoleJetGood.lagIdx (lagW3 n) = n := by
  revert n; decide

private theorem genLowerZ_eq_of_low_agree [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (x : Fin 4 → K) (m : Fin 5) {η₁ η₂ : V5 → K}
    (hagree : ∀ M : V5, M m = false → η₁ M = η₂ M) :
    genLowerZ R x (etaSer η₁) m = genLowerZ R x (etaSer η₂) m := by
  unfold genLowerZ
  rw [eval₂_lowerA4_eq_pderiv_top4V hMA, eval₂_lowerA4_eq_pderiv_top4V hMA,
    eval₂_lowerB4_eq_killVarBT_top4V hMA, eval₂_lowerB4_eq_killVarBT_top4V hMA]
  have hlc : lowerCurveSer R x (etaSer η₁) m = lowerCurveSer R x (etaSer η₂) m := by
    funext v
    unfold lowerCurveSer
    split_ifs with hv
    · congr 1
      simp only [etaSer]
      congr 2
      exact hagree (Fin.insertNth m false v) (by simp)
    · rfl
  rw [hlc]

private theorem eval_eq_of_deg0_outside_r2s {F : MvPolynomial V4 K} {S : Finset V4}
    (hdeg : ∀ v : V4, v ∉ S → F.degreeOf v = 0) {y₁ y₂ : V4 → K}
    (hagree : ∀ v ∈ S, y₁ v = y₂ v) : eval y₁ F = eval y₂ F := by
  classical
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  by_cases hmem : v ∈ S
  · rw [hagree v hmem]
  · exfalso
    have hle := (monomial_le_degreeOf v hs).trans_eq (hdeg v hmem)
    exact Finsupp.mem_support_iff.mp hv (Nat.eq_zero_of_le_zero hle)

/-- **Core Unified `r ≥ 2` Setup Theorem:** for `n₀ ∈ {0, 1}`, derives `False` from `2 ≤ r`
and the exact hypotheses of `HypWorldIIS2FifthFlatPropBotPoleVanishRevN1`! -/
theorem false_of_revN1_r2_n0_zero_or_one [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (htopAB : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4} (hn₀_01 : n₀ = 0 ∨ n₀ = 1)
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1) :
    False := by
  classical
  set R := complementPoly Q
  have hQ_cand := (allDegCandidate_of_isBHCCPoly hQ).1
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMAR : IsMultiAffine R := hR.multiAffine
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_r2s hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_r2s hΔ
  have hX0 : clearedGradX R (lagW3 n₀) ≠ 0 :=
    (wronskian1_zero_and_wronskian2_ne_zero_of_revN1 hQ hΔ hregR hn₀ hother).2.2.1
  obtain ⟨DBT, hDBT_ne, hDBT_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hR
  have hDBT4_ne : rename (Fin.succ : Fin 3 → Fin 4) DBT ≠ 0 := fun h0 ↦
    hDBT_ne (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)
      (h0.trans (map_zero _).symm))
  have hprod_ne : splitRegPoly R * clearedGradY R (lagW3 n₀) * clearedGradX R (lagW3 n₀) *
      rename (Fin.succ : Fin 3 → Fin 4) DBT ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hregR hn₀) hX0) hDBT4_ne
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  have hsr : IsSplitRegular R x := (eval_splitRegPoly_ne_zero_iff R x).mp hx.1.1.1
  have hαx : eval (midTriple x) (allDegAlpha R) ≠ 0 := hsr.1
  have hAx : eval x (allDegA R) ≠ 0 := hsr.2.2.1
  have hgn0 : eval (splitProfY R x) (pderiv (lagW3 n₀) R) ≠ 0 := by
    have h1 := hx.1.1.2
    rw [eval_clearedGradY R (lagW3 n₀) x hsr.1 hsr.2.1] at h1
    exact right_ne_zero_of_mul h1
  have hgx0 : eval (splitProfX R x) (pderiv (lagW3 n₀) R) ≠ 0 := by
    have h1 := hx.1.2
    rw [eval_clearedGradX R (lagW3 n₀) x hsr.1] at h1
    exact right_ne_zero_of_mul h1
  set r := globalMinOrderBT hR
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  have hDr_ne : Dr ≠ 0 := hDBT_spec (midTriple x) hx.2
  have hDr_van : ∀ m < r, homogPartBT m (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
    fun m hm ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hR hm (midTriple x)
  have hDr_deg : ∀ v : V4, v n₀ = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V →
      Dr.degreeOf v = 0 :=
    botTopDisc_degreeOf_eq_zero_of_N1 hR hαR hΔR hregR hother hsr hgn0
  have hDr_tr : ∀ (y : V4 → K) (c : K),
      eval (fun v ↦ y v + if Cube.weight v = 2 then c else 0) Dr = eval y Dr :=
    eval_Dr_tr_of_layer_deriv_zero (homogPartBT_globalMinOrder_layer_deriv_zero hR hαR hΔR 1 (midTriple x))
  have hDr_w2 : ∀ y : V4 → K, (∀ v : V4, Cube.weight v = 2 → y v = 0) → eval y Dr = 0 := by
    intro y hy
    let w : V4 → K := fun v ↦ if Cube.weight v = 1 then y v else 0
    have heq : eval y Dr = eval w Dr := by
      refine eval_eq_of_deg0_outside_r2s (S := Finset.univ.filter fun v : V4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2) ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hv
        have hdisj : Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V := by revert v hv; decide
        exact hDr_deg v (Or.inr hdisj)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with h1 | h2
        · simp [w, h1]
        · simp [w, h2, hy v h2]
    rw [heq]
    exact eval_wt1_homogPartBT_botTopDisc_rev_eq_zero hQ_cand.multiAffine hα htopAB (midTriple x) w
      (fun v hv ↦ by simp [w, hv]) r
  -- Define `L0`, `φ₀`, `a`, `b` and upper base profile `Y`:
  set L0 : Vertex 4 → K := fun v ↦ -eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)
  set φ₀ : K := L0 (lagW3 n₀)
  set a : K := L0 (w2Triple n₀).1
  set b : K := L0 (w2Triple n₀).2.1
  have hφ : φ₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hgx0) hAx
  have hth (s : K) (hs : s ≠ 0) (η : V5 → K) (m : Fin 5) :
      theta1 R (xShift0 R x s) η m = thE1 n₀ φ₀ a b m η :=
    theta1_xShift0_eq_thE1 hQ hΔ hW0R htopAB hregR hn₀ hother hr2 hsr hgn0 hs η m
  set Y := oneStepProfY R x 0
  have hAY : eval Y (pderiv top4V R) ≠ 0 := by
    have h1 := hsr.2.2.2
    have heq : eval Y (pderiv top4V R) = eval (shift4Val R x) (allDegA R) := by
      unfold Y oneStepProfY
      rw [eval_pderiv_top4V_layer_allDeg hMAR]
      refine congrArg (fun f ↦ eval f (allDegA R)) (funext fun i ↦ ?_)
      fin_cases i <;> rfl
    rwa [heq]
  set q₀ := lagW3 n₀
  set Ξ := defY R Y q₀
  have hΞ_ne : Ξ ≠ 0 := fun h0 ↦ botTopDisc_ne_zero hR (botTopDisc_eq_zero_of_defY hMAR Y n₀ hAY h0)
  have hex : ∃ k, homogPartBT k Ξ ≠ 0 := exists_homogPartBT_ne_zero hΞ_ne
  set k := Nat.find hex
  have hH_ne : homogPartBT k Ξ ≠ 0 := Nat.find_spec hex
  have hk_lt : ∀ m < k, homogPartBT m Ξ = 0 := fun m hm ↦ by
    by_contra h'; exact Nat.find_min hex hm h'
  set H := homogPartBT k Ξ
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    apply hH_ne
    dsimp only [H]
    rw [hk0]
    ext s
    rw [coeff_homogPartBT, MvPolynomial.coeff_zero]
    split_ifs with hs0
    · have hs_eq : s = 0 := by
        ext v; by_contra hv
        simp only [Finsupp.coe_zero, Pi.zero_apply] at hv
        have hle : s v ≤ s.sum (fun _ e ↦ e) :=
          Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hv)
        omega
      subst hs_eq
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      dsimp only [Ξ, defY]
      rw [eval_defectPoly]
      have hbp : barPt q₀ (0 : V4 → K) = 0 := by funext v; simp [barPt]
      rw [hbp]; simp
    · rfl
  have hHhom : H.IsHomogeneous k := homogPartBT_isHomogeneous k Ξ
  have hHtop : H.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V Ξ).trans_eq (degreeOf_top_defY hMAR Y n₀))
  have hHMA : ∀ v : V4, v ≠ q₀ → H.degreeOf v ≤ 1 := fun v hv ↦
    (degreeOf_homogPartBT_le k v Ξ).trans (degreeOf_defY_le_one hMAR Y n₀ hv)
  have hHbar : barMap q₀ H = 0 := by
    have := barMap_wPart_homogPart_defect q₀ (bsY R Y) (asY R Y) ∅ 0 k
    have hw : wPart (∅ : Finset V4) 0 H = H := by
      ext s; rw [coeff_wPart, if_pos (by simp [wDegS])]
    rwa [show wPart (∅ : Finset V4) 0 (homogPartBT k (defectPoly q₀ (bsY R Y) (asY R Y))) = H from hw] at this
  have hA0 : eval 0 (asY R Y) ≠ 0 := by
    rw [asY, eval_shiftPolyBT_eq]; simpa using hAY
  -- Helper: properties of `d_s` at `xShift0 R x s` (`s ≠ 0`)!
  have hAs_ne (s : K) (hs : s ≠ 0) : eval (xShift0 R x s) (allDegA R) ≠ 0 := by
    rw [eval_allDegA_xShift0 R hαx s]; exact mul_ne_zero hαx hs
  have hαs_ne (s : K) : eval (midTriple (xShift0 R x s)) (allDegAlpha R) ≠ 0 := by
    rwa [midTriple_xShift0]
  have hYs (s : K) : oneStepProfY R (xShift0 R x s) 0 = Y := oneStepProfY_xShift0 R x s 0
  have h_bs_as_cross (s : K) (hs : s ≠ 0) (η : V5 → K) (j l : Fin 5) :
      let d (i : Fin 5) (v : V4) : PowerSeries K :=
        genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (Y v)
      eval₂ PowerSeries.C (d j) (bsY R Y) * eval₂ PowerSeries.C (d l) (asY R Y) =
        eval₂ PowerSeries.C (d l) (bsY R Y) * eval₂ PowerSeries.C (d j) (asY R Y) := by
    intro d
    have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
    have hcross := allDeg_oneStep_general_series_cross_eq hMAR hR.consistent (hAs_ne s hs)
      (etaSer η) hu0 j l 0
    unfold genUpBSer genUpASer at hcross
    have hdY (i : Fin 5) : genUpSer R (xShift0 R x s) (etaSer η) i 0 =
        fun v ↦ PowerSeries.C (Y v) + d i v := by funext v; simp [d]
    have htop_s (i : Fin 5) : genUpSer R (xShift0 R x s) (etaSer η) i 0 top4V = 0 := by
      unfold genUpSer
      have hw : Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
        rw [wt_ins_true_r2s]; decide
      rw [dif_neg (by omega), if_neg (by omega), map_zero]
    have hB (i : Fin 5) : eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) i 0) R =
        eval₂ PowerSeries.C (d i) (bsY R Y) := by
      have h1 : eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) i 0) (killVarBT top4V R) =
          eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) i 0) R := by
        rw [eval₂_killVarBT]; congr 1; funext v
        by_cases hv : v = top4V
        · subst hv; rw [update_self, htop_s]
        · rw [update_of_ne hv]
      rw [← h1, bsY, ← eval₂_PS_eq_shiftPolyBT, ← hdY]
    have hA (i : Fin 5) : eval₂ PowerSeries.C (genUpSer R (xShift0 R x s) (etaSer η) i 0) (pderiv top4V R) =
        eval₂ PowerSeries.C (d i) (asY R Y) := by
      rw [asY, ← eval₂_PS_eq_shiftPolyBT, ← hdY]
    rwa [hB, hB, hA, hA] at hcross
  have hd_coeff0 (s : K) (hs : s ≠ 0) (η : V5 → K) (i : Fin 5) (v : V4) :
      PowerSeries.coeff 0 (genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (Y v)) = 0 := by
    have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
    rw [map_sub, coeff_zero_genUpSer hMAR hΔR (hαs_ne s) (hAs_ne s hs) hu0, hYs s,
      PowerSeries.coeff_zero_C, sub_self]
  have hd_coeff1 (s : K) (hs : s ≠ 0) (η : V5 → K) (i : Fin 5) :
      (fun v ↦ PowerSeries.coeff 1
        (genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (Y v))) =
      phiE1 n₀ φ₀ a b i η := by
    funext v
    rw [coeff_one_genUpSer_sub]
    unfold phiE1
    congr 1
    funext m e
    exact hth s hs e m
  -- (1) Same-group linear invariance `hsame`:
  have hsame : ∀ (η : V5 → K) (j j' : Fin 5), j.succAbove n₀ = j'.succAbove n₀ →
      eval (phiE1 n₀ φ₀ a b j η) H = eval (phiE1 n₀ φ₀ a b j' η) H := by
    intro η j j' hjj'
    have h1 := defect_identity_generic hMAR hR.consistent hΔR (hαs_ne 1) (hAs_ne 1 one_ne_zero)
      (by rwa [hYs 1]) n₀ k (by simpa only [hYs 1] using hk_lt) η j j' hjj'
    rw [hYs 1] at h1
    have hmt (i : Fin 5) :
        PoleJetGood.mt (fun e ↦ e) (fun m e ↦ theta1 R (xShift0 R x 1) e m) i η =
          phiE1 n₀ φ₀ a b i η := by
      unfold phiE1; congr 1; funext m e; exact hth 1 one_ne_zero e m
    rwa [hmt j, hmt j'] at h1
  -- (2) Diff-group 2nd-difference invariance `hdiff2` (at `s = 1`):
  have hdiff2 : ∀ (η va vb : V5 → K) (j l : Fin 5), j.succAbove n₀ ≠ l.succAbove n₀ →
      (∀ M : V5, M (j.succAbove n₀) = false → va M = 0) →
      (∀ M : V5, M (l.succAbove n₀) = false → vb M = 0) →
      diff2V5 (fun e ↦ eval (phiE1 n₀ φ₀ a b j e) H - eval (phiE1 n₀ φ₀ a b l e) H) η va vb = 0 := by
    intro η va vb j l _ hva hvb
    let d1 (e : V5 → K) (i : Fin 5) (v : V4) : PowerSeries K :=
      genUpSer R (xShift0 R x 1) (etaSer e) i 0 v - PowerSeries.C (Y v)
    let Fbar (m : Fin 5) (e : V5 → K) : K :=
      let dp : V4 → PowerSeries K :=
        barPt q₀ (fun _ ↦ genLowerZ R (xShift0 R x 1) (etaSer e) m - PowerSeries.C (Y q₀))
      PowerSeries.coeff k (eval₂ PowerSeries.C dp (bsY R Y) * (eval₂ PowerSeries.C dp (asY R Y))⁻¹)
    have hFbar_agree (m : Fin 5) (e₁ e₂ : V5 → K) (h : ∀ M : V5, M m = false → e₁ M = e₂ M) :
        Fbar m e₁ = Fbar m e₂ := by
      dsimp only [Fbar]
      rw [genLowerZ_eq_of_low_agree hMAR (xShift0 R x 1) m h]
    have hval_diff (e : V5 → K) :
        (eval 0 (asY R Y) ^ 2)⁻¹ *
          (eval (phiE1 n₀ φ₀ a b j e) H - eval (phiE1 n₀ φ₀ a b l e) H) =
        Fbar (j.succAbove n₀) e - Fbar (l.succAbove n₀) e := by
      have hcr := h_bs_as_cross 1 one_ne_zero e j l
      let A (i : Fin 5) := eval₂ PowerSeries.C (d1 e i) (asY R Y)
      let B (i : Fin 5) := eval₂ PowerSeries.C (d1 e i) (bsY R Y)
      let Ab (i : Fin 5) := eval₂ PowerSeries.C (barPt q₀ (d1 e i)) (asY R Y)
      let Bb (i : Fin 5) := eval₂ PowerSeries.C (barPt q₀ (d1 e i)) (bsY R Y)
      let Xd (i : Fin 5) := eval₂ PowerSeries.C (d1 e i) Ξ
      have hA_c0 (i : Fin 5) : PowerSeries.coeff 0 (A i) = eval 0 (asY R Y) := by
        dsimp only [A]; rw [coeff_zero_eval₂_PS_bt]
        exact congrArg (fun z ↦ eval z (asY R Y)) (funext fun v ↦ hd_coeff0 1 one_ne_zero e i v)
      have hAb_c0 (i : Fin 5) : PowerSeries.coeff 0 (Ab i) = eval 0 (asY R Y) := by
        dsimp only [Ab]; rw [coeff_zero_eval₂_PS_bt]
        refine congrArg (fun z ↦ eval z (asY R Y)) (funext fun v ↦ ?_)
        unfold barPt; split_ifs
        · exact hd_coeff0 1 one_ne_zero e i q₀
        · simp
      have hA_inv (i : Fin 5) : A i * (A i)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel (A i) (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA_c0]; exact hA0)
      have hAb_inv (i : Fin 5) : Ab i * (Ab i)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel (Ab i) (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hAb_c0]; exact hA0)
      have hX_id (i : Fin 5) : Xd i * (A i)⁻¹ * (Ab i)⁻¹ = Bb i * (Ab i)⁻¹ - B i * (A i)⁻¹ := by
        have hXd : Xd i = Bb i * A i - B i * Ab i := by
          dsimp only [Xd, Ξ, defY, defectPoly, Bb, A, B, Ab]
          simp only [eval₂_sub, eval₂_mul, eval₂_barMap]
        rw [hXd, sub_mul, sub_mul]
        have h1 : Bb i * A i * (A i)⁻¹ * (Ab i)⁻¹ = Bb i * (Ab i)⁻¹ := by
          calc Bb i * A i * (A i)⁻¹ * (Ab i)⁻¹
              = Bb i * (A i * (A i)⁻¹) * (Ab i)⁻¹ := by ring
            _ = Bb i * (Ab i)⁻¹ := by rw [hA_inv i, mul_one]
        have h2 : B i * Ab i * (A i)⁻¹ * (Ab i)⁻¹ = B i * (A i)⁻¹ := by
          calc B i * Ab i * (A i)⁻¹ * (Ab i)⁻¹
              = B i * (A i)⁻¹ * (Ab i * (Ab i)⁻¹) := by ring
            _ = B i * (A i)⁻¹ := by rw [hAb_inv i, mul_one]
        rw [h1, h2]
      have hBA_eq : B j * (A j)⁻¹ = B l * (A l)⁻¹ := by
        calc B j * (A j)⁻¹
            = (B j * A l) * (A j)⁻¹ * (A l)⁻¹ := by
                calc B j * (A j)⁻¹ = B j * (A j)⁻¹ * (A l * (A l)⁻¹) := by rw [hA_inv l, mul_one]
                  _ = (B j * A l) * (A j)⁻¹ * (A l)⁻¹ := by ring
          _ = (B l * A j) * (A j)⁻¹ * (A l)⁻¹ := by rw [hcr]
          _ = B l * (A j * (A j)⁻¹) * (A l)⁻¹ := by ring
          _ = B l * (A l)⁻¹ := by rw [hA_inv j, mul_one]
      have hps_eq : Xd j * (A j)⁻¹ * (Ab j)⁻¹ - Xd l * (A l)⁻¹ * (Ab l)⁻¹ =
          Bb j * (Ab j)⁻¹ - Bb l * (Ab l)⁻¹ := by
        rw [hX_id j, hX_id l, hBA_eq]; ring
      have hinv0 (i : Fin 5) : PowerSeries.coeff 0 ((A i)⁻¹ * (Ab i)⁻¹) = (eval 0 (asY R Y) ^ 2)⁻¹ := by
        have h1 : PowerSeries.coeff 0 (A i)⁻¹ = (eval 0 (asY R Y))⁻¹ := by
          have hm := congrArg PowerSeries.constantCoeff (hA_inv i)
          rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, hA_c0] at hm
          field_simp [hA0]; linear_combination hm
        have h2 : PowerSeries.coeff 0 (Ab i)⁻¹ = (eval 0 (asY R Y))⁻¹ := by
          have hm := congrArg PowerSeries.constantCoeff (hAb_inv i)
          rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, hAb_c0] at hm
          field_simp [hA0]; linear_combination hm
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff, h1, h2]
        field_simp [hA0]
      have hck (i : Fin 5) : PowerSeries.coeff k (Xd i * (A i)⁻¹ * (Ab i)⁻¹) =
          (eval 0 (asY R Y) ^ 2)⁻¹ * eval (phiE1 n₀ φ₀ a b i e) H := by
        rw [mul_assoc, PowerSeries.coeff_mul, Finset.sum_eq_single (k, 0)]
        · obtain ⟨_, hk'⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 1 one_ne_zero e i)
          rw [hinv0 i]
          dsimp only [Xd, d1]
          rw [hk', hd_coeff1 1 one_ne_zero e i]; ring
        · rintro ⟨a', b'⟩ hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          have ha' : a' < k := by simp only [ne_eq, Prod.mk.injEq, not_and] at hne; omega
          obtain ⟨hlow, _⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 1 one_ne_zero e i)
          dsimp only [Xd, d1]; rw [hlow a' ha', zero_mul]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero k)) h
      have hbar_eq (i : Fin 5) :
          barPt q₀ (d1 e i) =
            barPt q₀ (fun _ ↦ genLowerZ R (xShift0 R x 1) (etaSer e) (i.succAbove n₀) - PowerSeries.C (Y q₀)) := by
        funext v; unfold barPt
        split_ifs with hv
        · subst hv; dsimp only [d1, genUpSer]
          have hw : Cube.weight (Fin.insertNth i true q₀ : Vertex 5) = 4 := by
            rw [wt_ins_true_r2s, wt_lagW3_r2s]
          rw [dif_neg (by omega), if_pos hw, miss_ins_true_r2s i q₀ (wt_lagW3_r2s n₀), lagIdx_lagW3_r2s]
        · rfl
      have hck_eq := congrArg (PowerSeries.coeff k) hps_eq
      rw [map_sub, map_sub, hck j, hck l] at hck_eq
      have hF_j : PowerSeries.coeff k (Bb j * (Ab j)⁻¹) = Fbar (j.succAbove n₀) e := by
        dsimp only [Bb, Ab, Fbar]; rw [hbar_eq j]
      have hF_l : PowerSeries.coeff k (Bb l * (Ab l)⁻¹) = Fbar (l.succAbove n₀) e := by
        dsimp only [Bb, Ab, Fbar]; rw [hbar_eq l]
      rw [hF_j, hF_l] at hck_eq
      linear_combination hck_eq
    have hdiff_scaled :
        (eval 0 (asY R Y) ^ 2)⁻¹ *
          diff2V5 (fun e ↦ eval (phiE1 n₀ φ₀ a b j e) H - eval (phiE1 n₀ φ₀ a b l e) H) η va vb = 0 := by
      unfold diff2V5
      have h1 := hval_diff (fun M ↦ η M + va M + vb M)
      have h2 := hval_diff (fun M ↦ η M + va M)
      have h3 := hval_diff (fun M ↦ η M + vb M)
      have h4 := hval_diff η
      have hFj1 : Fbar (j.succAbove n₀) (fun M ↦ η M + va M + vb M) =
          Fbar (j.succAbove n₀) (fun M ↦ η M + vb M) :=
        hFbar_agree (j.succAbove n₀) _ _ fun M hM ↦ by rw [hva M hM, add_zero]
      have hFj2 : Fbar (j.succAbove n₀) (fun M ↦ η M + va M) = Fbar (j.succAbove n₀) η :=
        hFbar_agree (j.succAbove n₀) _ _ fun M hM ↦ by rw [hva M hM, add_zero]
      have hFl1 : Fbar (l.succAbove n₀) (fun M ↦ η M + va M + vb M) =
          Fbar (l.succAbove n₀) (fun M ↦ η M + va M) :=
        hFbar_agree (l.succAbove n₀) _ _ fun M hM ↦ by rw [hvb M hM, add_zero]
      have hFl2 : Fbar (l.succAbove n₀) (fun M ↦ η M + vb M) = Fbar (l.succAbove n₀) η :=
        hFbar_agree (l.succAbove n₀) _ _ fun M hM ↦ by rw [hvb M hM, add_zero]
      linear_combination h1 - h2 - h3 + h4 + hFj1 - hFj2 - hFl1 + hFl2
    exact (mul_eq_zero.mp hdiff_scaled).resolve_left (inv_ne_zero (pow_ne_zero 2 hA0))
  -- (3') `s = 1` vs `s = -1` order-`(k + r - 1)` derivative identity `hdt`!
  have hdt : ∀ (η : V5 → K) (j j' : Fin 5), j.succAbove n₀ = j'.succAbove n₀ →
      ∑ q : Fin 4, eval (phiE1 n₀ φ₀ a b j η) (pderiv (lagW3 q) H) *
          eval (lowEta η (j.succAbove q)) Dr =
      ∑ q : Fin 4, eval (phiE1 n₀ φ₀ a b j' η) (pderiv (lagW3 q) H) *
          eval (lowEta η (j'.succAbove q)) Dr := by
    intro η j l hjl
    have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
    let d_s (s : K) (i : Fin 5) (v : V4) : PowerSeries K :=
      genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (Y v)
    let d_inf (i : Fin 5) (v : V4) : PowerSeries K :=
      infUpSer R x (etaSer η) i 0 v - PowerSeries.C (Y v)
    have hlow_eq (m : Fin 5) :
        (fun v : V4 ↦ if hv : v ≠ top4V then
          PowerSeries.coeff 1 (etaSer η ⟨Fin.insertNth m false v, lower4_of_ne_top m hv⟩) else 0) =
        lowEta η m := by
      funext v; unfold lowEta etaSer
      by_cases hv : v = top4V
      · simp [hv]
      · simp [hv]
    have hd_lt (s : K) (hs : s ≠ 0) (i : Fin 5) (v : V4) (n : ℕ) (hn : n < r) :
        PowerSeries.coeff n (d_s s i v) = PowerSeries.coeff n (d_inf i v) := by
      dsimp only [d_s, d_inf]; rw [map_sub, map_sub]; congr 1
      unfold genUpSer infUpSer
      split_ifs with hlt4 heq4
      · have hne0 : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by
          rw [wt_ins_true_r2s]; omega
        rw [oneStepBg5_xShift0_eq R x s ⟨Fin.insertNth i true v, hlt4⟩ hne0]
      · exact (coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van hs hu0 _).1 n hn
      · rfl
    have hd_inf0 (i : Fin 5) (v : V4) : PowerSeries.coeff 0 (d_inf i v) = 0 := by
      rw [← hd_lt 1 one_ne_zero i v 0 (by omega)]
      exact hd_coeff0 1 one_ne_zero η i v
    have hd_inf1 (i : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (d_inf i v)) = phiE1 n₀ φ₀ a b i η := by
      funext v
      rw [← hd_lt 1 one_ne_zero i v 1 (by omega)]
      exact congrFun (hd_coeff1 1 one_ne_zero η i) v
    have hd_r (s : K) (hs : s ≠ 0) (i : Fin 5) (v : V4) :
        PowerSeries.coeff r (d_s s i v) - PowerSeries.coeff r (d_inf i v) =
          if Cube.weight v = 3 then
            -(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
              eval (lowEta η (missCoord (Fin.insertNth i true v))) Dr)
          else 0 := by
      dsimp only [d_s, d_inf]
      have hsub : PowerSeries.coeff r (genUpSer R (xShift0 R x s) (etaSer η) i 0 v - PowerSeries.C (Y v)) -
          PowerSeries.coeff r (infUpSer R x (etaSer η) i 0 v - PowerSeries.C (Y v)) =
          PowerSeries.coeff r (genUpSer R (xShift0 R x s) (etaSer η) i 0 v) -
          PowerSeries.coeff r (infUpSer R x (etaSer η) i 0 v) := by
        simp only [map_sub]; ring
      rw [hsub]
      unfold genUpSer infUpSer
      have hwt := wt_ins_true_r2s i v
      by_cases hw3 : Cube.weight v = 3
      · have hlt4 : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
        have heq4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
        rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_left heq4, ite_eq_left heq4, ite_eq_left hw3]
        have hcr := (coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van hs hu0
          (missCoord (Fin.insertNth i true v))).2
        rw [hlow_eq] at hcr
        linear_combination hcr
      · rw [ite_eq_right hw3]
        have hle4 : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
        by_cases hlt4 : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4
        · have hne0 : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 0 := by omega
          rw [dite_eq_left hlt4, dite_eq_left hlt4,
            oneStepBg5_xShift0_eq R x s ⟨Fin.insertNth i true v, hlt4⟩ hne0, sub_self]
        · have heq4 : Cube.weight (Fin.insertNth i true v : Vertex 5) ≠ 4 := by omega
          rw [dite_eq_right hlt4, dite_eq_right hlt4, ite_eq_right heq4, ite_eq_right heq4, sub_self]
    -- Compute `[ε^{k + r - 1}] (Ξ(d_s i) * A(d_s i') - Ξ(d_inf i) * A(d_inf i'))`!
    let Ssum (i : Fin 5) : K :=
      ∑ q : Fin 4, eval (phiE1 n₀ φ₀ a b i η) (pderiv (lagW3 q) H) *
        eval (lowEta η (i.succAbove q)) Dr
    have hprod_diff (s : K) (hs : s ≠ 0) (i i' : Fin 5) :
        PowerSeries.coeff (k + r - 1)
          (eval₂ PowerSeries.C (d_s s i) Ξ * eval₂ PowerSeries.C (d_s s i') (asY R Y)) -
        PowerSeries.coeff (k + r - 1)
          (eval₂ PowerSeries.C (d_inf i) Ξ * eval₂ PowerSeries.C (d_inf i') (asY R Y)) =
        -(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ * eval 0 (asY R Y) * Ssum i) := by
      obtain ⟨hΞ_lt, hΞ_top⟩ := coeff_eval₂_PS_diff_minOrder Ξ hk1 hr2 hk_lt
        (hd_coeff0 s hs η i) (hd_inf0 i) (hd_lt s hs i)
      obtain ⟨hA_lt, _⟩ := coeff_eval₂_PS_diff_le_r (asY R Y) (by omega : 1 ≤ r) (hd_lt s hs i')
      obtain ⟨hΞs_low, _⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_coeff0 s hs η i)
      obtain ⟨hΞi_low, _⟩ := coeff_eval₂_PS_of_minOrder hk_lt (hd_inf0 i)
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single (k + r - 1, 0)]
      · have hA0_s : PowerSeries.coeff 0 (eval₂ PowerSeries.C (d_s s i') (asY R Y)) = eval 0 (asY R Y) := by
          rw [coeff_zero_eval₂_PS_bt]
          exact congrArg (fun z ↦ eval z (asY R Y)) (funext fun v ↦ hd_coeff0 s hs η i' v)
        have hA0_i : PowerSeries.coeff 0 (eval₂ PowerSeries.C (d_inf i') (asY R Y)) = eval 0 (asY R Y) := by
          rw [coeff_zero_eval₂_PS_bt]
          exact congrArg (fun z ↦ eval z (asY R Y)) (funext fun v ↦ hd_inf0 i' v)
        rw [hA0_s, hA0_i, ← sub_mul, hΞ_top, hd_inf1 i]
        have hsum_eq :
            (∑ v : V4, eval (phiE1 n₀ φ₀ a b i η) (pderiv v H) *
              (PowerSeries.coeff r (d_s s i v) - PowerSeries.coeff r (d_inf i v))) =
            -(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ * Ssum i) := by
          have hfilt :
              (∑ v : V4, eval (phiE1 n₀ φ₀ a b i η) (pderiv v H) *
                (PowerSeries.coeff r (d_s s i v) - PowerSeries.coeff r (d_inf i v))) =
              ∑ v ∈ Finset.univ.filter (fun v : V4 ↦ Cube.weight v = 3),
                eval (phiE1 n₀ φ₀ a b i η) (pderiv v H) *
                  (-(s⁻¹ * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ *
                    eval (lowEta η (missCoord (Fin.insertNth i true v))) Dr)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [hd_r s hs i v]; split_ifs <;> simp
          rw [hfilt]
          have hset : Finset.univ.filter (fun v : V4 ↦ Cube.weight v = 3) =
              Finset.image lagW3 Finset.univ := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            revert v; decide
          have hinj : Function.Injective lagW3 := by decide
          rw [hset, Finset.sum_image (fun a' _ b' _ hab ↦ hinj hab)]
          dsimp only [Ssum]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [miss_ins_true_r2s i (lagW3 q) (wt_lagW3_r2s q), lagIdx_lagW3_r2s]; ring
        rw [hsum_eq]; ring
      · rintro ⟨a', b'⟩ hab hne
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases ha' : a' < k
        · rw [hΞs_low a' ha', hΞi_low a' ha', zero_mul, zero_mul, sub_self]
        · have hb'_pos : 0 < b' := by
            by_contra hb0; apply hne; ext <;> omega
          rw [hΞ_lt a' (by omega), hA_lt b' (by omega), sub_self]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero _)) h
    -- Cross identity for `Ξ` at `s = 1` and `s = -1`:
    have hΞ_cross (s : K) (hs : s ≠ 0) :
        eval₂ PowerSeries.C (d_s s j) Ξ * eval₂ PowerSeries.C (d_s s l) (asY R Y) =
          eval₂ PowerSeries.C (d_s s l) Ξ * eval₂ PowerSeries.C (d_s s j) (asY R Y) := by
      have hcr := h_bs_as_cross s hs η j l
      have hq : d_s s j q₀ = d_s s l q₀ := by
        dsimp only [d_s]; congr 1; unfold genUpSer
        have hw (i : Fin 5) : Cube.weight (Fin.insertNth i true q₀ : Vertex 5) = 4 := by
          rw [wt_ins_true_r2s, wt_lagW3_r2s]
        rw [dif_neg (by rw [hw j]; omega), if_pos (hw j), dif_neg (by rw [hw l]; omega),
          if_pos (hw l), miss_ins_true_r2s j q₀ (wt_lagW3_r2s n₀),
          miss_ins_true_r2s l q₀ (wt_lagW3_r2s n₀), lagIdx_lagW3_r2s, hjl]
      have hbar_eq : barPt q₀ (d_s s j) = barPt q₀ (d_s s l) := by
        funext v; simp [barPt, hq]
      simp only [Ξ, defY, defectPoly, eval₂_sub, eval₂_mul, eval₂_barMap, hbar_eq]
      linear_combination (-(eval₂ PowerSeries.C (barPt q₀ (d_s s l)) (asY R Y))) * hcr
    have h1 := congrArg (PowerSeries.coeff (k + r - 1)) (hΞ_cross 1 one_ne_zero)
    have hm1 := congrArg (PowerSeries.coeff (k + r - 1)) (hΞ_cross (-1) (neg_ne_zero.mpr one_ne_zero))
    have hd1_jl := hprod_diff 1 one_ne_zero j l
    have hd1_lj := hprod_diff 1 one_ne_zero l j
    have hdm1_jl := hprod_diff (-1) (neg_ne_zero.mpr one_ne_zero) j l
    have hdm1_lj := hprod_diff (-1) (neg_ne_zero.mpr one_ne_zero) l j
    have hcomb :
        (2 : K) * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ * eval 0 (asY R Y) * (Ssum j - Ssum l) = 0 := by
      simp only [inv_one, inv_neg] at hd1_jl hd1_lj hdm1_jl hdm1_lj
      linear_combination (hd1_jl - hd1_lj - h1) - (hdm1_jl - hdm1_lj - hm1)
    have hnz : (2 : K) * (eval (midTriple x) (allDegAlpha R) ^ 2)⁻¹ * eval 0 (asY R Y) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 2 hαx))) hA0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hnz)
  -- Apply all-degree `r ≥ 2` rigidity for `n₀ = 0` or `n₀ = 1`!
  rcases hn₀_01 with rfl | rfl
  · exact hH_ne (rigid_revN1_r2_n0_zero hφ hDr_ne hDr_deg hDr_tr hDr_w2 hHhom hHtop hHMA hHbar
      hsame hdiff2 hdt)
  · exact hH_ne (rigid_revN1_r2_n0_one hφ hDr_ne hDr_deg hDr_tr hDr_w2 hHhom hHtop hHMA hHbar
      hsame hdiff2 hdt)

/-! ### 4. Complete `r ≥ 2` Exclusion for ALL FOUR `n₀ ∈ {0, 1, 2, 3}` (via `revDirPoly`) -/

/-- **Complete `r ≥ 2` Exclusion in `FlatPropBotPoleVanishRevN1`:**
for EVERY `n₀ : Fin 4`, `2 ≤ globalMinOrderBT hR` is impossible! -/
theorem false_of_revN1_r2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0)
    (htopAB : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1) :
    False := by
  fin_cases n₀
  · exact false_of_revN1_r2_n0_zero_or_one hQ hα hΔ hW0R htopAB hregR (Or.inl rfl) hn₀ hother hr2
  · exact false_of_revN1_r2_n0_zero_or_one hQ hα hΔ hW0R htopAB hregR (Or.inr rfl) hn₀ hother hr2
  · -- `n₀ = 2`: transport via `revDirPoly` to `n₀ = 1`!
    have hQ' : IsBHCCPoly (revDirPoly Q) := isBHCCPoly_revDirPoly hQ
    have hα' : allDegAlpha (revDirPoly Q) ≠ 0 := by rwa [allDegAlpha_revDirPoly]
    have hΔ' : allDegDisc (revDirPoly Q) = 0 := by rw [allDegDisc_revDirPoly, hΔ]
    have hW0R' : wronskian0 (complementPoly (revDirPoly Q)) = 0 := by
      rw [wronskian0_complementPoly_revDirPoly, hW0R]
    have htopAB' : ∀ x₀ x₁ x₂ : K, GenericPoleTriple (revDirPoly Q) x₀ x₁ x₂ →
        topA (revDirPoly Q) x₀ x₁ x₂ = 0 ∧ topB (revDirPoly Q) x₀ x₁ x₂ = 0 := by
      intro x₀ x₁ x₂ hg
      rw [genericPoleTriple_revDirPoly_iff] at hg
      simp only [topA_revDirPoly, topB_revDirPoly, (htopAB x₀ x₁ x₂ hg).1, (htopAB x₀ x₁ x₂ hg).2,
        map_zero, and_self]
    have hregR' : splitRegPoly (complementPoly (revDirPoly Q)) ≠ 0 := by
      rw [complementPoly_revDirPoly, splitRegPoly_revDirPoly]; exact hregR
    have hrev_lag (n : Fin 4) : revVertex (lagW3 n) = lagW3 n.rev := by revert n; decide
    have hn₀' : clearedGradY (complementPoly (revDirPoly Q)) (lagW3 1) ≠ 0 := by
      rw [complementPoly_revDirPoly, clearedGradY_revDirPoly, hrev_lag]; exact hn₀
    have hother' : ∀ n : Fin 4, n ≠ 1 → clearedGradY (complementPoly (revDirPoly Q)) (lagW3 n) = 0 := by
      intro n hn
      rw [complementPoly_revDirPoly, clearedGradY_revDirPoly, hrev_lag]
      refine hother n.rev fun heq ↦ hn ?_
      have := congrArg Fin.rev heq; simpa using this
    have hr2' : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ')).1 := by
      have hR_cand := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
      have hR'_cand := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ')).1
      have hgm : globalMinOrderBT hR'_cand = globalMinOrderBT (allDegCandidate_revDirPoly hR_cand) :=
        globalMinOrderBT_congr (complementPoly_revDirPoly Q) hR'_cand (allDegCandidate_revDirPoly hR_cand)
      rw [hgm, globalMinOrderBT_revDirPoly hR_cand]; exact hr2
    exact false_of_revN1_r2_n0_zero_or_one hQ' hα' hΔ' hW0R' htopAB' hregR' (Or.inr rfl) hn₀' hother' hr2'
  · -- `n₀ = 3`: transport via `revDirPoly` to `n₀ = 0`!
    have hQ' : IsBHCCPoly (revDirPoly Q) := isBHCCPoly_revDirPoly hQ
    have hα' : allDegAlpha (revDirPoly Q) ≠ 0 := by rwa [allDegAlpha_revDirPoly]
    have hΔ' : allDegDisc (revDirPoly Q) = 0 := by rw [allDegDisc_revDirPoly, hΔ]
    have hW0R' : wronskian0 (complementPoly (revDirPoly Q)) = 0 := by
      rw [wronskian0_complementPoly_revDirPoly, hW0R]
    have htopAB' : ∀ x₀ x₁ x₂ : K, GenericPoleTriple (revDirPoly Q) x₀ x₁ x₂ →
        topA (revDirPoly Q) x₀ x₁ x₂ = 0 ∧ topB (revDirPoly Q) x₀ x₁ x₂ = 0 := by
      intro x₀ x₁ x₂ hg
      rw [genericPoleTriple_revDirPoly_iff] at hg
      simp only [topA_revDirPoly, topB_revDirPoly, (htopAB x₀ x₁ x₂ hg).1, (htopAB x₀ x₁ x₂ hg).2,
        map_zero, and_self]
    have hregR' : splitRegPoly (complementPoly (revDirPoly Q)) ≠ 0 := by
      rw [complementPoly_revDirPoly, splitRegPoly_revDirPoly]; exact hregR
    have hrev_lag (n : Fin 4) : revVertex (lagW3 n) = lagW3 n.rev := by revert n; decide
    have hn₀' : clearedGradY (complementPoly (revDirPoly Q)) (lagW3 0) ≠ 0 := by
      rw [complementPoly_revDirPoly, clearedGradY_revDirPoly, hrev_lag]; exact hn₀
    have hother' : ∀ n : Fin 4, n ≠ 0 → clearedGradY (complementPoly (revDirPoly Q)) (lagW3 n) = 0 := by
      intro n hn
      rw [complementPoly_revDirPoly, clearedGradY_revDirPoly, hrev_lag]
      refine hother n.rev fun heq ↦ hn ?_
      have := congrArg Fin.rev heq; simpa using this
    have hr2' : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ')).1 := by
      have hR_cand := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
      have hR'_cand := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ')).1
      have hgm : globalMinOrderBT hR'_cand = globalMinOrderBT (allDegCandidate_revDirPoly hR_cand) :=
        globalMinOrderBT_congr (complementPoly_revDirPoly Q) hR'_cand (allDegCandidate_revDirPoly hR_cand)
      rw [hgm, globalMinOrderBT_revDirPoly hR_cand]; exact hr2
    exact false_of_revN1_r2_n0_zero_or_one hQ' hα' hΔ' hW0R' htopAB' hregR' (Or.inl rfl) hn₀' hother' hr2'

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
