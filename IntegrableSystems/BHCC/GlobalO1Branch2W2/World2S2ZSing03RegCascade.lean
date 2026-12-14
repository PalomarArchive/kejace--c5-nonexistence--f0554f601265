/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegAlg
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# The regularity cascade: Theorem R, abstract form (`World2S2ZSing03RegCascade`)

Theorem R of `docs/conjectures/o1-sing03-close.md`, section 14.1, for polynomials in finitely many
variables `σ` over an infinite field `K` and paths that are power series in `ε` with coefficients
in the polynomial ring `K[η]` (`Ser τ K`). The polynomial coefficients are the essential hypothesis
(round `20261207-O1-sing03-reg`, correction 3): the ratio `π` of `pair_identity` is a constant
coefficient of a series in this ring, hence a polynomial in `η`.

* `aeval_ser_order`: for a path `F` through the origin and `P ∈ 𝔪 ^ n`, `P(F) = ε ^ n ρ` with
  `ρ(0) = P_n ∘ J`, `J` the first-order part of `F`.
* `pair_identity` (the cascade step, `sing_cascade_step`): from the cross identity of two faces and
  `B - t A ∈ 𝔪 ^ (a + k)`, the leading forms `H`, `L` satisfy
  `H∘J_i · L∘J_j - H∘J_j · L∘J_i = L∘J_i · L∘J_j · π` with `π` a polynomial.
* `cascade_false`: the induction over all orders and the Krull end, with the divisibility
  `L ∣ H` at each order as a hypothesis (used by Theorem M with its own divisibility argument).
* `reg_false_of_order`, `reg_false` (**Theorem R**): onto target faces, usable source faces and an
  invariance closure that contains a hyperplane exclude coprime `A`, `B` with `A(0) = B(0) = 0`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.RegCascade

open MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {K : Type*} [Field K]

/-- Power series in `ε` with coefficients polynomial in `η`. -/
abbrev Ser (τ K : Type*) [Field K] := PowerSeries (MvPolynomial τ K)

theorem constantCoeff_aeval_ser (G : σ → Ser τ K) (P : MvPolynomial σ K) :
    PowerSeries.constantCoeff (aeval G P) =
      aeval (fun v ↦ PowerSeries.constantCoeff (G v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, ih]

theorem aeval_X_mul_of_isHomogeneous {G : σ → Ser τ K} {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) :
    aeval (fun v ↦ PowerSeries.X * G v) P = PowerSeries.X ^ d * aeval G P := by
  have hsum : ∀ f : σ → Ser τ K,
      aeval f P = ∑ s ∈ P.support, aeval f (monomial s (P.coeff s)) := fun f ↦ by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hd : ∑ i ∈ s.support, s i = d := (hP.degree_eq_sum_deg_support hs).symm
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

theorem X_pow_dvd_aeval_of_mem {F : σ → Ser τ K}
    (hF0 : ∀ v, PowerSeries.constantCoeff (F v) = 0) {P : MvPolynomial σ K} {m : ℕ}
    (hP : P ∈ idealOfVars σ K ^ m) : (PowerSeries.X : Ser τ K) ^ m ∣ aeval F P := by
  have h1 : idealOfVars σ K ≤ Ideal.comap (aeval F) (Ideal.span {(PowerSeries.X : Ser τ K)}) := by
    rw [Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap, aeval_X, Ideal.mem_span_singleton]
    exact PowerSeries.X_dvd_iff.mpr (hF0 v)
  have h3 := ((Ideal.pow_right_mono h1 m).trans (Ideal.le_comap_pow _ m)) hP
  rwa [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h3

/-- **Order of a polynomial along a path through the origin.** -/
theorem aeval_ser_order {F : σ → Ser τ K} (hF0 : ∀ v, PowerSeries.constantCoeff (F v) = 0)
    {P : MvPolynomial σ K} {n : ℕ} (hP : P ∈ idealOfVars σ K ^ n) :
    ∃ ρ : Ser τ K, aeval F P = PowerSeries.X ^ n * ρ ∧
      PowerSeries.constantCoeff ρ =
        aeval (fun v ↦ PowerSeries.coeff 1 (F v)) (homogeneousComponent n P) := by
  choose G hG using fun v ↦ PowerSeries.X_dvd_iff.mpr (hF0 v)
  have hFG : F = fun v ↦ PowerSeries.X * G v := funext hG
  have hc1 : (fun v ↦ PowerSeries.coeff 1 (F v)) =
      fun v ↦ PowerSeries.constantCoeff (G v) := by
    funext v
    rw [hG v]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.coeff_succ_X_mul 0 (G v)
  obtain ⟨r, hr⟩ := X_pow_dvd_aeval_of_mem hF0 (sub_hc_mem hP)
  refine ⟨aeval G (homogeneousComponent n P) + PowerSeries.X * r, ?_, ?_⟩
  · have h1 := aeval_X_mul_of_isHomogeneous (G := G) (homogeneousComponent_isHomogeneous n P)
    rw [← hFG] at h1
    have hsplit : aeval F P = aeval F (homogeneousComponent n P) +
        aeval F (P - homogeneousComponent n P) := by
      rw [← map_add]
      congr 1
      ring
    rw [hsplit, h1, hr]
    ring
  · rw [map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero, hc1]
    exact constantCoeff_aeval_ser G _

/-- **The cascade step.** -/
theorem pair_identity {F₁ F₂ : σ → Ser τ K}
    (h1 : ∀ v, PowerSeries.constantCoeff (F₁ v) = 0)
    (h2 : ∀ v, PowerSeries.constantCoeff (F₂ v) = 0) {M₁ M₂ : σ → τ → K}
    (hM1 : ∀ v, PowerSeries.coeff 1 (F₁ v) = linForm (M₁ v))
    (hM2 : ∀ v, PowerSeries.coeff 1 (F₂ v) = linForm (M₂ v))
    {A B t : MvPolynomial σ K} {a k : ℕ} (hA : A ∈ idealOfVars σ K ^ a)
    (hR : B - t * A ∈ idealOfVars σ K ^ (a + k))
    (hcross : aeval F₁ B * aeval F₂ A = aeval F₂ B * aeval F₁ A)
    (hL1 : pull M₁ (homogeneousComponent a A) ≠ 0)
    (hL2 : pull M₂ (homogeneousComponent a A) ≠ 0) :
    ∃ π : MvPolynomial τ K,
      pull M₁ (homogeneousComponent (a + k) (B - t * A)) * pull M₂ (homogeneousComponent a A) -
          pull M₂ (homogeneousComponent (a + k) (B - t * A)) * pull M₁ (homogeneousComponent a A) =
        pull M₁ (homogeneousComponent a A) * pull M₂ (homogeneousComponent a A) * π := by
  obtain ⟨ρ1, hρ1, hρ1c⟩ := aeval_ser_order h1 hA
  obtain ⟨ρ2, hρ2, hρ2c⟩ := aeval_ser_order h2 hA
  obtain ⟨s1, hs1, hs1c⟩ := aeval_ser_order h1 hR
  obtain ⟨s2, hs2, hs2c⟩ := aeval_ser_order h2 hR
  rw [funext hM1] at hρ1c hs1c
  rw [funext hM2] at hρ2c hs2c
  change _ = pull M₁ _ at hρ1c hs1c
  change _ = pull M₂ _ at hρ2c hs2c
  rw [← hρ1c, ← hρ2c, ← hs1c, ← hs2c]
  rw [← hρ1c] at hL1
  rw [← hρ2c] at hL2
  have hX : (PowerSeries.X : Ser τ K) ≠ 0 := PowerSeries.X_ne_zero
  have key : aeval F₁ (B - t * A) * aeval F₂ A - aeval F₂ (B - t * A) * aeval F₁ A =
      aeval F₁ A * (aeval F₂ A * (aeval F₂ t - aeval F₁ t)) := by
    simp only [map_sub, map_mul]
    linear_combination hcross
  rw [hρ1, hρ2, hs1, hs2] at key
  have key2 : (PowerSeries.X : Ser τ K) ^ k * (s1 * ρ2 - s2 * ρ1) =
      ρ1 * (ρ2 * (aeval F₂ t - aeval F₁ t)) := by
    apply mul_left_cancel₀ (pow_ne_zero (a + a) hX)
    linear_combination key
  have hn1 : ¬ (PowerSeries.X : Ser τ K) ∣ ρ1 := fun h ↦ hL1 (PowerSeries.X_dvd_iff.mp h)
  have hn2 : ¬ (PowerSeries.X : Ser τ K) ∣ ρ2 := fun h ↦ hL2 (PowerSeries.X_dvd_iff.mp h)
  obtain ⟨δ, hδ⟩ := PowerSeries.X_prime.pow_dvd_of_dvd_mul_left k hn2
    (PowerSeries.X_prime.pow_dvd_of_dvd_mul_left k hn1 ⟨_, key2.symm⟩)
  refine ⟨PowerSeries.constantCoeff δ, ?_⟩
  have key3 : s1 * ρ2 - s2 * ρ1 = ρ1 * ρ2 * δ := by
    apply mul_left_cancel₀ (pow_ne_zero k hX)
    rw [key2, hδ]
    ring
  have := congrArg PowerSeries.constantCoeff key3
  simpa only [map_sub, map_mul] using this

/-- **The cascade.** If at every order the leading form `L` of `A` divides the leading form of the
remainder, then `B ∈ (A) + 𝔪 ^ k` for all `k`, which is impossible. -/
theorem cascade_false [Infinite K] {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (hA0 : eval (0 : σ → K) A = 0) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a) (Sf : Set ι)
    (hcross : ∀ i ∈ Sf, ∀ j ∈ Sf,
      aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (huse : ∀ i ∈ Sf, pull (M i) (homogeneousComponent a A) ≠ 0)
    (hdiv : ∀ (k : ℕ) (H : MvPolynomial σ K), H.IsHomogeneous (a + k) → H ≠ 0 →
      (∀ i ∈ Sf, ∀ j ∈ Sf, ∃ π : MvPolynomial τ K,
        pull (M i) H * pull (M j) (homogeneousComponent a A) -
            pull (M j) H * pull (M i) (homogeneousComponent a A) =
          pull (M i) (homogeneousComponent a A) * pull (M j) (homogeneousComponent a A) * π) →
      homogeneousComponent a A ∣ H) : False := by
  have hLhom : (homogeneousComponent a A).IsHomogeneous a := homogeneousComponent_isHomogeneous a A
  have hcas : ∀ k, ∃ t : MvPolynomial σ K, B - t * A ∈ idealOfVars σ K ^ (a + k) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simpa using hBa⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      have hHhom : (homogeneousComponent (a + k) (B - t * A)).IsHomogeneous (a + k) :=
        homogeneousComponent_isHomogeneous _ _
      by_cases hH0 : homogeneousComponent (a + k) (B - t * A) = 0
      · refine ⟨t, ?_⟩
        have h1 := sub_hc_mem ht
        rwa [hH0, sub_zero] at h1
      · obtain ⟨Φ, hΦ⟩ := hdiv k _ hHhom hH0 fun i hi j hj ↦
          pair_identity (hF0 i) (hF0 j) (hF1 i) (hF1 j) hAa ht (hcross i hi j hj) (huse i hi)
            (huse j hj)
        have hL0 : homogeneousComponent a A ≠ 0 := fun h ↦ hH0 (by rw [hΦ, h, zero_mul])
        have hΦ0 : Φ ≠ 0 := fun h ↦ hH0 (by rw [hΦ, h, mul_zero])
        obtain ⟨dL, dΦ, hsum, hLh, hΦh⟩ := isHomogeneous_of_mul hL0 hΦ0 (hΦ ▸ hHhom)
        have hdL : dL = a := hLh.inj_right hLhom hL0
        have hΦk : Φ.IsHomogeneous k := by
          have h' : dΦ = k := by omega
          exact h' ▸ hΦh
        refine ⟨t + Φ, ?_⟩
        have h1 : B - t * A - homogeneousComponent (a + k) (B - t * A) ∈
            idealOfVars σ K ^ (a + k + 1) := sub_hc_mem ht
        have h2 : A - homogeneousComponent a A ∈ idealOfVars σ K ^ (a + 1) := sub_hc_mem hAa
        have h3 : Φ * (A - homogeneousComponent a A) ∈ idealOfVars σ K ^ (a + k + 1) := by
          have h' := Ideal.mul_mem_mul (isHomogeneous_mem_pow hΦk) h2
          rwa [← pow_add, show k + (a + 1) = a + k + 1 by omega] at h'
        have h4 : B - (t + Φ) * A = (B - t * A - homogeneousComponent (a + k) (B - t * A)) -
            Φ * (A - homogeneousComponent a A) := by
          rw [hΦ]
          ring
        rw [h4]
        exact Ideal.sub_mem _ h1 h3
  exact krull_of_cascade hcop hA0 fun k ↦ by
    obtain ⟨t, ht⟩ := hcas k
    exact ⟨t, Ideal.pow_le_pow_right (Nat.le_add_left k a) ht⟩

/-- **Theorem R**, with the order of `A` at most the order of `B`. Target faces `Dom` are onto,
source faces `Sf ⊇ Dom` have `L ∘ J_j ≠ 0`, and every subspace closed under `J_i J_j⁻¹`
(`i ∈ Dom`, `j ∈ Sf`) contains the hyperplane `lam = 0`. -/
theorem reg_false_of_order [DecidableEq σ] [Infinite K] {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (hA0 : eval (0 : σ → K) A = 0) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a)
    (hL : homogeneousComponent a A ≠ 0) (Dom Sf : Set ι) (hDS : Dom ⊆ Sf)
    (hcross : ∀ i ∈ Sf, ∀ j ∈ Sf,
      aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (honto : ∀ i ∈ Dom, Function.Surjective (act (M i)))
    (huse : ∀ i ∈ Sf, pull (M i) (homogeneousComponent a A) ≠ 0) (lam : σ → K)
    (hclos : ∀ T : Submodule K (σ → K),
      (∀ i ∈ Dom, ∀ j ∈ Sf, ∀ n : τ → K, act (M j) n ∈ T → act (M i) n ∈ T) →
      ∀ e : σ → K, ∑ v, lam v * e v = 0 → e ∈ T) : False := by
  refine cascade_false F hF0 M hF1 hcop hA0 a hAa hBa Sf hcross huse fun k H hH hH0 hpair ↦ ?_
  obtain ⟨T, hT1, hT2⟩ := exists_polyDiff_submodule H _ hL M Dom Sf honto huse
    fun i hi j hj ↦ hpair i (hDS hi) j hj
  exact dvd_of_polyDiff_hyperplane hH (homogeneousComponent_isHomogeneous a A) hH0 hL
    (Nat.le_add_right a k) lam fun e he ↦ hT2 e (hclos T hT1 e he)

theorem ne_zero_of_isRelPrime_of_eval_zero {A B : MvPolynomial σ K} (hcop : IsRelPrime A B)
    (hB0 : eval (0 : σ → K) B = 0) : A ≠ 0 := by
  rintro rfl
  obtain ⟨W, hW⟩ := (isRelPrime_zero_left.mp hcop).exists_right_inv
  have h := congrArg (eval (0 : σ → K)) hW
  rw [map_mul, hB0, zero_mul, map_one] at h
  exact zero_ne_one h

/-- **Theorem R.** Coprime `A`, `B` vanishing at the origin, paths through the origin with
polynomial coefficients and onto first-order parts `J_i`, the cross identities, and an invariance
closure containing a hyperplane (`lam = 0` allowed: full closure) are contradictory. -/
theorem reg_false [DecidableEq σ] [Infinite K] {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (hA0 : eval (0 : σ → K) A = 0)
    (hB0 : eval (0 : σ → K) B = 0) (Sf : Set ι)
    (hcross : ∀ i ∈ Sf, ∀ j ∈ Sf,
      aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (honto : ∀ i ∈ Sf, Function.Surjective (act (M i))) (lam : σ → K)
    (hclos : ∀ T : Submodule K (σ → K),
      (∀ i ∈ Sf, ∀ j ∈ Sf, ∀ n : τ → K, act (M j) n ∈ T → act (M i) n ∈ T) →
      ∀ e : σ → K, ∑ v, lam v * e v = 0 → e ∈ T) : False := by
  have hA : A ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hB : B ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨a, hAa, hLa, -⟩ := exists_order hA
  obtain ⟨b, hBb, hLb, -⟩ := exists_order hB
  rcases le_total a b with hab | hba
  · exact reg_false_of_order F hF0 M hF1 hcop hA0 a hAa (Ideal.pow_le_pow_right hab hBb) hLa
      Sf Sf subset_rfl hcross honto (fun i hi ↦ pull_ne_zero (honto i hi) hLa) lam hclos
  · exact reg_false_of_order F hF0 M hF1 hcop.symm hB0 b hBb (Ideal.pow_le_pow_right hba hAa) hLb
      Sf Sf subset_rfl (fun i hi j hj ↦ by linear_combination hcross j hj i hi) honto
      (fun i hi ↦ pull_ne_zero (honto i hi) hLb) lam hclos

end IntegrableSystems.BHCC.RegCascade
