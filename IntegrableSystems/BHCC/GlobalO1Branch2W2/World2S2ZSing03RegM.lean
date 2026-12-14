/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegAlpha

/-!
# The regularity cascade: Theorem M, abstract form (`World2S2ZSing03RegM`)

Theorem M of `docs/conjectures/o1-sing03-close.md`, section 14.3, in the setting of
`World2S2ZSing03RegCascade`. Two onto faces `i0`, `i4` have an invariance closure `N` of codimension
two or three, and a third face `i1` has image the hyperplane `h = 0`.

* If the leading form `L` of `A` does not vanish on the image of face `i1`, that face is a source,
  the closure with sources `{i0, i1, i4}` is full, and Theorem R applies.
* Otherwise `h ∣ L`. At each order the reduced denominator `L'` of `H / L` is `N`-invariant and
  multiaffine, so it has degree at most one (`hα`). A constant `L'` gives `L ∣ H`. A linear `L'` not
  proportional to `h` makes `L' h` an invariant multiaffine quadric, which `hα` excludes. A linear
  `L'` proportional to `h` contradicts the pair identity of the faces `i0`, `i4`, because
  `h ∘ J₄ = κ (u ∘ J₀)` with `u` not proportional to `h` (`regM_dvd`).

`regM_false` is the resulting contradiction.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.RegCascade

open MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {K : Type*} [Field K]

/-- **The divisibility step of Theorem M** when `h ∣ L`. -/
theorem regM_dvd [DecidableEq σ] [Infinite K] {ι : Type*} (M : ι → σ → τ → K) (i0 i4 : ι)
    (honto0 : Function.Surjective (act (M i0))) (honto4 : Function.Surjective (act (M i4)))
    {L : MvPolynomial σ K} {a : ℕ} (hLhom : L.IsHomogeneous a) (hL : L ≠ 0)
    (hLma : ∀ r, L.degreeOf r ≤ 1) (h : σ → K) (k₀ : σ) (hk₀ : h k₀ ≠ 0)
    (hhL : linForm h ∣ L) (Nn : Submodule K (σ → K))
    (hN : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i4} : Set ι), ∀ j ∈ ({i0, i4} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → Nn ≤ T)
    (hhN : ∀ e ∈ Nn, ∑ v, h v * e v = 0)
    (hα : ∀ (P : MvPolynomial σ K) (d : ℕ), 2 ≤ d → P.IsHomogeneous d →
      (∀ r, P.degreeOf r ≤ 1) → (∀ e ∈ Nn, shift e P = P) → P = 0)
    (u : σ → K) (κ : K) (hκ : κ ≠ 0)
    (hh4 : pull (M i4) (linForm h) = C κ * pull (M i0) (linForm u))
    (hu : ∀ c : K, u ≠ c • h)
    {H : MvPolynomial σ K} {k : ℕ} (hHhom : H.IsHomogeneous (a + k)) (hH0 : H ≠ 0)
    (hpair : ∀ i ∈ ({i0, i4} : Set ι), ∀ j ∈ ({i0, i4} : Set ι), ∃ π : MvPolynomial τ K,
      pull (M i) H * pull (M j) L - pull (M j) H * pull (M i) L =
        pull (M i) L * pull (M j) L * π) : L ∣ H := by
  have honto : ∀ i ∈ ({i0, i4} : Set ι), Function.Surjective (act (M i)) := by
    rintro i (rfl | rfl)
    exacts [honto0, honto4]
  obtain ⟨T, hT1, hT2⟩ := exists_polyDiff_submodule H L hL M {i0, i4} {i0, i4} honto
    (fun i hi ↦ pull_ne_zero (honto i hi) hL) hpair
  obtain ⟨G, H', L', hG, hH', hL', hHe, hLe, hrel, dG, dH', dL', hGh, hH'h, hL'h, hsH, hsL⟩ :=
    exists_coprime_homog_factorization hHhom hLhom hH0 hL
  have hinv : ∀ e ∈ Nn, shift e L' = L' ∧ L' ∣ shift e H' - H' := fun e he ↦ by
    have h1 := hT2 e (hN T hT1 he)
    rw [hHe, hLe] at h1
    exact transInv_of_polyDiff hrel hL' hL'h (polyDiff_of_mul hG h1)
  have hL'ma : ∀ r, L'.degreeOf r ≤ 1 := fun r ↦
    (degreeOf_le_of_dvd_rc ⟨G, by rw [hLe, mul_comm]⟩ hL r).trans (hLma r)
  rcases Nat.lt_or_ge dL' 2 with hlt | hge
  swap
  · exact absurd (hα L' dL' hge hL'h hL'ma fun e he ↦ (hinv e he).1) hL'
  rcases (show dL' = 0 ∨ dL' = 1 by omega) with hd0 | hd1
  · rw [hHe, hLe]
    exact mul_dvd_mul_of_isHomogeneous_zero hL' (hd0 ▸ hL'h)
  exfalso
  have hL'1 : L'.IsHomogeneous 1 := hd1 ▸ hL'h
  have hprime := prime_linForm hk₀
  have hh0 : linForm h ≠ 0 := linForm_ne_zero hk₀
  by_cases hdiv : linForm h ∣ L'
  · -- `L'` is a constant multiple of `h`
    obtain ⟨c, hc⟩ := hdiv
    have hc0 : c ≠ 0 := fun h0 ↦ hL' (by rw [hc, h0, mul_zero])
    obtain ⟨d1, d2, hsum, hh1, hc2⟩ := isHomogeneous_of_mul hh0 hc0 (hc ▸ hL'1)
    have hd1' : d1 = 1 := hh1.inj_right (linForm_isHomogeneous h) hh0
    obtain ⟨γ, hγ⟩ := eq_C_of_isHomogeneous_zero (show c.IsHomogeneous 0 by
      have h' : d2 = 0 := by omega
      exact h' ▸ hc2)
    have hγ0 : γ ≠ 0 := fun h0 ↦ hc0 (by rw [hγ, h0, map_zero])
    have hγγ : (C γ : MvPolynomial σ K) * C γ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hγ0, map_one]
    obtain ⟨π, hπ⟩ := hpair i0 (Or.inl rfl) i4 (Or.inr rfl)
    rw [hHe, hLe] at hπ
    simp only [map_mul] at hπ
    have hred : pull (M i0) H' * pull (M i4) L' - pull (M i4) H' * pull (M i0) L' =
        pull (M i0) L' * pull (M i4) L' * π := by
      apply mul_left_cancel₀ (mul_ne_zero (pull_ne_zero honto0 hG) (pull_ne_zero honto4 hG))
      linear_combination hπ
    have hL4 : pull (M i4) L' = pull (M i0) (C κ * linForm u * C γ) := by
      rw [hc, hγ, map_mul, hh4, map_mul, map_mul, algHom_C, algHom_C, algHom_C,
        MvPolynomial.algebraMap_eq]
    have hL0 : pull (M i0) L' = pull (M i0) (linForm h) * pull (M i0) (C γ) := by
      rw [hc, hγ, map_mul]
    have hdvd : pull (M i0) (linForm h) ∣ pull (M i0) (H' * (C κ * linForm u * C γ)) := by
      refine ⟨pull (M i0) (C γ) * (pull (M i4) H' + pull (M i4) L' * π), ?_⟩
      rw [map_mul, ← hL4]
      linear_combination hred + (pull (M i4) H' + pull (M i4) L' * π) * hL0
    obtain ⟨N0, hN0⟩ := exists_rightInv (M i0) honto0
    have hdvd' := map_dvd (pull N0) hdvd
    rw [pull_pull_rightInv hN0, pull_pull_rightInv hN0] at hdvd'
    rcases hprime.dvd_or_dvd hdvd' with hd | hd
    · -- `h ∣ H'`, against coprimality
      have hL'H' : L' ∣ H' := by
        obtain ⟨q, hq⟩ := hd
        exact ⟨C γ⁻¹ * q, by rw [hc, hγ, hq]; linear_combination (-(linForm h * q)) * hγγ⟩
      obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp (hrel hL'H' dvd_rfl)
      have h10 : (1 : ℕ) = 0 := hL'1.inj_right (hr ▸ isHomogeneous_C σ r) hL'
      omega
    · -- `h ∣ κ γ u`, so `u` is a multiple of `h`
      refine hu (u k₀ / h k₀) (eq_smul_of_vanish hk₀ fun e he ↦ ?_)
      have h1 := (linForm_dvd_iff_vanish hk₀).mp hd e he
      rw [map_mul, map_mul, eval_C, eval_C, eval_linForm] at h1
      rcases mul_eq_zero.mp h1 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 hκ
        · exact h3
      · exact absurd h2 hγ0
  · -- `L' h` is an invariant multiaffine quadric
    have hG' : linForm h ∣ G := (hprime.dvd_or_dvd (hLe ▸ hhL)).resolve_right hdiv
    obtain ⟨G2, hG2⟩ := hG'
    have hP : L' * linForm h ∣ L := ⟨G2, by rw [hLe, hG2]; ring⟩
    refine mul_ne_zero hL' hh0 (hα _ 2 le_rfl (hL'1.mul (linForm_isHomogeneous h))
      (fun r ↦ (degreeOf_le_of_dvd_rc hP hL r).trans (hLma r)) fun e he ↦ ?_)
    rw [map_mul, (hinv e he).1, shift_linForm, hhN e he, map_zero, add_zero]

/-- **Theorem M**, with the order of `A` at most the order of `B`. -/
theorem regM_false_of_order [DecidableEq σ] [Infinite K] {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (hA0 : eval (0 : σ → K) A = 0) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a)
    (hL : homogeneousComponent a A ≠ 0) (hAma : ∀ r, A.degreeOf r ≤ 1) (i0 i1 i4 : ι)
    (hcross : ∀ i j : ι, aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (honto0 : Function.Surjective (act (M i0))) (honto4 : Function.Surjective (act (M i4)))
    (hfull : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i4} : Set ι), ∀ j ∈ ({i0, i1, i4} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → ∀ e : σ → K, e ∈ T)
    (h : σ → K) (k₀ : σ) (hk₀ : h k₀ ≠ 0)
    (hker1 : ∀ e : σ → K, ∑ v, h v * e v = 0 → ∃ n : τ → K, act (M i1) n = e)
    (Nn : Submodule K (σ → K))
    (hN : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i4} : Set ι), ∀ j ∈ ({i0, i4} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → Nn ≤ T)
    (hhN : ∀ e ∈ Nn, ∑ v, h v * e v = 0)
    (hα : ∀ (P : MvPolynomial σ K) (d : ℕ), 2 ≤ d → P.IsHomogeneous d →
      (∀ r, P.degreeOf r ≤ 1) → (∀ e ∈ Nn, shift e P = P) → P = 0)
    (u : σ → K) (κ : K) (hκ : κ ≠ 0)
    (hh4 : pull (M i4) (linForm h) = C κ * pull (M i0) (linForm u))
    (hu : ∀ c : K, u ≠ c • h) : False := by
  have hLhom : (homogeneousComponent a A).IsHomogeneous a := homogeneousComponent_isHomogeneous a A
  have hLma : ∀ r, (homogeneousComponent a A).degreeOf r ≤ 1 := fun r ↦
    (degreeOf_homogeneousComponent_le a A r).trans (hAma r)
  by_cases h1 : pull (M i1) (homogeneousComponent a A) = 0
  · -- `h ∣ L`
    have hhL : linForm h ∣ homogeneousComponent a A := linForm_dvd_of_vanish hk₀ fun e he ↦ by
      obtain ⟨n, rfl⟩ := hker1 e he
      rw [← eval_pull, h1, map_zero]
    have honto : ∀ i ∈ ({i0, i4} : Set ι), Function.Surjective (act (M i)) := by
      rintro i (rfl | rfl)
      exacts [honto0, honto4]
    exact cascade_false F hF0 M hF1 hcop hA0 a hAa hBa {i0, i4} (fun i _ j _ ↦ hcross i j)
      (fun i hi ↦ pull_ne_zero (honto i hi) hL) fun k H hHhom hH0 hpair ↦
        regM_dvd M i0 i4 honto0 honto4 hLhom hL hLma h k₀ hk₀ hhL Nn hN hhN hα u κ hκ hh4 hu
          hHhom hH0 hpair
  · -- face `i1` is a source: full closure
    refine reg_false_of_order F hF0 M hF1 hcop hA0 a hAa hBa hL {i0, i4} {i0, i1, i4} ?_
      (fun i _ j _ ↦ hcross i j) ?_ ?_ 0 fun T hT e _ ↦ hfull T hT e
    · rintro i (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · rintro i (rfl | rfl)
      exacts [honto0, honto4]
    · rintro i (rfl | rfl | rfl)
      exacts [pull_ne_zero honto0 hL, h1, pull_ne_zero honto4 hL]

/-- **Theorem M.** -/
theorem regM_false [DecidableEq σ] [Infinite K] {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (hA0 : eval (0 : σ → K) A = 0)
    (hB0 : eval (0 : σ → K) B = 0) (hAma : ∀ r, A.degreeOf r ≤ 1)
    (hBma : ∀ r, B.degreeOf r ≤ 1) (i0 i1 i4 : ι)
    (hcross : ∀ i j : ι, aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (honto0 : Function.Surjective (act (M i0))) (honto4 : Function.Surjective (act (M i4)))
    (hfull : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i4} : Set ι), ∀ j ∈ ({i0, i1, i4} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → ∀ e : σ → K, e ∈ T)
    (h : σ → K) (k₀ : σ) (hk₀ : h k₀ ≠ 0)
    (hker1 : ∀ e : σ → K, ∑ v, h v * e v = 0 → ∃ n : τ → K, act (M i1) n = e)
    (Nn : Submodule K (σ → K))
    (hN : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i4} : Set ι), ∀ j ∈ ({i0, i4} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → Nn ≤ T)
    (hhN : ∀ e ∈ Nn, ∑ v, h v * e v = 0)
    (hα : ∀ (P : MvPolynomial σ K) (d : ℕ), 2 ≤ d → P.IsHomogeneous d →
      (∀ r, P.degreeOf r ≤ 1) → (∀ e ∈ Nn, shift e P = P) → P = 0)
    (u : σ → K) (κ : K) (hκ : κ ≠ 0)
    (hh4 : pull (M i4) (linForm h) = C κ * pull (M i0) (linForm u))
    (hu : ∀ c : K, u ≠ c • h) : False := by
  have hA : A ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hB : B ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨a, hAa, hLa, -⟩ := exists_order hA
  obtain ⟨b, hBb, hLb, -⟩ := exists_order hB
  rcases le_total a b with hab | hba
  · exact regM_false_of_order F hF0 M hF1 hcop hA0 a hAa (Ideal.pow_le_pow_right hab hBb) hLa
      hAma i0 i1 i4 hcross honto0 honto4 hfull h k₀ hk₀ hker1 Nn hN hhN hα u κ hκ hh4 hu
  · exact regM_false_of_order F hF0 M hF1 hcop.symm hB0 b hBb (Ideal.pow_le_pow_right hba hAa)
      hLb hBma i0 i1 i4 (fun i j ↦ by linear_combination hcross j i) honto0 honto4 hfull h k₀ hk₀
      hker1 Nn hN hhN hα u κ hκ hh4 hu

end IntegrableSystems.BHCC.RegCascade
