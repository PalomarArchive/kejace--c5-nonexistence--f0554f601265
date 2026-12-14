/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZRegRL

/-!
# Theorem RL with Lemma P: the tests CII and CI (`World2S2ZRegRLClose`)

`docs/conjectures/o1-sing02-close.md`, section 11.3, abstract form. The closure `N*` of the source
faces is the common kernel of `e*_s` and one further form `λ` with `λ_s = 0` (`slotLamSub s λ`,
`dim V = 2`, `Σ = {s}`). An unusable face `b` (`L ∘ J_b = 0`) excludes both alternatives of
Theorem RL when:
* (CII) the row `s` of `J_b` is nonzero, so `L = c X s ^ a` would give `L ∘ J_b ≠ 0`;
* (CI a) `N* + im J_b` is everything, so an `N*`-invariant factor `D` with `D ∘ J_b = 0` is zero;
* (CI b) `im J_b + span (e_v : v ∈ Sp)` is everything for a set `Sp` of slots with `λ_v ≠ 0`.
  Every such slot is a variable of `D` (else `D` would be invariant along `ker e*_s`, a polynomial
  in `X s`), so by Lemma P the cofactor `L / D` vanishes everywhere.

* `rl_close_P`: Theorem RL with the tests: `False`.
* `rl_split_false`: the scenario split for one non-onto face `b`: if `b` is a source, Theorem R
  with sources `Dom ∪ {b}` (closure of codimension at most one); otherwise `rl_close_P` with
  sources `Dom`. Both orders of `A`, `B` are handled.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.RegCascade

open MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {K : Type*} [Field K]

/-- The common kernel of `e*_s` and `λ`. -/
def slotLamSub (s : σ) (lam : σ → K) : Submodule K (σ → K) where
  carrier := {e | e s = 0 ∧ ∑ v, lam v * e v = 0}
  zero_mem' := ⟨rfl, by simp⟩
  add_mem' := fun {x y} hx hy ↦ ⟨by simp [hx.1, hy.1], by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx.2, hy.2, add_zero]⟩
  smul_mem' := fun c x hx ↦ ⟨by simp [hx.1], by
    have h1 : ∑ v, lam v * (c • x) v = c * ∑ v, lam v * x v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, hx.2, mul_zero]⟩

theorem mem_slotLamSub {s : σ} {lam e : σ → K} :
    e ∈ slotLamSub s lam ↔ e s = 0 ∧ ∑ v, lam v * e v = 0 := Iff.rfl

variable [DecidableEq σ]

/-- A polynomial invariant along `slotLamSub s λ` and independent of a slot `v` with `λ_v ≠ 0`
only depends on `X s`. -/
theorem eval_eq_single_of_inv [Infinite K] {D : MvPolynomial σ K} {s : σ} {lam : σ → K}
    (hlam : lam s = 0) (hinv : ∀ e ∈ slotLamSub s lam, shift e D = D) {v : σ} (hv : lam v ≠ 0)
    (hvD : v ∉ D.vars) (x : σ → K) : eval x D = eval (Pi.single s (x s)) D := by
  have hvs : v ≠ s := fun h ↦ hv (h ▸ hlam)
  set c := (∑ w, lam w * x w) / lam v with hc
  set x' : σ → K := Pi.single s (x s) + c • Pi.single v 1 with hx'
  have he : x - x' ∈ slotLamSub s lam := by
    refine ⟨?_, ?_⟩
    · simp [hx', Pi.single_apply, hvs.symm]
    · simp only [hx', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sub, mul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, hlam, zero_mul, zero_add]
      rw [hc]
      field_simp
      ring
  have h1 : eval x D = eval x' D := by
    have h2 := congrArg (eval x') (hinv _ he)
    rw [eval_shift, add_sub_cancel] at h2
    exact h2
  rw [h1]
  refine eval_congr_vars fun w hw ↦ ?_
  have hwv : w ≠ v := fun h ↦ hvD (h ▸ hw)
  simp [hx', Pi.single_apply, hwv]

/-- **Theorem RL with the tests CII and CI** (one shared slot, `dim V = 2`): `False`. -/
theorem rl_close_P [IsAlgClosed K] {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a)
    (hL : homogeneousComponent a A ≠ 0) (hLma : ∀ r, (homogeneousComponent a A).degreeOf r ≤ 1)
    (Dom Sf : Set ι) (hDS : Dom ⊆ Sf)
    (hcross : ∀ i ∈ Sf, ∀ j ∈ Sf,
      aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (honto : ∀ i ∈ Dom, Function.Surjective (act (M i)))
    (huse : ∀ i ∈ Sf, pull (M i) (homogeneousComponent a A) ≠ 0) (s : σ)
    (hshare : ∀ i ∈ Sf, ∀ j ∈ Sf, F i s = F j s) (lam : σ → K) (hlam : lam s = 0)
    (hclos : ∀ T : Submodule K (σ → K),
      (∀ i ∈ Dom, ∀ j ∈ Sf, ∀ n : τ → K, act (M j) n ∈ T → act (M i) n ∈ T) →
      ∀ e ∈ slotLamSub s lam, e ∈ T)
    (b : ι) (hb : pull (M b) (homogeneousComponent a A) = 0)
    (hc1 : ∃ n : τ → K, act (M b) n s ≠ 0)
    (hc2 : ∀ y : σ → K, ∃ n : τ → K, y - act (M b) n ∈ slotLamSub s lam)
    (Sp : Finset σ) (hSp : ∀ v ∈ Sp, lam v ≠ 0)
    (hc3 : ∀ y : σ → K, ∃ n : τ → K, ∀ v, v ∉ Sp → y v = act (M b) n v) : False := by
  classical
  rcases rl_one_slot F hF0 M hF1 hcop a hAa hBa hL Dom Sf hDS hcross honto huse s hshare
    (slotLamSub s lam) (fun T hT e he ↦ hclos T hT e he) with ⟨D, ⟨L', hL'⟩, hinv, x, hx⟩ |
    ⟨c, hc⟩
  · -- the first alternative: Lemma P
    have hD0 : D ≠ 0 := fun h0 ↦ hL (by rw [hL', h0, zero_mul])
    have hDb : pull (M b) D ≠ 0 := by
      intro h0
      apply hD0
      refine MvPolynomial.funext fun y ↦ ?_
      obtain ⟨n, hn⟩ := hc2 y
      have h1 := congrArg (eval (act (M b) n)) (hinv _ hn)
      rw [eval_shift, add_sub_cancel] at h1
      rw [h1, ← eval_pull, h0, map_zero, map_zero]
    have hSpD : ∀ v ∈ Sp, v ∈ D.vars := fun v hv ↦ by
      by_contra hvD
      exact hx (eval_eq_single_of_inv hlam hinv (hSp v hv) hvD x)
    have hL'0 : L' = 0 := MvPolynomial.funext fun y ↦ by
      obtain ⟨n, hn⟩ := hc3 y
      have h1 := ma_vanish_span hL hLma hL' hb hDb n (y - act (M b) n) fun v hv ↦ by
        by_cases hvS : v ∈ Sp
        · exact absurd (hSpD v hvS) hv
        · simp [hn v hvS]
      rw [add_sub_cancel] at h1
      rw [h1, map_zero]
    exact hL (by rw [hL', hL'0, mul_zero])
  · -- the second alternative: CII
    obtain ⟨n, hn⟩ := hc1
    have h1 := congrArg (eval n) hb
    rw [eval_pull, hc, map_zero, map_mul, map_pow, eval_C, eval_X] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hL (by rw [hc, h2, map_zero, zero_mul])
    · exact hn (eq_zero_of_pow_eq_zero h2)

/-- The scenario split for one non-onto face `b` with the order of `A` at most the order of `B`. -/
theorem rl_split_false_of_order [IsAlgClosed K] {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (hA0 : eval (0 : σ → K) A = 0) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a)
    (hL : homogeneousComponent a A ≠ 0) (hAma : ∀ r, A.degreeOf r ≤ 1)
    (hcross : ∀ i j : ι, aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (Dom : Set ι) (honto : ∀ i ∈ Dom, Function.Surjective (act (M i))) (b : ι) (lamR : σ → K)
    (hclosR : ∀ T : Submodule K (σ → K),
      (∀ i ∈ Dom, ∀ j ∈ insert b Dom, ∀ n : τ → K, act (M j) n ∈ T → act (M i) n ∈ T) →
      ∀ e : σ → K, ∑ v, lamR v * e v = 0 → e ∈ T)
    (s : σ) (hshare : ∀ i ∈ Dom, ∀ j ∈ Dom, F i s = F j s) (lam : σ → K) (hlam : lam s = 0)
    (hclos : ∀ T : Submodule K (σ → K),
      (∀ i ∈ Dom, ∀ j ∈ Dom, ∀ n : τ → K, act (M j) n ∈ T → act (M i) n ∈ T) →
      ∀ e ∈ slotLamSub s lam, e ∈ T)
    (hc1 : ∃ n : τ → K, act (M b) n s ≠ 0)
    (hc2 : ∀ y : σ → K, ∃ n : τ → K, y - act (M b) n ∈ slotLamSub s lam)
    (Sp : Finset σ) (hSp : ∀ v ∈ Sp, lam v ≠ 0)
    (hc3 : ∀ y : σ → K, ∃ n : τ → K, ∀ v, v ∉ Sp → y v = act (M b) n v) : False := by
  have hLma : ∀ r, (homogeneousComponent a A).degreeOf r ≤ 1 := fun r ↦
    (degreeOf_homogeneousComponent_le a A r).trans (hAma r)
  have huseD : ∀ i ∈ Dom, pull (M i) (homogeneousComponent a A) ≠ 0 := fun i hi ↦
    pull_ne_zero (honto i hi) hL
  by_cases hb : pull (M b) (homogeneousComponent a A) = 0
  · exact rl_close_P F hF0 M hF1 hcop a hAa hBa hL hLma Dom Dom subset_rfl
      (fun i _ j _ ↦ hcross i j) honto huseD s hshare lam hlam hclos b hb hc1 hc2 Sp hSp hc3
  · refine reg_false_of_order F hF0 M hF1 hcop hA0 a hAa hBa hL Dom (insert b Dom)
      (Set.subset_insert b Dom) (fun i _ j _ ↦ hcross i j) honto ?_ lamR hclosR
    rintro i (rfl | hi)
    exacts [hb, huseD i hi]

/-- **The scenario split for one non-onto face** (`docs/conjectures/o1-sing02-close.md`, objective
4 of section 15): coprime multiaffine `A`, `B` vanishing at the origin, onto target faces `Dom`
sharing the slot `s` exactly, a face `b`: if `b` is a source, Theorem R with sources `Dom ∪ {b}`;
if not, Theorem RL with Lemma P on the face `b`. -/
theorem rl_split_false [IsAlgClosed K] {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (hA0 : eval (0 : σ → K) A = 0)
    (hB0 : eval (0 : σ → K) B = 0) (hAma : ∀ r, A.degreeOf r ≤ 1)
    (hBma : ∀ r, B.degreeOf r ≤ 1)
    (hcross : ∀ i j : ι, aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (Dom : Set ι) (honto : ∀ i ∈ Dom, Function.Surjective (act (M i))) (b : ι) (lamR : σ → K)
    (hclosR : ∀ T : Submodule K (σ → K),
      (∀ i ∈ Dom, ∀ j ∈ insert b Dom, ∀ n : τ → K, act (M j) n ∈ T → act (M i) n ∈ T) →
      ∀ e : σ → K, ∑ v, lamR v * e v = 0 → e ∈ T)
    (s : σ) (hshare : ∀ i ∈ Dom, ∀ j ∈ Dom, F i s = F j s) (lam : σ → K) (hlam : lam s = 0)
    (hclos : ∀ T : Submodule K (σ → K),
      (∀ i ∈ Dom, ∀ j ∈ Dom, ∀ n : τ → K, act (M j) n ∈ T → act (M i) n ∈ T) →
      ∀ e ∈ slotLamSub s lam, e ∈ T)
    (hc1 : ∃ n : τ → K, act (M b) n s ≠ 0)
    (hc2 : ∀ y : σ → K, ∃ n : τ → K, y - act (M b) n ∈ slotLamSub s lam)
    (Sp : Finset σ) (hSp : ∀ v ∈ Sp, lam v ≠ 0)
    (hc3 : ∀ y : σ → K, ∃ n : τ → K, ∀ v, v ∉ Sp → y v = act (M b) n v) : False := by
  have hA : A ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hB : B ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨a, hAa, hLa, -⟩ := exists_order hA
  obtain ⟨b', hBb, hLb, -⟩ := exists_order hB
  rcases le_total a b' with hab | hba
  · exact rl_split_false_of_order F hF0 M hF1 hcop hA0 a hAa (Ideal.pow_le_pow_right hab hBb) hLa
      hAma hcross Dom honto b lamR hclosR s hshare lam hlam hclos hc1 hc2 Sp hSp hc3
  · exact rl_split_false_of_order F hF0 M hF1 hcop.symm hB0 b' hBb
      (Ideal.pow_le_pow_right hba hAa) hLb hBma (fun i j ↦ by linear_combination hcross j i) Dom
      honto b lamR hclosR s hshare lam hlam hclos hc1 hc2 Sp hSp hc3

end IntegrableSystems.BHCC.RegCascade
