/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZRegRLMulti

/-!
# Theorem RL with several shared slots and Lemma U: the scenario split (`World2S2ZRegRLMultiSplit`)

`docs/conjectures/o1-sing02-close.md`, sections 11-12, the scenario table of the leaf `F3`, in
abstract form. Two onto target faces `i0`, `i2` (`Dom`) and three further faces `i1`, `i3`, `i4`.
Each further face is usable (`L ∘ J ≠ 0`) or not:
* `i3` usable: Theorem R with sources `Dom ∪ {i3}` (closure contains the hyperplane `λ_R3 = 0`);
* `i4` usable: Theorem R with sources `Dom ∪ {i4}`;
* otherwise `L ∉ K[X_Sig]` by test CII on the face `i3`, and
  * `i1` usable: Theorem RL with sources `Dom ∪ {i1}` and closure `span (e*_Sig)` (every
    invariant factor is a polynomial in `Sig`);
  * `i1` unusable: Theorem RL with sources `Dom` and closure `span (e*_Sig, λ)`, and Lemma U for
    the unipotent action of `i2` relative to `i0` (`λ ↦ λ + κ e*_l`).

* `act_eq_of_share`: exactly shared slots have equal first-order rows.
* `rl_multi_split_false`: the split, with both orders of `A`, `B`: `False`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.RegCascade

open MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {K : Type*} [Field K]

/-- Exactly shared slots have equal first-order rows. -/
theorem act_eq_of_share {F₁ F₂ : σ → Ser τ K} {M₁ M₂ : σ → τ → K}
    (h1 : ∀ v, PowerSeries.coeff 1 (F₁ v) = linForm (M₁ v))
    (h2 : ∀ v, PowerSeries.coeff 1 (F₂ v) = linForm (M₂ v)) {v : σ} (h : F₁ v = F₂ v)
    (n : τ → K) : act M₁ n v = act M₂ n v := by
  have := congrArg (eval n) ((h1 v).symm.trans ((congrArg (PowerSeries.coeff 1) h).trans (h2 v)))
  rwa [eval_linForm, eval_linForm] at this

variable [DecidableEq σ] [IsAlgClosed K] [CharZero K]

/-- The scenario split with the order of `A` at most the order of `B`. -/
theorem rl_multi_split_false_of_order {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (hA0 : eval (0 : σ → K) A = 0) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a)
    (hL : homogeneousComponent a A ≠ 0)
    (hcross : ∀ i j : ι, aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (i0 i1 i2 i3 i4 : ι)
    (honto : ∀ i ∈ ({i0, i2} : Set ι), Function.Surjective (act (M i)))
    (lamR3 : σ → K)
    (hclosR3 : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i2} : Set ι), ∀ j ∈ insert i3 ({i0, i2} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → ∀ e : σ → K, ∑ v, lamR3 v * e v = 0 → e ∈ T)
    (lamR4 : σ → K)
    (hclosR4 : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i2} : Set ι), ∀ j ∈ insert i4 ({i0, i2} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → ∀ e : σ → K, ∑ v, lamR4 v * e v = 0 → e ∈ T)
    (Sig : Finset σ) {s : σ} (hs : s ∈ Sig)
    (hshare : ∀ i ∈ insert i1 ({i0, i2} : Set ι), ∀ j ∈ insert i1 ({i0, i2} : Set ι),
      ∀ v ∈ Sig, F i v = F j v)
    (hclosS1 : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i2} : Set ι), ∀ j ∈ insert i1 ({i0, i2} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → ∀ e ∈ sigLamSub Sig 0, e ∈ T)
    (lam : σ → K)
    (hclosS0 : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i2} : Set ι), ∀ j ∈ ({i0, i2} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → ∀ e ∈ sigLamSub Sig lam, e ∈ T)
    (hlamS : ∀ u ∈ Sig, lam u = 0) {v0 : σ} (hv0 : lam v0 ≠ 0) {l : σ} (hl : l ∈ Sig) {κ : K}
    (hκ : κ ≠ 0)
    (hun : ∀ n : τ → K,
      ∑ v, lam v * act (M i2) n v = ∑ v, lam v * act (M i0) n v + κ * act (M i0) n l)
    (hc3 : ∀ y : σ → K, ∃ n : τ → K, ∀ u ∈ Sig, act (M i3) n u = y u) : False := by
  classical
  set Dom : Set ι := {i0, i2} with hDom
  have huseD : ∀ i ∈ Dom, pull (M i) (homogeneousComponent a A) ≠ 0 := fun i hi ↦
    pull_ne_zero (honto i hi) hL
  rcases ne_or_eq (pull (M i3) (homogeneousComponent a A)) 0 with h3 | h3
  · refine reg_false_of_order F hF0 M hF1 hcop hA0 a hAa hBa hL Dom (insert i3 Dom)
      (Set.subset_insert _ _) (fun i _ j _ ↦ hcross i j) honto ?_ lamR3 hclosR3
    rintro i (rfl | hi)
    exacts [h3, huseD i hi]
  rcases ne_or_eq (pull (M i4) (homogeneousComponent a A)) 0 with h4 | -
  · refine reg_false_of_order F hF0 M hF1 hcop hA0 a hAa hBa hL Dom (insert i4 Dom)
      (Set.subset_insert _ _) (fun i _ j _ ↦ hcross i j) honto ?_ lamR4 hclosR4
    rintro i (rfl | hi)
    exacts [h4, huseD i hi]
  have hII : ¬ InSig Sig (homogeneousComponent a A) := not_inSig_of_unusable hL h3 hc3
  rcases ne_or_eq (pull (M i1) (homogeneousComponent a A)) 0 with h1 | -
  · refine rl_multi_false F hF0 M hF1 hcop a hAa hBa hL Dom (insert i1 Dom)
      (Set.subset_insert _ _) (fun i _ j _ ↦ hcross i j) honto ?_ Sig hs hshare
      (sigLamSub Sig 0) (fun T hT e he ↦ hclosS1 T hT e he)
      (fun D H' d _ _ _ _ hinv _ ↦ inSig_of_inv_sigSub hinv) hII
    rintro i (rfl | hi)
    exacts [h1, huseD i hi]
  · have hi0 : i0 ∈ Dom := Set.mem_insert _ _
    have hi2 : i2 ∈ Dom := Set.mem_insert_of_mem _ rfl
    have hsh : ∀ (n : τ → K), ∀ u ∈ Sig, act (M i2) n u = act (M i0) n u := fun n u hu ↦
      act_eq_of_share (hF1 i2) (hF1 i0)
        (hshare i2 (Set.mem_insert_of_mem _ hi2) i0 (Set.mem_insert_of_mem _ hi0) u hu) n
    exact rl_multi_false F hF0 M hF1 hcop a hAa hBa hL Dom Dom subset_rfl
      (fun i _ j _ ↦ hcross i j) honto huseD Sig hs
      (fun i hi j hj ↦ hshare i (Set.mem_insert_of_mem _ hi) j (Set.mem_insert_of_mem _ hj))
      (sigLamSub Sig lam) (fun T hT e he ↦ hclosS0 T hT e he)
      (fun D H' d hD hDh hrel _ hinv hpair ↦ inSig_of_unipotent hlamS hv0 hl hκ
        (honto i0 hi0) hsh hun hD hDh hrel hinv (hpair i0 hi0 i2 hi2)) hII

/-- **The scenario split for two onto faces and three further faces** (Theorem R, Theorem RL with
several shared slots, Lemma U, test CII): coprime `A`, `B` vanishing at the origin, `False`. -/
theorem rl_multi_split_false {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (hA0 : eval (0 : σ → K) A = 0)
    (hB0 : eval (0 : σ → K) B = 0)
    (hcross : ∀ i j : ι, aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (i0 i1 i2 i3 i4 : ι)
    (honto : ∀ i ∈ ({i0, i2} : Set ι), Function.Surjective (act (M i)))
    (lamR3 : σ → K)
    (hclosR3 : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i2} : Set ι), ∀ j ∈ insert i3 ({i0, i2} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → ∀ e : σ → K, ∑ v, lamR3 v * e v = 0 → e ∈ T)
    (lamR4 : σ → K)
    (hclosR4 : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i2} : Set ι), ∀ j ∈ insert i4 ({i0, i2} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → ∀ e : σ → K, ∑ v, lamR4 v * e v = 0 → e ∈ T)
    (Sig : Finset σ) {s : σ} (hs : s ∈ Sig)
    (hshare : ∀ i ∈ insert i1 ({i0, i2} : Set ι), ∀ j ∈ insert i1 ({i0, i2} : Set ι),
      ∀ v ∈ Sig, F i v = F j v)
    (hclosS1 : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i2} : Set ι), ∀ j ∈ insert i1 ({i0, i2} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → ∀ e ∈ sigLamSub Sig 0, e ∈ T)
    (lam : σ → K)
    (hclosS0 : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i2} : Set ι), ∀ j ∈ ({i0, i2} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → ∀ e ∈ sigLamSub Sig lam, e ∈ T)
    (hlamS : ∀ u ∈ Sig, lam u = 0) {v0 : σ} (hv0 : lam v0 ≠ 0) {l : σ} (hl : l ∈ Sig) {κ : K}
    (hκ : κ ≠ 0)
    (hun : ∀ n : τ → K,
      ∑ v, lam v * act (M i2) n v = ∑ v, lam v * act (M i0) n v + κ * act (M i0) n l)
    (hc3 : ∀ y : σ → K, ∃ n : τ → K, ∀ u ∈ Sig, act (M i3) n u = y u) : False := by
  have hA : A ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hB : B ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨a, hAa, hLa, -⟩ := exists_order hA
  obtain ⟨b', hBb, hLb, -⟩ := exists_order hB
  rcases le_total a b' with hab | hba
  · exact rl_multi_split_false_of_order F hF0 M hF1 hcop hA0 a hAa
      (Ideal.pow_le_pow_right hab hBb) hLa hcross i0 i1 i2 i3 i4 honto lamR3 hclosR3 lamR4
      hclosR4 Sig hs hshare hclosS1 lam hclosS0 hlamS hv0 hl hκ hun hc3
  · exact rl_multi_split_false_of_order F hF0 M hF1 hcop.symm hB0 b' hBb
      (Ideal.pow_le_pow_right hba hAa) hLb (fun i j ↦ by linear_combination hcross j i) i0 i1 i2
      i3 i4 honto lamR3 hclosR3 lamR4 hclosR4 Sig hs hshare hclosS1 lam hclosS0 hlamS hv0 hl hκ
      hun hc3

end IntegrableSystems.BHCC.RegCascade
