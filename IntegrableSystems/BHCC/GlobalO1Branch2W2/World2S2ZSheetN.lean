/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSheet

/-!
# Theorem GN: the sheet theorem without a rank condition (`World2S2ZSheetN`)

Theorem GN of round `20261208-O1-sing-thmG` (draft 2), verified in round `20261208-O1-sheetN`
(`docs/conjectures/o1-sing02-close.md`, section 21).

Setting of Theorem G' (`sheet_theorem_of_order`): coprime `A`, `B`, `A, B ∈ 𝔪 ^ a`, `L = A_a ≠ 0`,
two faces `F₀`, `F₁` with onto first-order parts `J₀`, `J₁` and the cross identity. Let `N` be a
subspace with
* (CL0) `J₀ n ∈ N → J₁ n ∈ N` and (CL1) `J₁ n ∈ N → J₀ n ∈ N` for every `n`;
* (SP) every `e ∈ N` is `J₁ n + J₀ n'` with `J₀ n = 0` and `J₁ n' = 0`;
* (S) a coordinate `s` that vanishes on `N`.
So `N = J₁ (ker J₀) + J₀ (ker J₁)` and this sum is closed under the pair transfers. Then `L` is invariant
along `N` (`sheet_theorem_N_of_order`). There is no rank condition and no first-order sharing
`J₁ η - J₀ η ∈ N`; the hypotheses of G' imply (CL0), (CL1), (SP) (`gn_hyps_of_g'`).

The proof is the cascade of G' with three changes.
* The step identity is used without `G ∘ J₀ = G ∘ J₁` (`pair_identity_gen`).
* Its two denominators are written through the other face: `G ∘ J₀ = Γ₁ ∘ J₁` with
  `Γ₁ = G ∘ J₀ ∘ S₁` (`S₁` a right inverse of `J₁`), and `Γ₁` is `N`-invariant by (CL0), (CL1)
  (`transfer_inv`, `pull_transfer`). Shifting along `ker J₀` gives polynomial differences of `Γ₁ H / L`
  (`polyDiff_of_pair_gen`), and symmetrically for `Γ₀ H / L`.
* The new denominator is the reduced denominator `L₁` of `H / L`: Lemma D makes the part of `L₁`
  prime to `Γ = Γ₀ Γ₁` invariant, and the rest divides `Γ`, so it is invariant by
  `inv_of_dvd_inv` (a divisor of an invariant polynomial is invariant, any characteristic). Since
  `L₁ ∣ L`, it does not vanish at the good point.

* `inv_of_dvd_inv`: divisors of translation-invariant polynomials are invariant.
* `pair_identity_gen`: the step identity with two denominators.
* `polyDiff_of_pair_gen`: polynomial differences of `Γ H / L` along `J₁ (ker J₀)`.
* `sheet_theorem_N_of_order` (**Theorem GN**): `L` is invariant along `N`.
* `sheet_split_false_N`: Theorem GN with Theorem R and a covering face.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.RegCascade

open MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {K : Type*} [Field K]

/-! ### Divisors of invariant polynomials -/

section Divisors

variable [Infinite K]

/-- The translation `P(X) ↦ P(X + T e)` with a formal parameter `T`. -/
def shiftT (e : σ → K) : MvPolynomial σ K →ₐ[K] Polynomial (MvPolynomial σ K) :=
  aeval fun v ↦ Polynomial.C (X v) + Polynomial.C (C (e v)) * Polynomial.X

theorem eval_shiftT (e : σ → K) (t : K) (P : MvPolynomial σ K) :
    Polynomial.eval (C t) (shiftT e P) = shift (t • e) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [shiftT, shift, aeval_C, Polynomial.algebraMap_apply, Polynomial.eval_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v ih =>
    rw [map_mul, map_mul, Polynomial.eval_mul, ih]
    apply congrArg (fun q : MvPolynomial σ K ↦ shift (t • e) p * q)
    simp only [shiftT, shift, aeval_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Pi.smul_apply, smul_eq_mul, C_mul]
    ring

/-- **Divisors of invariant polynomials are invariant** (any infinite field). -/
theorem inv_of_dvd_inv {N : Submodule K (σ → K)} {F E : MvPolynomial σ K} (hF : F ≠ 0)
    (hinv : ∀ e ∈ N, shift e F = F) (hE : E ∣ F) : ∀ e ∈ N, shift e E = E := by
  intro e he
  have hF' : shiftT e F = Polynomial.C F := by
    refine sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
    refine Set.infinite_of_injective_forall_mem (f := fun t : K ↦ (C t : MvPolynomial σ K))
      (C_injective σ K) fun t ↦ ?_
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, eval_shiftT,
      Polynomial.eval_C, hinv _ (N.smul_mem t he), sub_self]
  obtain ⟨R, rfl⟩ := hE
  have hE0 : E ≠ 0 := left_ne_zero_of_mul hF
  have hR0 : R ≠ 0 := right_ne_zero_of_mul hF
  have hT0 (P : MvPolynomial σ K) (hP : P ≠ 0) : shiftT e P ≠ 0 := by
    intro h0
    have := eval_shiftT e 0 P
    rw [h0, Polynomial.eval_zero, zero_smul, shift_zero] at this
    exact hP this.symm
  rw [map_mul] at hF'
  have hdeg := congrArg Polynomial.natDegree hF'
  rw [Polynomial.natDegree_mul (hT0 E hE0) (hT0 R hR0), Polynomial.natDegree_C] at hdeg
  have h0 : shiftT e E = Polynomial.C ((shiftT e E).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have h1 := eval_shiftT e 1 E
  have h2 := eval_shiftT e 0 E
  rw [h0, Polynomial.eval_C] at h1 h2
  rw [one_smul] at h1
  rw [zero_smul, shift_zero] at h2
  rw [← h1, h2]

end Divisors

/-! ### Pullbacks along linear maps -/

omit [Fintype σ] in
theorem isHomogeneous_linForm (u : τ → K) : (linForm u).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun c _ ↦ isHomogeneous_C_mul_X (u c) c

theorem isHomogeneous_pull (M : σ → τ → K) {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) : (pull M P).IsHomogeneous d := by
  have := hP.aeval (g := fun v ↦ linForm (M v)) (fun v ↦ isHomogeneous_linForm (M v))
  rwa [one_mul] at this

omit [Fintype σ] in
theorem act_sub (M : σ → τ → K) (n₁ n₂ : τ → K) : act M (n₁ - n₂) = act M n₁ - act M n₂ := by
  funext v
  simp [act, mul_sub, Finset.sum_sub_distrib]

theorem pull_pull (M : σ → τ → K) (S : τ → σ → K) (P : MvPolynomial σ K) (w : σ → K) :
    eval w (pull S (pull M P)) = eval (act M (act S w)) P := by
  rw [eval_pull, eval_pull]

variable [Infinite K]

/-- The transferred denominator `Γ = G ∘ J₀ ∘ S₁` is invariant along `N` when `G` is and
`J₁ n ∈ N → J₀ n ∈ N`. -/
theorem transfer_inv {N : Submodule K (σ → K)} {M₀ M₁ : σ → τ → K} {S₁ : τ → σ → K}
    (hS : ∀ w : σ → K, act M₁ (act S₁ w) = w) (hcl : ∀ n, act M₁ n ∈ N → act M₀ n ∈ N)
    {G : MvPolynomial σ K} (hG : ∀ e ∈ N, shift e G = G) :
    ∀ e ∈ N, shift e (pull S₁ (pull M₀ G)) = pull S₁ (pull M₀ G) := by
  intro e he
  rw [shift_pull, shift_pull, hG _ (hcl _ (by rw [hS]; exact he))]

/-- `G ∘ J₀ = Γ ∘ J₁` for `Γ = G ∘ J₀ ∘ S₁`, when `G` is `N`-invariant and
`J₁ n ∈ N → J₀ n ∈ N`. -/
theorem pull_transfer {N : Submodule K (σ → K)} {M₀ M₁ : σ → τ → K} {S₁ : τ → σ → K}
    (hS : ∀ w : σ → K, act M₁ (act S₁ w) = w) (hcl : ∀ n, act M₁ n ∈ N → act M₀ n ∈ N)
    {G : MvPolynomial σ K} (hG : ∀ e ∈ N, shift e G = G) :
    pull M₁ (pull S₁ (pull M₀ G)) = pull M₀ G := by
  classical
  refine MvPolynomial.funext fun η ↦ ?_
  rw [eval_pull, pull_pull, eval_pull]
  refine eval_eq_of_sub_mem hG ?_
  rw [← act_sub]
  refine hcl _ ?_
  rw [act_sub, hS, sub_self]
  exact N.zero_mem

/-! ### The step identity with two denominators -/

omit [Infinite K] in
/-- **The cascade step without first-order sharing of the denominator.** For `G` homogeneous of
degree `g` and `G B - t A ∈ 𝔪 ^ (a + (k + g))`, the leading forms `H` of `G B - t A` and `L` of `A`
satisfy `G∘J₂ · H∘J₁ · L∘J₂ - G∘J₁ · H∘J₂ · L∘J₁ = L∘J₁ · L∘J₂ · ρ` with `ρ` a polynomial. -/
theorem pair_identity_gen {F₁ F₂ : σ → Ser τ K}
    (h1 : ∀ v, PowerSeries.constantCoeff (F₁ v) = 0)
    (h2 : ∀ v, PowerSeries.constantCoeff (F₂ v) = 0) {M₁ M₂ : σ → τ → K}
    (hM1 : ∀ v, PowerSeries.coeff 1 (F₁ v) = linForm (M₁ v))
    (hM2 : ∀ v, PowerSeries.coeff 1 (F₂ v) = linForm (M₂ v))
    {A B G t : MvPolynomial σ K} {a k g : ℕ} (hA : A ∈ idealOfVars σ K ^ a)
    (hG : G.IsHomogeneous g) (hR : G * B - t * A ∈ idealOfVars σ K ^ (a + (k + g)))
    (hcross : aeval F₁ B * aeval F₂ A = aeval F₂ B * aeval F₁ A)
    (hL1 : pull M₁ (homogeneousComponent a A) ≠ 0)
    (hL2 : pull M₂ (homogeneousComponent a A) ≠ 0) :
    ∃ ρ : MvPolynomial τ K,
      pull M₂ G * pull M₁ (homogeneousComponent (a + (k + g)) (G * B - t * A)) *
          pull M₂ (homogeneousComponent a A) -
        pull M₁ G * pull M₂ (homogeneousComponent (a + (k + g)) (G * B - t * A)) *
          pull M₁ (homogeneousComponent a A) =
        pull M₁ (homogeneousComponent a A) * pull M₂ (homogeneousComponent a A) * ρ := by
  have hGm : G ∈ idealOfVars σ K ^ g := isHomogeneous_mem_pow hG
  have hGc : homogeneousComponent g G = G := homogeneousComponent_of_mem hG |>.trans (if_pos rfl)
  obtain ⟨ρ1, hρ1, hρ1c⟩ := aeval_ser_order h1 hA
  obtain ⟨ρ2, hρ2, hρ2c⟩ := aeval_ser_order h2 hA
  obtain ⟨s1, hs1, hs1c⟩ := aeval_ser_order h1 hR
  obtain ⟨s2, hs2, hs2c⟩ := aeval_ser_order h2 hR
  obtain ⟨γ1, hγ1, hγ1c⟩ := aeval_ser_order h1 hGm
  obtain ⟨γ2, hγ2, hγ2c⟩ := aeval_ser_order h2 hGm
  rw [funext hM1] at hρ1c hs1c hγ1c
  rw [funext hM2] at hρ2c hs2c hγ2c
  change _ = pull M₁ _ at hρ1c hs1c hγ1c
  change _ = pull M₂ _ at hρ2c hs2c hγ2c
  rw [hGc] at hγ1c hγ2c
  rw [← hρ1c] at hL1
  rw [← hρ2c] at hL2
  have hX : (PowerSeries.X : Ser τ K) ≠ 0 := PowerSeries.X_ne_zero
  have key : aeval F₂ A * aeval F₁ (G * B - t * A) * aeval F₂ G -
      aeval F₁ A * aeval F₂ (G * B - t * A) * aeval F₁ G =
      aeval F₁ A * aeval F₂ A * (aeval F₂ t * aeval F₁ G - aeval F₁ t * aeval F₂ G) := by
    simp only [map_sub, map_mul]
    linear_combination (aeval F₁ G * aeval F₂ G) * hcross
  rw [hρ1, hρ2, hs1, hs2, hγ1, hγ2] at key
  set D := aeval F₂ t * γ1 - aeval F₁ t * γ2 with hD
  have key2 : (PowerSeries.X : Ser τ K) ^ (k + g) * (ρ2 * s1 * γ2 - ρ1 * s2 * γ1) =
      ρ1 * (ρ2 * D) := by
    apply mul_left_cancel₀ (pow_ne_zero (a + a + g) hX)
    rw [hD]
    linear_combination key
  have hn1 : ¬ (PowerSeries.X : Ser τ K) ∣ ρ1 := fun h ↦ hL1 (PowerSeries.X_dvd_iff.mp h)
  have hn2 : ¬ (PowerSeries.X : Ser τ K) ∣ ρ2 := fun h ↦ hL2 (PowerSeries.X_dvd_iff.mp h)
  obtain ⟨δ, hδ⟩ := PowerSeries.X_prime.pow_dvd_of_dvd_mul_left (k + g) hn2
    (PowerSeries.X_prime.pow_dvd_of_dvd_mul_left (k + g) hn1 ⟨_, key2.symm⟩)
  refine ⟨PowerSeries.constantCoeff δ, ?_⟩
  have key3 : ρ2 * s1 * γ2 - ρ1 * s2 * γ1 = ρ1 * ρ2 * δ := by
    apply mul_left_cancel₀ (pow_ne_zero (k + g) hX)
    rw [key2, hδ]
    ring
  have h3 := congrArg PowerSeries.constantCoeff key3
  simp only [map_sub, map_mul] at h3
  rw [hρ1c, hρ2c, hs1c, hs2c, hγ1c, hγ2c] at h3
  linear_combination h3

/-- **Polynomial differences of `Γ₁ H / L` along `J₁ (ker J₀)`.** From the step identity with
denominators `Γ₁ ∘ J₁` and `Γ₀ ∘ J₀`, a direction `n ∈ ker J₀` with `J₁ n = e`, a right inverse of
`J₁`, and `Γ₁` invariant along `e`. -/
theorem polyDiff_of_pair_gen {M₀ M₁ : σ → τ → K} {N₁ : τ → σ → K}
    (hN : ∀ w : σ → K, act M₁ (act N₁ w) = w) {Γ₀ Γ₁ H L : MvPolynomial σ K}
    {ρ : MvPolynomial τ K} (hL0 : pull M₀ L ≠ 0)
    (hpair : pull M₁ Γ₁ * pull M₁ H * pull M₀ L - pull M₀ Γ₀ * pull M₀ H * pull M₁ L =
      pull M₁ L * pull M₀ L * ρ)
    {n : τ → K} (hn0 : act M₀ n = 0) {e : σ → K} (hn1 : act M₁ n = e)
    (hGe : shift e Γ₁ = Γ₁) : PolyDiff (Γ₁ * H) L e := by
  have hs0 (P : MvPolynomial σ K) : shift n (pull M₀ P) = pull M₀ P := by
    rw [shift_pull, hn0, shift_zero]
  have hs1 (P : MvPolynomial σ K) : shift n (pull M₁ P) = pull M₁ (shift e P) := by
    rw [shift_pull, hn1]
  have h2 := congrArg (shift n) hpair
  simp only [map_sub, map_mul, hs0, hs1, hGe] at h2
  have hcancel : pull M₁ (Γ₁ * (H * shift e L - shift e H * L)) =
      pull M₁ (L * shift e L) * (ρ - shift n ρ) := by
    apply mul_left_cancel₀ hL0
    simp only [map_sub, map_mul]
    linear_combination pull M₁ (shift e L) * hpair - pull M₁ L * h2
  have h4 := congrArg (pull N₁) hcancel
  rw [pull_pull_rightInv hN, map_mul (pull N₁), pull_pull_rightInv hN] at h4
  refine ⟨-pull N₁ (ρ - shift n ρ), ?_⟩
  rw [map_mul, hGe]
  linear_combination -h4

/-- Polynomial differences survive multiplication of the numerator by an invariant factor. -/
theorem polyDiff_mul_inv {P L F : MvPolynomial σ K} {e : σ → K} (h : PolyDiff P L e)
    (hF : shift e F = F) : PolyDiff (F * P) L e := by
  obtain ⟨q, hq⟩ := h
  refine ⟨F * q, ?_⟩
  rw [map_mul, hF]
  linear_combination F * hq

/-! ### Theorem GN -/

/-- The hypotheses of Theorem G' imply those of Theorem GN. -/
theorem gn_hyps_of_g' {N : Submodule K (σ → K)} {M₀ M₁ : σ → τ → K}
    (hsh : ∀ n, act M₁ n - act M₀ n ∈ N)
    (hker : ∀ e ∈ N, ∃ n, act M₀ n = 0 ∧ act M₁ n = e) :
    (∀ n, act M₀ n ∈ N → act M₁ n ∈ N) ∧ (∀ n, act M₁ n ∈ N → act M₀ n ∈ N) ∧
      ∀ e ∈ N, ∃ n n', act M₀ n = 0 ∧ act M₁ n' = 0 ∧ act M₁ n + act M₀ n' = e := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun e he ↦ ?_⟩
  · have := N.add_mem (hsh n) hn
    rwa [sub_add_cancel] at this
  · have := N.sub_mem hn (hsh n)
    rwa [sub_sub_cancel] at this
  · obtain ⟨n, hn0, hn1⟩ := hker e he
    refine ⟨n, 0, hn0, ?_, ?_⟩
    · funext v; simp [act]
    · have : act M₀ (0 : τ → K) = 0 := by funext v; simp [act]
      rw [this, add_zero, hn1]

variable [DecidableEq σ] [IsAlgClosed K]

/-- **Theorem GN (the sheet theorem without a rank condition).** Two onto faces `F₀`, `F₁` with the
cross identity and a subspace `N` with (CL0) `J₀ n ∈ N → J₁ n ∈ N`, (CL1) `J₁ n ∈ N → J₀ n ∈ N`,
(SP) `N ⊆ J₁ (ker J₀) + J₀ (ker J₁)` and a coordinate `s` vanishing on `N`: the lowest form `L` of
`A` (order of `A` at most that of `B`) is invariant along `N`. -/
theorem sheet_theorem_N_of_order (F₀ F₁ : σ → Ser τ K)
    (hF₀ : ∀ v, PowerSeries.constantCoeff (F₀ v) = 0)
    (hF₁ : ∀ v, PowerSeries.constantCoeff (F₁ v) = 0) (M₀ M₁ : σ → τ → K)
    (hM₀ : ∀ v, PowerSeries.coeff 1 (F₀ v) = linForm (M₀ v))
    (hM₁ : ∀ v, PowerSeries.coeff 1 (F₁ v) = linForm (M₁ v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a)
    (hL : homogeneousComponent a A ≠ 0)
    (hcross : aeval F₀ B * aeval F₁ A = aeval F₁ B * aeval F₀ A)
    (hon₀ : Function.Surjective (act M₀)) (hon₁ : Function.Surjective (act M₁))
    (N : Submodule K (σ → K)) (hcl₀ : ∀ n, act M₀ n ∈ N → act M₁ n ∈ N)
    (hcl₁ : ∀ n, act M₁ n ∈ N → act M₀ n ∈ N)
    (hspan : ∀ e ∈ N, ∃ n n', act M₀ n = 0 ∧ act M₁ n' = 0 ∧ act M₁ n + act M₀ n' = e)
    (s : σ) (hs : ∀ e ∈ N, e s = 0) :
    ∀ e ∈ N, shift e (homogeneousComponent a A) = homogeneousComponent a A := by
  classical
  by_contra hII
  set L := homogeneousComponent a A with hLdef
  have hLhom : L.IsHomogeneous a := homogeneousComponent_isHomogeneous a A
  obtain ⟨p, q, hps, hLp, hqp, hqL⟩ := exists_sheet_good_point hLhom hs hII
  have hpq : p - q ∈ N := by
    have := N.neg_mem hqp
    rwa [neg_sub] at this
  have hL0 : pull M₀ L ≠ 0 := pull_ne_zero hon₀ hL
  have hL1 : pull M₁ L ≠ 0 := pull_ne_zero hon₁ hL
  obtain ⟨S₀, hS₀⟩ := exists_rightInv M₀ hon₀
  obtain ⟨S₁, hS₁⟩ := exists_rightInv M₁ hon₁
  have hcross' : aeval F₁ B * aeval F₀ A = aeval F₀ B * aeval F₁ A := by
    linear_combination -hcross
  have hcas : ∀ k : ℕ, ∃ (g : ℕ) (G t : MvPolynomial σ K), G.IsHomogeneous g ∧
      (∀ e ∈ N, shift e G = G) ∧ eval p G ≠ 0 ∧ t ∈ idealOfVars σ K ^ g ∧
      G * B - t * A ∈ idealOfVars σ K ^ (a + (k + g)) := by
    intro k
    induction k with
    | zero => exact ⟨0, 1, 0, isHomogeneous_one _ _, fun e _ ↦ map_one _, by simp, by simp,
        by simpa using hBa⟩
    | succ k ih =>
      obtain ⟨g, G, t, hGh, hGinv, hGp, ht, hrem⟩ := ih
      set H := homogeneousComponent (a + (k + g)) (G * B - t * A) with hHdef
      have hHhom : H.IsHomogeneous (a + (k + g)) := homogeneousComponent_isHomogeneous _ _
      have hsub := sub_hc_mem hrem
      by_cases hH0 : H = 0
      · refine ⟨g, G, t, hGh, hGinv, hGp, ht, ?_⟩
        rw [← hHdef, hH0, sub_zero] at hsub
        rwa [show a + (k + 1 + g) = a + (k + g) + 1 by omega]
      have hG0 : G ≠ 0 := fun h0 ↦ hGp (by rw [h0, map_zero])
      -- the transferred denominators
      set Γ₁ := pull S₁ (pull M₀ G) with hΓ₁
      set Γ₀ := pull S₀ (pull M₁ G) with hΓ₀
      have hΓ₁inv : ∀ e ∈ N, shift e Γ₁ = Γ₁ := transfer_inv hS₁ hcl₁ hGinv
      have hΓ₀inv : ∀ e ∈ N, shift e Γ₀ = Γ₀ := transfer_inv hS₀ hcl₀ hGinv
      have hΓ₁J : pull M₁ Γ₁ = pull M₀ G := pull_transfer hS₁ hcl₁ hGinv
      have hΓ₀J : pull M₀ Γ₀ = pull M₁ G := pull_transfer hS₀ hcl₀ hGinv
      have hΓ₁0 : Γ₁ ≠ 0 := fun h0 ↦ pull_ne_zero hon₀ hG0 (by rw [← hΓ₁J, h0, map_zero])
      have hΓ₀0 : Γ₀ ≠ 0 := fun h0 ↦ pull_ne_zero hon₁ hG0 (by rw [← hΓ₀J, h0, map_zero])
      have hΓh : (Γ₀ * Γ₁).IsHomogeneous (g + g) :=
        (isHomogeneous_pull _ (isHomogeneous_pull _ hGh)).mul
          (isHomogeneous_pull _ (isHomogeneous_pull _ hGh))
      have hΓinv : ∀ e ∈ N, shift e (Γ₀ * Γ₁) = Γ₀ * Γ₁ := fun e he ↦ by
        rw [map_mul, hΓ₀inv e he, hΓ₁inv e he]
      -- the step identity
      obtain ⟨ρ, hρ⟩ := pair_identity_gen hF₁ hF₀ hM₁ hM₀ hAa hGh hrem hcross' hL1 hL0
      rw [← hHdef, ← hLdef] at hρ
      have hpair1 : pull M₁ Γ₁ * pull M₁ H * pull M₀ L - pull M₀ Γ₀ * pull M₀ H * pull M₁ L =
          pull M₁ L * pull M₀ L * ρ := by
        rw [hΓ₁J, hΓ₀J]; exact hρ
      have hpair0 : pull M₀ Γ₀ * pull M₀ H * pull M₁ L - pull M₁ Γ₁ * pull M₁ H * pull M₀ L =
          pull M₀ L * pull M₁ L * (-ρ) := by
        linear_combination -hpair1
      -- polynomial differences of `Γ H / L` along `N`
      have hpd1 : ∀ n, act M₀ n = 0 → PolyDiff (Γ₀ * Γ₁ * H) L (act M₁ n) := fun n hn ↦ by
        have he : act M₁ n ∈ N := hcl₀ n (by rw [hn]; exact N.zero_mem)
        have h1 := polyDiff_of_pair_gen hS₁ hL0 hpair1 hn rfl (hΓ₁inv _ he)
        rw [mul_assoc]
        exact polyDiff_mul_inv h1 (hΓ₀inv _ he)
      have hpd0 : ∀ n, act M₁ n = 0 → PolyDiff (Γ₀ * Γ₁ * H) L (act M₀ n) := fun n hn ↦ by
        have he : act M₀ n ∈ N := hcl₁ n (by rw [hn]; exact N.zero_mem)
        have h1 := polyDiff_of_pair_gen hS₀ hL1 hpair0 hn rfl (hΓ₀inv _ he)
        rw [mul_comm Γ₀, mul_assoc]
        exact polyDiff_mul_inv h1 (hΓ₁inv _ he)
      have hpd : ∀ e ∈ N, PolyDiff (Γ₀ * Γ₁ * H) L e := fun e he ↦ by
        obtain ⟨n, n', hn, hn', rfl⟩ := hspan e he
        exact polyDiff_add hL (hpd1 n hn) (hpd0 n' hn')
      -- the reduced denominator `L₁` of `H / L`
      obtain ⟨G1, H1, L1, hG1, hH1, hL1', hHe, hLe, hrel1, dG1, dH1, dL1, hG1h, hH1h, hL1h,
        hsH1, hsL1⟩ := exists_coprime_homog_factorization hHhom hLhom hH0 hL
      have hpd' : ∀ e ∈ N, PolyDiff (Γ₀ * Γ₁ * H1) L1 e := fun e he ↦ by
        have h1 := hpd e he
        rw [hHe, hLe, show Γ₀ * Γ₁ * (G1 * H1) = G1 * (Γ₀ * Γ₁ * H1) by ring] at h1
        exact polyDiff_of_mul hG1 h1
      obtain ⟨G0, H', D, hG0', hH', hD, hHe', hLe', hrel, dG0, dH', dD, hG0h, hH'h, hDh, hsH,
        hsL⟩ := exists_coprime_homog_factorization (hΓh.mul hH1h) hL1h
          (mul_ne_zero (mul_ne_zero hΓ₀0 hΓ₁0) hH1) hL1'
      have hDinv : ∀ e ∈ N, shift e D = D := fun e he ↦ by
        have h1 := hpd' e he
        rw [hHe', hLe'] at h1
        exact (transInv_of_polyDiff hrel hD hDh (polyDiff_of_mul hG0' h1)).1
      have hG0dvd : G0 ∣ Γ₀ * Γ₁ := by
        have hrelG0 : IsRelPrime G0 H1 :=
          (hrel1.symm.of_dvd_left ⟨D, hLe'⟩)
        exact hrelG0.dvd_of_dvd_mul_right ⟨H', by rw [← hHe']⟩
      have hG0inv : ∀ e ∈ N, shift e G0 = G0 :=
        inv_of_dvd_inv (mul_ne_zero hΓ₀0 hΓ₁0) hΓinv hG0dvd
      have hL1inv : ∀ e ∈ N, shift e L1 = L1 := fun e he ↦ by
        rw [hLe', map_mul, hG0inv e he, hDinv e he]
      have hL1p : eval p L1 ≠ 0 := by
        rw [eval_eq_of_sub_mem hL1inv hpq]
        intro h0
        apply hqL
        rw [hLe, map_mul, h0, mul_zero]
      have hLH : L1 * H = H1 * L := by rw [hHe, hLe]; ring
      refine ⟨dL1 + g, L1 * G, L1 * t + H1, hL1h.mul hGh,
        fun e he ↦ by rw [map_mul, hL1inv e he, hGinv e he], ?_, ?_, ?_⟩
      · rw [map_mul]
        exact mul_ne_zero hL1p hGp
      · refine Ideal.add_mem _ ?_ ?_
        · have h1 := Ideal.mul_mem_mul (isHomogeneous_mem_pow hL1h) ht
          rwa [← pow_add] at h1
        · exact Ideal.pow_le_pow_right (by omega) (isHomogeneous_mem_pow hH1h)
      · have hkey : L1 * G * B - (L1 * t + H1) * A = L1 * (G * B - t * A - H) - H1 * (A - L) := by
          linear_combination hLH
        rw [hkey]
        refine Ideal.sub_mem _ ?_ ?_
        · have h1 := Ideal.mul_mem_mul (isHomogeneous_mem_pow hL1h) hsub
          rwa [← pow_add, show dL1 + (a + (k + g) + 1) = a + (k + 1 + (dL1 + g)) by omega] at h1
        · have h1 := Ideal.mul_mem_mul (isHomogeneous_mem_pow hH1h) (sub_hc_mem hAa)
          rwa [← pow_add, show dH1 + (a + 1) = a + (k + 1 + (dL1 + g)) by omega] at h1
  exact rl_end_multi hcop a hAa hBa hL s p hps hLp fun k ↦
    let ⟨g, G, t, h1, _, h3, h4, h5⟩ := hcas k
    ⟨g, G, t, h1, h3, h4, h5⟩

/-- **Theorem GN with Theorem R and a covering face** (order of `A` at most that of `B`). -/
theorem sheet_split_false_N_of_order {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (hA0 : eval (0 : σ → K) A = 0) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a)
    (hL : homogeneousComponent a A ≠ 0)
    (hcross : ∀ i j : ι, aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (i0 i1 i3 : ι) (hon0 : Function.Surjective (act (M i0)))
    (hon1 : Function.Surjective (act (M i1))) (lamR3 : σ → K)
    (hclosR3 : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i1} : Set ι), ∀ j ∈ insert i3 ({i0, i1} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → ∀ e : σ → K, ∑ v, lamR3 v * e v = 0 → e ∈ T)
    (N : Submodule K (σ → K)) (hcl₀ : ∀ n, act (M i0) n ∈ N → act (M i1) n ∈ N)
    (hcl₁ : ∀ n, act (M i1) n ∈ N → act (M i0) n ∈ N)
    (hspan : ∀ e ∈ N, ∃ n n', act (M i0) n = 0 ∧ act (M i1) n' = 0 ∧
      act (M i1) n + act (M i0) n' = e)
    (s : σ) (hs : ∀ e ∈ N, e s = 0)
    (hc3 : ∀ y : σ → K, ∃ n : τ → K, y - act (M i3) n ∈ N) : False := by
  classical
  set Dom : Set ι := {i0, i1} with hDom
  have honto : ∀ i ∈ Dom, Function.Surjective (act (M i)) := by
    rintro i (rfl | rfl)
    exacts [hon0, hon1]
  have huseD : ∀ i ∈ Dom, pull (M i) (homogeneousComponent a A) ≠ 0 := fun i hi ↦
    pull_ne_zero (honto i hi) hL
  rcases ne_or_eq (pull (M i3) (homogeneousComponent a A)) 0 with h3 | h3
  · refine reg_false_of_order F hF0 M hF1 hcop hA0 a hAa hBa hL Dom (insert i3 Dom)
      (Set.subset_insert _ _) (fun i _ j _ ↦ hcross i j) honto ?_ lamR3 hclosR3
    rintro i (rfl | hi)
    exacts [h3, huseD i hi]
  have hinv := sheet_theorem_N_of_order (F i0) (F i1) (hF0 i0) (hF0 i1) (M i0) (M i1) (hF1 i0)
    (hF1 i1) hcop a hAa hBa hL (hcross i0 i1) hon0 hon1 N hcl₀ hcl₁ hspan s hs
  apply hL
  refine MvPolynomial.funext fun y ↦ ?_
  obtain ⟨n, hn⟩ := hc3 y
  rw [eval_eq_of_sub_mem hinv hn, ← eval_pull, h3, map_zero, map_zero]

/-- **Theorem GN with Theorem R and a covering face**, both orders of `A`, `B`. -/
theorem sheet_split_false_N {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (hA0 : eval (0 : σ → K) A = 0)
    (hB0 : eval (0 : σ → K) B = 0)
    (hcross : ∀ i j : ι, aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (i0 i1 i3 : ι) (hon0 : Function.Surjective (act (M i0)))
    (hon1 : Function.Surjective (act (M i1))) (lamR3 : σ → K)
    (hclosR3 : ∀ T : Submodule K (σ → K),
      (∀ i ∈ ({i0, i1} : Set ι), ∀ j ∈ insert i3 ({i0, i1} : Set ι), ∀ n : τ → K,
        act (M j) n ∈ T → act (M i) n ∈ T) → ∀ e : σ → K, ∑ v, lamR3 v * e v = 0 → e ∈ T)
    (N : Submodule K (σ → K)) (hcl₀ : ∀ n, act (M i0) n ∈ N → act (M i1) n ∈ N)
    (hcl₁ : ∀ n, act (M i1) n ∈ N → act (M i0) n ∈ N)
    (hspan : ∀ e ∈ N, ∃ n n', act (M i0) n = 0 ∧ act (M i1) n' = 0 ∧
      act (M i1) n + act (M i0) n' = e)
    (s : σ) (hs : ∀ e ∈ N, e s = 0)
    (hc3 : ∀ y : σ → K, ∃ n : τ → K, y - act (M i3) n ∈ N) : False := by
  have hA : A ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hB : B ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨a, hAa, hLa, -⟩ := exists_order hA
  obtain ⟨b', hBb, hLb, -⟩ := exists_order hB
  rcases le_total a b' with hab | hba
  · exact sheet_split_false_N_of_order F hF0 M hF1 hcop hA0 a hAa
      (Ideal.pow_le_pow_right hab hBb) hLa hcross i0 i1 i3 hon0 hon1 lamR3 hclosR3 N hcl₀ hcl₁
      hspan s hs hc3
  · exact sheet_split_false_N_of_order F hF0 M hF1 hcop.symm hB0 b' hBb
      (Ideal.pow_le_pow_right hba hAa) hLb (fun i j ↦ by linear_combination hcross j i) i0 i1 i3
      hon0 hon1 lamR3 hclosR3 N hcl₀ hcl₁ hspan s hs hc3

end IntegrableSystems.BHCC.RegCascade
