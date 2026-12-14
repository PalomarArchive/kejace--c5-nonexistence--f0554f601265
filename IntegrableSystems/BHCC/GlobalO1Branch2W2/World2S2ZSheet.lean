/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZRegRLMulti

/-!
# The sheet theorem (Theorem G), algebraic form (`World2S2ZSheet`)

Theorem G of round `20261207-O1-sing02-f1` (`docs/conjectures/o1-sing02-close.md`, sections 19-20), proved
by the regularity cascade instead of the analytic sheets of the round's draft 2.

Setting of Theorem R (`reg_false_of_order`): coprime `A`, `B`, `A, B ∈ 𝔪 ^ a`, `L = A_a ≠ 0`, two faces
`F₀`, `F₁` (power series in `ε` with polynomial coefficients) with onto first-order parts `J₀`, `J₁`
and the cross identity. Let `N` be a subspace with
* (first-order sharing) `J₁ η - J₀ η ∈ N` for every `η`;
* (pair image) `N ⊆ J₁ (ker J₀)`;
* a coordinate `s` that vanishes on `N`.
Then `L` is invariant along `N` (`sheet_theorem_of_order`). For `N = ker e*_Σ ∩ ker λ` this is
`L ∈ K[X_Σ, λ]`.

The proof is the cascade of Theorem RL (`rl_multi_false`) with denominators `G` that are only
invariant along `N`, not shared exactly. The step identity then carries the factor `G ∘ J₀ = G ∘ J₁`
(`pair_identity_den`); shifting it along `ker J₀` and pulling back along a right inverse of `J₁` gives
polynomial differences of `G H / L` along `N` (`polyDiff_of_pair_den`). Lemma D makes every reduced
denominator `D` invariant along `N`, and the cascade continues with `D G²`. The End (`rl_end_multi`) is
Krull's theorem in a chart of the blow-up at a zero `p` of `L` at which no `N`-invariant factor of `L`
vanishes (`exists_sheet_good_point`, Nullstellensatz in one variable).

* `pair_identity_den`: the step identity with a first-order shared denominator.
* `polyDiff_of_pair_den`: polynomial differences of `G H / L` along `J₁ (ker J₀)`.
* `exists_sheet_good_point`: the good point of the End.
* `sheet_theorem_of_order` (**Theorem G**): `L` is invariant along `N`.
* `sheet_split_false`: Theorem G with Theorem R and a face `i3` with `im J_{i3} + N` everything.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.RegCascade

open MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {K : Type*} [Field K]

/-! ### The step identity with a first-order shared denominator -/

/-- **The cascade step with a denominator.** For `G` homogeneous of degree `g` with
`G ∘ J₁ = G ∘ J₂` and `G B - t A ∈ 𝔪 ^ (a + (k + g))`, the leading forms `H` of `G B - t A` and `L`
of `A` satisfy `(G ∘ J₁) (H∘J₁ · L∘J₂ - H∘J₂ · L∘J₁) = L∘J₁ · L∘J₂ · ρ` with `ρ` a polynomial. -/
theorem pair_identity_den {F₁ F₂ : σ → Ser τ K}
    (h1 : ∀ v, PowerSeries.constantCoeff (F₁ v) = 0)
    (h2 : ∀ v, PowerSeries.constantCoeff (F₂ v) = 0) {M₁ M₂ : σ → τ → K}
    (hM1 : ∀ v, PowerSeries.coeff 1 (F₁ v) = linForm (M₁ v))
    (hM2 : ∀ v, PowerSeries.coeff 1 (F₂ v) = linForm (M₂ v))
    {A B G t : MvPolynomial σ K} {a k g : ℕ} (hA : A ∈ idealOfVars σ K ^ a)
    (hG : G.IsHomogeneous g) (hR : G * B - t * A ∈ idealOfVars σ K ^ (a + (k + g)))
    (hcross : aeval F₁ B * aeval F₂ A = aeval F₂ B * aeval F₁ A)
    (hL1 : pull M₁ (homogeneousComponent a A) ≠ 0)
    (hL2 : pull M₂ (homogeneousComponent a A) ≠ 0) (hGs : pull M₁ G = pull M₂ G) :
    ∃ ρ : MvPolynomial τ K,
      pull M₁ G * (pull M₁ (homogeneousComponent (a + (k + g)) (G * B - t * A)) *
          pull M₂ (homogeneousComponent a A) -
        pull M₂ (homogeneousComponent (a + (k + g)) (G * B - t * A)) *
          pull M₁ (homogeneousComponent a A)) =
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
  rw [← hGs] at h3
  linear_combination h3

/-! ### Polynomial differences along the pair image -/

variable [Infinite K]

/-- **Polynomial differences of `G H / L` along `J₁ (ker J₀)`.** From the step identity of
`pair_identity_den` for the faces `1`, `0`, a direction `n ∈ ker J₀` with `J₁ n = e`, a right inverse
of `J₁` and `G` invariant along `e`. -/
theorem polyDiff_of_pair_den {M₀ M₁ : σ → τ → K} {N₁ : τ → σ → K}
    (hN : ∀ w : σ → K, act M₁ (act N₁ w) = w) {G H L : MvPolynomial σ K} {ρ : MvPolynomial τ K}
    (hL0 : pull M₀ L ≠ 0)
    (hpair : pull M₁ G * (pull M₁ H * pull M₀ L - pull M₀ H * pull M₁ L) =
      pull M₁ L * pull M₀ L * ρ)
    {n : τ → K} (hn0 : act M₀ n = 0) {e : σ → K} (hn1 : act M₁ n = e) (hGe : shift e G = G) :
    PolyDiff (G * H) L e := by
  have hs0 (P : MvPolynomial σ K) : shift n (pull M₀ P) = pull M₀ P := by
    rw [shift_pull, hn0, shift_zero]
  have hs1 (P : MvPolynomial σ K) : shift n (pull M₁ P) = pull M₁ (shift e P) := by
    rw [shift_pull, hn1]
  have h2 := congrArg (shift n) hpair
  simp only [map_sub, map_mul, hs0, hs1, hGe] at h2
  have hcancel : pull M₁ (G * (H * shift e L - shift e H * L)) =
      pull M₁ (L * shift e L) * (ρ - shift n ρ) := by
    apply mul_left_cancel₀ hL0
    simp only [map_sub, map_mul]
    linear_combination pull M₁ (shift e L) * hpair - pull M₁ L * h2
  have h4 := congrArg (pull N₁) hcancel
  rw [pull_pull_rightInv hN, map_mul (pull N₁), pull_pull_rightInv hN] at h4
  refine ⟨-pull N₁ (ρ - shift n ρ), ?_⟩
  rw [map_mul, hGe]
  linear_combination -h4

/-! ### The good point -/

theorem eval_add_smul_polynomial (L : MvPolynomial σ K) (x e : σ → K) (t : K) :
    Polynomial.eval t (eval₂ Polynomial.C
      (fun v ↦ Polynomial.C (x v) + Polynomial.C (e v) * Polynomial.X) L) = eval (x + t • e) L := by
  rw [← Polynomial.coe_evalRingHom, hom_eval₂]
  have h1 : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
    ext c; simp
  have h2 : (fun v ↦ (Polynomial.evalRingHom t)
      (Polynomial.C (x v) + Polynomial.C (e v) * Polynomial.X)) = x + t • e := by
    funext v
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h1, h2]
  rfl

/-- **The good point of the End.** If the homogeneous `L` is not invariant along `N` and the
coordinate `s` vanishes on `N`, there are `p`, `q` with `p s = 1`, `L(p) = 0`, `q - p ∈ N` and
`L(q) ≠ 0`. -/
theorem exists_sheet_good_point [IsAlgClosed K] {L : MvPolynomial σ K} {a : ℕ}
    (hL : L.IsHomogeneous a) {N : Submodule K (σ → K)} {s : σ} (hs : ∀ e ∈ N, e s = 0)
    (hII : ¬ ∀ e ∈ N, shift e L = L) :
    ∃ p q : σ → K, p s = 1 ∧ eval p L = 0 ∧ q - p ∈ N ∧ eval q L ≠ 0 := by
  classical
  push Not at hII
  obtain ⟨e, he, hne⟩ := hII
  obtain ⟨x, hx⟩ : ∃ x : σ → K, eval x (X s * (shift e L - L)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact mul_ne_zero (X_ne_zero s) (sub_ne_zero.mpr hne) (MvPolynomial.funext fun x ↦ by
      rw [hall x, map_zero])
  rw [map_mul, eval_X, map_sub, eval_shift] at hx
  have hxs : x s ≠ 0 := left_ne_zero_of_mul hx
  have hxe : eval (x + e) L ≠ eval x L := by
    have := right_ne_zero_of_mul hx
    exact sub_ne_zero.mp this
  set f : Polynomial K := eval₂ Polynomial.C
    (fun v ↦ Polynomial.C (x v) + Polynomial.C (e v) * Polynomial.X) L with hf
  have hf0 : f.eval 0 = eval x L := by rw [hf, eval_add_smul_polynomial, zero_smul, add_zero]
  have hf1 : f.eval 1 = eval (x + e) L := by rw [hf, eval_add_smul_polynomial, one_smul]
  have hdeg : f.degree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_degree_eq_zero h0] at hf0 hf1
    simp only [Polynomial.eval_C] at hf0 hf1
    exact hxe (by rw [← hf0, ← hf1])
  obtain ⟨t0, ht0⟩ := IsAlgClosed.exists_root f hdeg
  have hp0 : eval (x + t0 • e) L = 0 := by
    rw [← eval_add_smul_polynomial]
    exact ht0
  obtain ⟨q0, hq0N, hq0⟩ : ∃ q0 : σ → K, q0 - (x + t0 • e) ∈ N ∧ eval q0 L ≠ 0 := by
    by_cases hx0 : eval x L = 0
    · refine ⟨x + e, ?_, fun h ↦ hxe (by rw [h, hx0])⟩
      have : x + e - (x + t0 • e) = (1 - t0) • e := by
        rw [sub_smul, one_smul]; abel
      rw [this]
      exact N.smul_mem _ he
    · refine ⟨x, ?_, hx0⟩
      have : x - (x + t0 • e) = (-t0) • e := by
        rw [neg_smul]; abel
      rw [this]
      exact N.smul_mem _ he
  refine ⟨(x s)⁻¹ • (x + t0 • e), (x s)⁻¹ • q0, ?_, ?_, ?_, ?_⟩
  · simp [hs e he, inv_mul_cancel₀ hxs]
  · rw [eval_smul_of_isHomogeneous hL, hp0, mul_zero]
  · rw [← smul_sub]
    exact N.smul_mem _ hq0N
  · rw [eval_smul_of_isHomogeneous hL]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hxs)) hq0

/-! ### Theorem G -/

/-- A polynomial invariant along `N` has the same pullback along two linear maps whose difference
lands in `N`. -/
theorem pull_eq_of_inv {N : Submodule K (σ → K)} {M₀ M₁ : σ → τ → K}
    (hsh : ∀ n, act M₁ n - act M₀ n ∈ N) {G : MvPolynomial σ K}
    (hG : ∀ e ∈ N, shift e G = G) : pull M₁ G = pull M₀ G := by
  classical
  refine MvPolynomial.funext fun n ↦ ?_
  rw [eval_pull, eval_pull]
  exact eval_eq_of_sub_mem hG (hsh n)

variable [DecidableEq σ] [IsAlgClosed K]

/-- **Theorem G (the sheet theorem), algebraic form.** Two onto faces `F₀`, `F₁` with the cross
identity, a subspace `N` containing every `J₁ η - J₀ η` and contained in `J₁ (ker J₀)`, and a
coordinate `s` vanishing on `N`: the lowest form `L` of `A` (order of `A` at most that of `B`) is
invariant along `N`. -/
theorem sheet_theorem_of_order (F₀ F₁ : σ → Ser τ K)
    (hF₀ : ∀ v, PowerSeries.constantCoeff (F₀ v) = 0)
    (hF₁ : ∀ v, PowerSeries.constantCoeff (F₁ v) = 0) (M₀ M₁ : σ → τ → K)
    (hM₀ : ∀ v, PowerSeries.coeff 1 (F₀ v) = linForm (M₀ v))
    (hM₁ : ∀ v, PowerSeries.coeff 1 (F₁ v) = linForm (M₁ v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a)
    (hL : homogeneousComponent a A ≠ 0)
    (hcross : aeval F₀ B * aeval F₁ A = aeval F₁ B * aeval F₀ A)
    (hon₀ : Function.Surjective (act M₀)) (hon₁ : Function.Surjective (act M₁))
    (N : Submodule K (σ → K)) (hsh : ∀ n, act M₁ n - act M₀ n ∈ N)
    (hker : ∀ e ∈ N, ∃ n, act M₀ n = 0 ∧ act M₁ n = e) (s : σ) (hs : ∀ e ∈ N, e s = 0) :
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
  obtain ⟨N₁, hN₁⟩ := exists_rightInv M₁ hon₁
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
      obtain ⟨ρ, hρ⟩ := pair_identity_den hF₁ hF₀ hM₁ hM₀ hAa hGh hrem hcross' hL1 hL0
        (pull_eq_of_inv hsh hGinv)
      have hpd : ∀ e ∈ N, PolyDiff (G * H) L e := fun e he ↦ by
        obtain ⟨n, hn0, hn1⟩ := hker e he
        exact polyDiff_of_pair_den hN₁ hL0 hρ hn0 hn1 (hGinv e he)
      obtain ⟨G0, H', D, hG0, hH', hD, hHe, hLe, hrel, dG0, dH', dD, hG0h, hH'h, hDh, hsH,
        hsL⟩ := exists_coprime_homog_factorization (hGh.mul hHhom) hLhom (mul_ne_zero hG0 hH0) hL
      have hinv : ∀ e ∈ N, shift e D = D := fun e he ↦ by
        have h1 := hpd e he
        rw [hHe, hLe] at h1
        exact (transInv_of_polyDiff hrel hD hDh (polyDiff_of_mul hG0 h1)).1
      have hDp : eval p D ≠ 0 := by
        rw [eval_eq_of_sub_mem hinv hpq]
        intro h0
        apply hqL
        rw [hLe, map_mul, h0, mul_zero]
      have hDGH : D * (G * H) = H' * L := by rw [hHe, hLe]; ring
      refine ⟨dD + g + g, D * G * G, D * G * t + H', (hDh.mul hGh).mul hGh,
        fun e he ↦ by rw [map_mul, map_mul, hinv e he, hGinv e he], ?_, ?_, ?_⟩
      · rw [map_mul, map_mul]
        exact mul_ne_zero (mul_ne_zero hDp hGp) hGp
      · refine Ideal.add_mem _ ?_ ?_
        · have h1 := Ideal.mul_mem_mul (Ideal.mul_mem_mul (isHomogeneous_mem_pow hDh)
            (isHomogeneous_mem_pow hGh)) ht
          rwa [← pow_add, ← pow_add] at h1
        · exact Ideal.pow_le_pow_right (by omega) (isHomogeneous_mem_pow hH'h)
      · have hkey : D * G * G * B - (D * G * t + H') * A =
            D * G * (G * B - t * A - H) - H' * (A - L) := by
          linear_combination hDGH
        rw [hkey]
        refine Ideal.sub_mem _ ?_ ?_
        · have h1 := Ideal.mul_mem_mul (Ideal.mul_mem_mul (isHomogeneous_mem_pow hDh)
            (isHomogeneous_mem_pow hGh)) hsub
          rwa [← pow_add, ← pow_add,
            show dD + g + (a + (k + g) + 1) = a + (k + 1 + (dD + g + g)) by omega] at h1
        · have h1 := Ideal.mul_mem_mul (isHomogeneous_mem_pow hH'h) (sub_hc_mem hAa)
          rwa [← pow_add, show dH' + (a + 1) = a + (k + 1 + (dD + g + g)) by omega] at h1
  exact rl_end_multi hcop a hAa hBa hL s p hps hLp fun k ↦
    let ⟨g, G, t, h1, _, h3, h4, h5⟩ := hcas k
    ⟨g, G, t, h1, h3, h4, h5⟩

/-- **Theorem G with Theorem R and a covering face** (order of `A` at most that of `B`). Two onto
faces `i0`, `i1` as in `sheet_theorem_of_order`, and a face `i3` with `im J_{i3} + N` everything. If
`i3` is usable, Theorem R with sources `{i0, i1, i3}` applies (the closure contains the hyperplane
`lamR3 = 0`). If not, `L` is invariant along `N` and vanishes on `im J_{i3}`, so `L = 0`. -/
theorem sheet_split_false_of_order {ι : Type*} (F : ι → σ → Ser τ K)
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
    (N : Submodule K (σ → K)) (hsh : ∀ n, act (M i1) n - act (M i0) n ∈ N)
    (hker : ∀ e ∈ N, ∃ n, act (M i0) n = 0 ∧ act (M i1) n = e) (s : σ) (hs : ∀ e ∈ N, e s = 0)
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
  have hinv := sheet_theorem_of_order (F i0) (F i1) (hF0 i0) (hF0 i1) (M i0) (M i1) (hF1 i0)
    (hF1 i1) hcop a hAa hBa hL (hcross i0 i1) hon0 hon1 N hsh hker s hs
  apply hL
  refine MvPolynomial.funext fun y ↦ ?_
  obtain ⟨n, hn⟩ := hc3 y
  rw [eval_eq_of_sub_mem hinv hn, ← eval_pull, h3, map_zero, map_zero]

/-- **Theorem G with Theorem R and a covering face**, both orders of `A`, `B`. -/
theorem sheet_split_false {ι : Type*} (F : ι → σ → Ser τ K)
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
    (N : Submodule K (σ → K)) (hsh : ∀ n, act (M i1) n - act (M i0) n ∈ N)
    (hker : ∀ e ∈ N, ∃ n, act (M i0) n = 0 ∧ act (M i1) n = e) (s : σ) (hs : ∀ e ∈ N, e s = 0)
    (hc3 : ∀ y : σ → K, ∃ n : τ → K, y - act (M i3) n ∈ N) : False := by
  have hA : A ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hB : B ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨a, hAa, hLa, -⟩ := exists_order hA
  obtain ⟨b', hBb, hLb, -⟩ := exists_order hB
  rcases le_total a b' with hab | hba
  · exact sheet_split_false_of_order F hF0 M hF1 hcop hA0 a hAa
      (Ideal.pow_le_pow_right hab hBb) hLa hcross i0 i1 i3 hon0 hon1 lamR3 hclosR3 N hsh hker s
      hs hc3
  · exact sheet_split_false_of_order F hF0 M hF1 hcop.symm hB0 b' hBb
      (Ideal.pow_le_pow_right hba hAa) hLb (fun i j ↦ by linear_combination hcross j i) i0 i1 i3
      hon0 hon1 lamR3 hclosR3 N hsh hker s hs hc3

end IntegrableSystems.BHCC.RegCascade
