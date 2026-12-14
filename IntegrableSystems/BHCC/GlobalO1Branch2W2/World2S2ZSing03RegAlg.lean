/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegKrull

/-!
# The regularity cascade: Lemma D in translation form (`World2S2ZSing03RegAlg`)

Generic algebra for Theorem R of `docs/conjectures/o1-sing03-close.md`, section 14.1, over an
infinite field `K` (no hypothesis on the characteristic; this is the translation form of the round
`20261207-O1-sing03-reg`, correction 1).

* `shift e P` is `P(X + e)`; `pull M P` is `P ∘ J` for the linear map `J = act M` with matrix `M`.
* `PolyDiff H L e`: "`Φ(X + e) - Φ(X)` is a polynomial" for `Φ = H / L`, stated without fractions:
  `L · L(X + e)` divides `H(X + e) L - H L(X + e)`.
* `polyDiff_step` (the closedness step of 14.1): if a target face `i` is onto, a source face `j` has
  `L ∘ J_j ≠ 0`, and `H∘J_i · L∘J_j - H∘J_j · L∘J_i = L∘J_i · L∘J_j · π` with `π` a polynomial,
  then `PolyDiff H L (J_j n)` implies `PolyDiff H L (J_i n)`.
* `exists_polyDiff_submodule`: the set of `e` with `PolyDiff H L (c e)` for all `c` is a subspace,
  closed under `J_i J_j⁻¹` for targets `i` and sources `j`.
* `transInv_of_polyDiff` (Lemma D, first half): the reduced denominator `L'` is invariant under the
  translation, and it divides `H'(X + e) - H'`.
* `dvd_of_polyDiff_hyperplane` (**Lemma D**, objective 14.6 (2)): if `PolyDiff H L e` for every `e`
  in the kernel of a linear form `lam` (`lam = 0` allowed), `H`, `L` homogeneous with
  `deg L ≤ deg H`, then `L ∣ H`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.RegCascade

open MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {K : Type*} [Field K]

theorem eval_aeval_rc {σ τ : Type*} (f : σ → MvPolynomial τ K) (y : τ → K)
    (P : MvPolynomial σ K) : eval y (aeval f P) = eval (fun i ↦ eval y (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]

/-- Homogeneous polynomials scale. -/
theorem eval_smul_of_isHomogeneous {P : MvPolynomial σ K} {d : ℕ} (hP : P.IsHomogeneous d)
    (t : K) (w : σ → K) : eval (t • w) P = t ^ d * eval w P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hd : ∑ i, s i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hP.degree_eq_sum_deg_support hs).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hd]
  ring

/-! ### Translations -/

/-- The translation `P ↦ P(X + e)`. -/
def shift (e : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun v ↦ X v + C (e v))

omit [Fintype σ] in
theorem eval_shift (e w : σ → K) (P : MvPolynomial σ K) :
    eval w (shift e P) = eval (w + e) P := by
  rw [shift, eval_aeval_rc]
  have h : (fun i ↦ eval w (X i + C (e i))) = w + e := by
    funext v
    simp
  rw [h]

variable [Infinite K]

theorem shift_zero (P : MvPolynomial σ K) : shift (0 : σ → K) P = P :=
  MvPolynomial.funext fun w ↦ by rw [eval_shift, add_zero]

theorem shift_add (e₁ e₂ : σ → K) (P : MvPolynomial σ K) :
    shift e₁ (shift e₂ P) = shift (e₁ + e₂) P :=
  MvPolynomial.funext fun w ↦ by rw [eval_shift, eval_shift, eval_shift, add_assoc]

theorem shift_neg_shift (e : σ → K) (P : MvPolynomial σ K) : shift (-e) (shift e P) = P := by
  rw [shift_add, neg_add_cancel, shift_zero]

theorem shift_shift_neg (e : σ → K) (P : MvPolynomial σ K) : shift e (shift (-e) P) = P := by
  rw [shift_add, add_neg_cancel, shift_zero]

theorem shift_ne_zero (e : σ → K) {P : MvPolynomial σ K} (h : P ≠ 0) : shift e P ≠ 0 := by
  intro h0
  apply h
  have := shift_neg_shift e P
  rw [h0, map_zero] at this
  exact this.symm

theorem isRelPrime_shift {P Q : MvPolynomial σ K} (h : IsRelPrime P Q) (e : σ → K) :
    IsRelPrime (shift e P) (shift e Q) := by
  intro d hdP hdQ
  have h1 : shift (-e) d ∣ P := by
    have := map_dvd (shift (-e)) hdP
    rwa [shift_neg_shift] at this
  have h2 : shift (-e) d ∣ Q := by
    have := map_dvd (shift (-e)) hdQ
    rwa [shift_neg_shift] at this
  have hu := (h h1 h2).map (shift e)
  rwa [shift_shift_neg] at hu

/-! ### Linear forms and pullbacks -/

/-- The linear form with coefficient vector `u`. -/
def linForm (u : τ → K) : MvPolynomial τ K := ∑ c, C (u c) * X c

omit [Infinite K] in
theorem eval_linForm (u n : τ → K) : eval n (linForm u) = ∑ c, u c * n c := by
  simp [linForm]

/-- The linear map with matrix `M`. -/
def act (M : σ → τ → K) (n : τ → K) : σ → K := fun v ↦ ∑ c, M v c * n c

omit [Fintype σ] [Infinite K] in
theorem act_add (M : σ → τ → K) (n₁ n₂ : τ → K) : act M (n₁ + n₂) = act M n₁ + act M n₂ := by
  funext v
  simp [act, mul_add, Finset.sum_add_distrib]

omit [Fintype σ] [Infinite K] in
theorem act_smul (M : σ → τ → K) (c : K) (n : τ → K) : act M (c • n) = c • act M n := by
  funext v
  simp only [act, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The pullback `P ↦ P ∘ J` along the linear map `J = act M`. -/
def pull (M : σ → τ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial τ K :=
  aeval (fun v ↦ linForm (M v))

omit [Fintype σ] [Infinite K] in
theorem eval_pull (M : σ → τ → K) (n : τ → K) (P : MvPolynomial σ K) :
    eval n (pull M P) = eval (act M n) P := by
  rw [pull, eval_aeval_rc]
  have h : (fun i ↦ eval n (linForm (M i))) = act M n := by
    funext v
    exact eval_linForm _ _
  rw [h]

theorem shift_pull (M : σ → τ → K) (n : τ → K) (P : MvPolynomial σ K) :
    shift n (pull M P) = pull M (shift (act M n) P) :=
  MvPolynomial.funext fun w ↦ by
    rw [eval_shift, eval_pull, eval_pull, eval_shift, act_add]

omit [Infinite K] in
/-- An onto linear map has a linear right inverse. -/
theorem exists_rightInv [DecidableEq σ] (M : σ → τ → K) (h : Function.Surjective (act M)) :
    ∃ N : τ → σ → K, ∀ w : σ → K, act M (act N w) = w := by
  choose n hn using fun v : σ ↦ h (Pi.single v 1)
  refine ⟨fun c v ↦ n v c, fun w ↦ ?_⟩
  funext v'
  have h1 : ∀ v, ∑ c, M v' c * n v c = (Pi.single v (1 : K) : σ → K) v' := fun v ↦
    congrFun (hn v) v'
  calc act M (act (fun c v ↦ n v c) w) v'
      = ∑ c, M v' c * ∑ v, n v c * w v := rfl
    _ = ∑ v, w v * ∑ c, M v' c * n v c := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ v, w v * (Pi.single v (1 : K) : σ → K) v' := by simp only [h1]
    _ = w v' := by
        rw [Finset.sum_eq_single v']
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
        · intro h'; exact absurd (Finset.mem_univ _) h'

theorem pull_pull_rightInv {M : σ → τ → K} {N : τ → σ → K}
    (h : ∀ w : σ → K, act M (act N w) = w) (P : MvPolynomial σ K) :
    pull N (pull M P) = P :=
  MvPolynomial.funext fun w ↦ by rw [eval_pull, eval_pull, h]

/-- The pullback along an onto linear map is injective. -/
theorem pull_ne_zero [DecidableEq σ] {M : σ → τ → K} (h : Function.Surjective (act M))
    {P : MvPolynomial σ K} (hP : P ≠ 0) : pull M P ≠ 0 := by
  obtain ⟨N, hN⟩ := exists_rightInv M h
  intro h0
  apply hP
  have := pull_pull_rightInv hN P
  rw [h0, map_zero] at this
  exact this.symm

/-! ### Polynomial differences of a ratio -/

/-- `Φ(X + e) - Φ(X)` is a polynomial, for `Φ = H / L` (divisibility form). -/
def PolyDiff (H L : MvPolynomial σ K) (e : σ → K) : Prop :=
  L * shift e L ∣ shift e H * L - H * shift e L

theorem polyDiff_zero (H L : MvPolynomial σ K) : PolyDiff H L 0 := by
  unfold PolyDiff
  rw [shift_zero, shift_zero, sub_self]
  exact dvd_zero _

theorem polyDiff_add {H L : MvPolynomial σ K} (hL : L ≠ 0) {e₁ e₂ : σ → K}
    (h1 : PolyDiff H L e₁) (h2 : PolyDiff H L e₂) : PolyDiff H L (e₁ + e₂) := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  have hq2' := congrArg (shift e₁) hq2
  simp only [map_sub, map_mul, shift_add] at hq2'
  refine ⟨q1 + shift e₁ q2, ?_⟩
  apply mul_left_cancel₀ (shift_ne_zero e₁ hL)
  linear_combination L * hq2' + shift (e₁ + e₂) L * hq1

theorem polyDiff_of_mul {G H' L' : MvPolynomial σ K} (hG : G ≠ 0) {e : σ → K}
    (h : PolyDiff (G * H') (G * L') e) : PolyDiff H' L' e := by
  obtain ⟨q, hq⟩ := h
  simp only [map_mul] at hq
  refine ⟨q, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hG (shift_ne_zero e hG))
  linear_combination hq

/-- **The closedness step.** -/
theorem polyDiff_step {H L : MvPolynomial σ K} {Mi Mj : σ → τ → K} {N : τ → σ → K}
    (hN : ∀ w : σ → K, act Mi (act N w) = w) (hLj : pull Mj L ≠ 0)
    {π : MvPolynomial τ K}
    (hpair : pull Mi H * pull Mj L - pull Mj H * pull Mi L = pull Mi L * pull Mj L * π)
    {n : τ → K} (h : PolyDiff H L (act Mj n)) : PolyDiff H L (act Mi n) := by
  obtain ⟨q, hq⟩ := h
  have h3 := congrArg (pull Mj) hq
  simp only [map_sub, map_mul, ← shift_pull] at h3
  have h2 := congrArg (shift n) hpair
  simp only [map_sub, map_mul] at h2
  have hcancel : shift n (pull Mi H) * pull Mi L - pull Mi H * shift n (pull Mi L) =
      pull Mi L * shift n (pull Mi L) * (pull Mj q + shift n π - π) := by
    apply mul_left_cancel₀ (mul_ne_zero hLj (shift_ne_zero n hLj))
    linear_combination (pull Mi L * pull Mj L) * h2 -
      (shift n (pull Mi L) * shift n (pull Mj L)) * hpair +
      (pull Mi L * shift n (pull Mi L)) * h3
  have h4 := congrArg (pull N) hcancel
  simp only [shift_pull, map_sub, map_mul, pull_pull_rightInv hN] at h4
  exact ⟨_, h4⟩

/-- **The subspace of polynomial differences.** For target faces `Dom` (onto) and source faces `Src`
(`L ∘ J_j ≠ 0`) with the pair identities, the directions `e` with `PolyDiff H L (c e)` for all `c`
form a subspace closed under `J_i J_j⁻¹`. -/
theorem exists_polyDiff_submodule [DecidableEq σ] {ι : Type*} (H L : MvPolynomial σ K)
    (hL : L ≠ 0) (M : ι → σ → τ → K) (Dom Src : Set ι)
    (honto : ∀ i ∈ Dom, Function.Surjective (act (M i)))
    (huse : ∀ j ∈ Src, pull (M j) L ≠ 0)
    (hpair : ∀ i ∈ Dom, ∀ j ∈ Src, ∃ π : MvPolynomial τ K,
      pull (M i) H * pull (M j) L - pull (M j) H * pull (M i) L =
        pull (M i) L * pull (M j) L * π) :
    ∃ T : Submodule K (σ → K),
      (∀ i ∈ Dom, ∀ j ∈ Src, ∀ n : τ → K, act (M j) n ∈ T → act (M i) n ∈ T) ∧
      ∀ e ∈ T, PolyDiff H L e := by
  let T : Submodule K (σ → K) :=
    { carrier := {e | ∀ c : K, PolyDiff H L (c • e)}
      zero_mem' := fun c ↦ by rw [smul_zero]; exact polyDiff_zero H L
      add_mem' := fun {a b} ha hb c ↦ by rw [smul_add]; exact polyDiff_add hL (ha c) (hb c)
      smul_mem' := fun c a ha c' ↦ by rw [smul_smul]; exact ha _ }
  refine ⟨T, fun i hi j hj n hn c ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_rightInv (M i) (honto i hi)
    obtain ⟨π, hπ⟩ := hpair i hi j hj
    have h1 := hn c
    rw [← act_smul] at h1 ⊢
    exact polyDiff_step hN (huse j hj) hπ h1
  · have := he 1
    rwa [one_smul] at this

/-! ### Lemma D -/

/-- **Lemma D, first half.** A polynomial difference of a reduced ratio `H' / L'` with homogeneous
denominator: the denominator is invariant, and it divides the difference of the numerator. -/
theorem transInv_of_polyDiff {H' L' : MvPolynomial σ K} {d : ℕ} (hrel : IsRelPrime H' L')
    (hL' : L' ≠ 0) (hhom : L'.IsHomogeneous d) {e : σ → K} (h : PolyDiff H' L' e) :
    shift e L' = L' ∧ L' ∣ shift e H' - H' := by
  classical
  obtain ⟨q, hq⟩ := h
  have h1 : shift e L' ∣ L' :=
    (isRelPrime_shift hrel e).symm.dvd_of_dvd_mul_left ⟨H' + L' * q, by linear_combination hq⟩
  have h2 : L' ∣ shift e L' :=
    hrel.symm.dvd_of_dvd_mul_left ⟨shift e H' - shift e L' * q, by linear_combination -hq⟩
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  have hm : m2 * m1 = 1 := by
    apply mul_left_cancel₀ hL'
    rw [mul_one]
    conv_rhs => rw [hm1, hm2]
    ring
  obtain ⟨c, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp (IsUnit.of_mul_eq_one _ hm)
  -- pointwise: `L'(w + e) = L'(w) c`
  have hE (w : σ → K) : eval (w + e) L' = eval w L' * c := by
    have := congrArg (eval w) hm2
    rwa [eval_shift, map_mul, eval_C] at this
  -- by homogeneity the same holds for every nonzero multiple of `e`
  have hEt (t : K) (ht : t ≠ 0) (w : σ → K) : eval (w + t • e) L' = eval w L' * c := by
    have h1 : w + t • e = t • (t⁻¹ • w + e) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul]
    rw [h1, eval_smul_of_isHomogeneous hhom, hE, eval_smul_of_isHomogeneous hhom, inv_pow,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d ht), one_mul]
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : σ → K, eval w₀ L' ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hL' (MvPolynomial.funext fun w ↦ by rw [hall w, map_zero])
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, -1} : Finset K)
  have ht0 : t ≠ 0 := fun h0 ↦ ht (by simp [h0])
  have ht1 : 1 + t ≠ 0 := fun h0 ↦ ht (by
    have : t = -1 := by linear_combination h0
    simp [this])
  have hc1 : c = 1 := by
    have ha := hEt (1 + t) ht1 w₀
    have hb : w₀ + (1 + t) • e = (w₀ + t • e) + e := by
      rw [add_smul, one_smul, add_assoc, add_comm e]
    rw [hb, hE, hEt t ht0] at ha
    have hc0 : c ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, zero_mul] at hm
      exact zero_ne_one hm
    have : eval w₀ L' * c * (c - 1) = 0 := by linear_combination ha
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (mul_ne_zero hw₀ hc0)
    · linear_combination h'
  have hsL : shift e L' = L' := by rw [hm2, hc1, map_one, mul_one]
  refine ⟨hsL, q, ?_⟩
  apply mul_left_cancel₀ hL'
  rw [hsL] at hq
  linear_combination hq

/-- A polynomial that vanishes on the hyperplane `lam = 0` is divisible by the linear form. -/
theorem linForm_dvd_of_vanish [DecidableEq σ] {lam : σ → K} {k₀ : σ} (hk : lam k₀ ≠ 0)
    {P : MvPolynomial σ K}
    (h : ∀ e : σ → K, ∑ v, lam v * e v = 0 → eval e P = 0) : linForm lam ∣ P := by
  let ψ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    aeval (fun v ↦ if v = k₀ then X k₀ - C (lam k₀)⁻¹ * linForm lam else X v)
  have hψ0 : ψ P = 0 := by
    refine MvPolynomial.funext fun w ↦ ?_
    rw [map_zero, eval_aeval_rc]
    apply h
    have hval (v : σ) : eval w (if v = k₀ then X k₀ - C (lam k₀)⁻¹ * linForm lam else X v) =
        w v - if v = k₀ then (lam k₀)⁻¹ * ∑ c, lam c * w c else 0 := by
      split_ifs with hv
      · subst hv; simp [eval_linForm]
      · simp
    simp only [hval, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul, sub_self]
  set J : Ideal (MvPolynomial σ K) := Ideal.span {linForm lam}
  have hhom : (Ideal.Quotient.mk J).comp ψ.toRingHom = Ideal.Quotient.mk J := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun v ↦ ?_)
    · simp [ψ]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ψ, aeval_X]
      split_ifs with hv
      · subst hv
        refine Ideal.Quotient.eq.mpr ?_
        have : X v - C (lam v)⁻¹ * linForm lam - X v = -C (lam v)⁻¹ * linForm lam := by ring
        rw [this]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · rfl
  have hP : Ideal.Quotient.mk J P = 0 := by
    rw [← hhom]
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hψ0, map_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hP)

omit [Fintype σ] [Infinite K] in
theorem eval_zero_linForm {σ : Type*} [Fintype σ] (lam : σ → K) :
    eval (0 : σ → K) (linForm lam) = 0 := by
  rw [eval_linForm]
  simp

/-- **Lemma D** (translation form). If `Φ = H / L` has polynomial differences along every direction
of the hyperplane `lam = 0` (all directions when `lam = 0`), then `Φ` is a polynomial. -/
theorem dvd_of_polyDiff_hyperplane [DecidableEq σ] {H L : MvPolynomial σ K} {dH dL : ℕ}
    (hH : H.IsHomogeneous dH) (hL : L.IsHomogeneous dL) (hH0 : H ≠ 0) (hL0 : L ≠ 0)
    (hle : dL ≤ dH) (lam : σ → K)
    (hpd : ∀ e : σ → K, ∑ v, lam v * e v = 0 → PolyDiff H L e) : L ∣ H := by
  obtain ⟨G, H', L', hG, hH', hL', hHe, hLe, hrel, dG, dH', dL', hGh, hH'h, hL'h, hsH, hsL⟩ :=
    exists_coprime_homog_factorization hH hL hH0 hL0
  have hinv (e : σ → K) (he : ∑ v, lam v * e v = 0) :
      shift e L' = L' ∧ L' ∣ shift e H' - H' := by
    have h1 := hpd e he
    rw [hHe, hLe] at h1
    exact transInv_of_polyDiff hrel hL' hL'h (polyDiff_of_mul hG h1)
  have hdL0 : dL' = 0 := by
    by_contra hpos
    have hpos' : 0 < dL' := Nat.pos_of_ne_zero hpos
    have hz (P : MvPolynomial σ K) (d : ℕ) (hP : P.IsHomogeneous d) (hd : 0 < d) :
        eval (0 : σ → K) P = 0 := by
      have := eval_smul_of_isHomogeneous hP (0 : K) (0 : σ → K)
      rwa [zero_smul, zero_pow (Nat.pos_iff_ne_zero.mp hd), zero_mul] at this
    have hLv (e : σ → K) (he : ∑ v, lam v * e v = 0) : eval e L' = 0 := by
      have h1 := congrArg (eval (0 : σ → K)) (hinv e he).1
      rw [eval_shift, zero_add] at h1
      rw [h1]
      exact hz L' dL' hL'h hpos'
    have hHv (e : σ → K) (he : ∑ v, lam v * e v = 0) : eval e H' = 0 := by
      obtain ⟨q, hq⟩ := (hinv e he).2
      have h1 := congrArg (eval (0 : σ → K)) hq
      rw [map_sub, eval_shift, zero_add, map_mul, hz L' dL' hL'h hpos', zero_mul,
        hz H' dH' hH'h (by omega)] at h1
      linear_combination h1
    by_cases hlam : lam = 0
    · exact hL' (MvPolynomial.funext fun w ↦ by
        rw [hLv w (by simp [hlam]), map_zero])
    · obtain ⟨k₀, hk₀⟩ : ∃ k₀, lam k₀ ≠ 0 := by
        by_contra hall
        simp only [not_exists, not_not] at hall
        exact hlam (funext hall)
      have hu : IsUnit (linForm lam) :=
        hrel (linForm_dvd_of_vanish hk₀ hHv) (linForm_dvd_of_vanish hk₀ hLv)
      obtain ⟨W, hW⟩ := hu.exists_right_inv
      have hev := congrArg (eval (0 : σ → K)) hW
      rw [map_mul, eval_zero_linForm, zero_mul, map_one] at hev
      exact zero_ne_one hev
  obtain ⟨α, hLC⟩ : ∃ α : K, L' = C α := by
    rw [hdL0] at hL'h
    exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hL'h.totalDegree_le)⟩
  have hα : α ≠ 0 := fun h0 ↦ hL' (by rw [hLC, h0, map_zero])
  have h1 : L' * C α⁻¹ = 1 := by rw [hLC, ← map_mul, mul_inv_cancel₀ hα, map_one]
  refine ⟨C α⁻¹ * H', ?_⟩
  rw [hHe, hLe]
  linear_combination (-(G * H')) * h1

end IntegrableSystems.BHCC.RegCascade
