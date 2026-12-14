/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegAlpha
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Theorem RL for one shared slot (`World2S2ZRegRL`)

Theorem RL of `docs/conjectures/o1-sing02-close.md`, section 11.2, for one shared slot `s`, in the
setting of `World2S2ZSing03RegCascade` (polynomials in finitely many variables `σ` over an
algebraically closed field, paths that are power series in `ε` with polynomial coefficients).

The cascade is run with shifts that may have a power of `X s` as denominator, written without
fractions: `C_k` is `X s ^ N * B - t * A ∈ 𝔪 ^ (a + (k + N))` with `t ∈ 𝔪 ^ N`. Because the slot
`s` is exactly shared by the source faces (`F i s = F j s`), the pair `(A, X s ^ N * B)` satisfies
the cross identities, so the closedness step and Lemma D of `World2S2ZSing03RegAlg` apply verbatim
to the remainder. The reduced denominator `L'` of the next shift is invariant along the closure;
if it is a monomial `c X s ^ m` the cascade continues with `N + m`, otherwise it is the factor of
the first alternative.

* `ma_indep_of_mul` (**Lemma P**, first half): if `L = μ L'` is multiaffine, `L'` does not involve
  the variables of `μ`; `ma_vanish_span` (second half).
* `chartY s y0`: the chart `X s ↦ X s`, `X v ↦ X s (X v + y0 v)` of the blow-up at the origin,
  composed with a translation; `chartY_injective`, `chartY_hom`, `chartY_mem_pow`,
  `chartY_exists_preimage` (every polynomial is a preimage up to a power of `X s`).
* `exists_dvd_of_cascade`: Krull's intersection theorem in the form `A ∣ (r - 1) B`, `r ∈ 𝔪`.
* `rl_end` (**the End**): the localized cascade at all orders forces `L = c X s ^ a`.
* `rl_one_slot` (**Theorem RL**, one shared slot): `L` has a factor `D` that is invariant along
  every subspace closed under the faces and is not a polynomial in `X s`, or `L = c X s ^ a`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.RegCascade

open MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {K : Type*} [Field K]

/-! ### Evaluation depends only on the variables -/

theorem eval_congr_vars {P : MvPolynomial σ K} {x y : σ → K} (h : ∀ v ∈ P.vars, x v = y v) :
    eval x P = eval y P :=
  eval₂Hom_congr' (f₁ := RingHom.id K) rfl (fun i hi _ ↦ h i hi) rfl

/-! ### Lemma P -/

/-- **Lemma P** (first half). If `L = μ * L'` is multiaffine, `L'` does not involve the variables of
`μ`. -/
theorem ma_indep_of_mul [DecidableEq σ] {L μ L' : MvPolynomial σ K} (hL : L ≠ 0)
    (hma : ∀ r, L.degreeOf r ≤ 1) (hLμ : L = μ * L') {v : σ} (hv : v ∈ μ.vars) :
    v ∉ L'.vars := by
  have hμ : μ ≠ 0 := fun h0 ↦ hL (by rw [hLμ, h0, zero_mul])
  have hL' : L' ≠ 0 := fun h0 ↦ hL (by rw [hLμ, h0, mul_zero])
  have h1 := hma v
  rw [hLμ, degreeOf_mul_eq hμ hL'] at h1
  have h2 := mem_vars_iff_degreeOf_ne_zero.mp hv
  rw [mem_vars_iff_degreeOf_ne_zero]
  omega

/-- **Lemma P** (second half). If moreover `L ∘ J = 0` and `μ ∘ J ≠ 0`, then `L'` vanishes on
`im J + span (e_v : v ∈ vars μ)`. -/
theorem ma_vanish_span [DecidableEq σ] [Infinite K] {L μ L' : MvPolynomial σ K} (hL : L ≠ 0)
    (hma : ∀ r, L.degreeOf r ≤ 1) (hLμ : L = μ * L') {M : σ → τ → K} (hLM : pull M L = 0)
    (hμM : pull M μ ≠ 0) (n : τ → K) (w : σ → K) (hw : ∀ v, v ∉ μ.vars → w v = 0) :
    eval (act M n + w) L' = 0 := by
  have hL'M : pull M L' = 0 := by
    rw [hLμ, map_mul] at hLM
    exact (mul_eq_zero.mp hLM).resolve_left hμM
  have h1 : eval (act M n + w) L' = eval (act M n) L' := eval_congr_vars fun v hv ↦ by
    have : w v = 0 := hw v fun hvμ ↦ ma_indep_of_mul hL hma hLμ hvμ hv
    simp [this]
  rw [h1, ← eval_pull, hL'M, map_zero]

/-! ### The chart of the blow-up -/

section Chart

variable [DecidableEq σ]

/-- The chart `X s ↦ X s`, `X v ↦ X s (X v + y0 v)` (`v ≠ s`). -/
def chartY (s : σ) (y0 : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun v ↦ if v = s then X s else X s * (X v + C (y0 v))

/-- Its point map. -/
def chartPt (s : σ) (y0 : σ → K) (x : σ → K) : σ → K :=
  fun v ↦ if v = s then x s else x s * (x v + y0 v)

/-- The dehomogenization `X s ↦ 1`, `X v ↦ X v + y0 v`. -/
def dehomY (s : σ) (y0 : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun v ↦ if v = s then 1 else X v + C (y0 v)

/-- Its point map. -/
def dehomPt (s : σ) (y0 : σ → K) (x : σ → K) : σ → K :=
  fun v ↦ if v = s then 1 else x v + y0 v

theorem eval_chartY (s : σ) (y0 x : σ → K) (P : MvPolynomial σ K) :
    eval x (chartY s y0 P) = eval (chartPt s y0 x) P := by
  rw [chartY, eval_aeval_rc]
  have h : (fun v ↦ eval x (if v = s then X s else X s * (X v + C (y0 v)))) = chartPt s y0 x := by
    funext v
    unfold chartPt
    by_cases hv : v = s <;> simp [hv]
  rw [h]

theorem eval_dehomY (s : σ) (y0 x : σ → K) (P : MvPolynomial σ K) :
    eval x (dehomY s y0 P) = eval (dehomPt s y0 x) P := by
  rw [dehomY, eval_aeval_rc]
  have h : (fun v ↦ eval x (if v = s then (1 : MvPolynomial σ K) else X v + C (y0 v))) =
      dehomPt s y0 x := by
    funext v
    unfold dehomPt
    by_cases hv : v = s <;> simp [hv]
  rw [h]

theorem chartPt_eq_smul (s : σ) (y0 x : σ → K) : chartPt s y0 x = x s • dehomPt s y0 x := by
  funext v
  unfold chartPt dehomPt
  by_cases hv : v = s <;> simp [hv]

theorem chartY_X_s (s : σ) (y0 : σ → K) : chartY s y0 (X s) = X s := by
  simp [chartY]

variable [Infinite K]

/-- On a homogeneous polynomial of degree `d` the chart is `X s ^ d` times the dehomogenization. -/
theorem chartY_hom (s : σ) (y0 : σ → K) {P : MvPolynomial σ K} {d : ℕ} (hP : P.IsHomogeneous d) :
    chartY s y0 P = X s ^ d * dehomY s y0 P :=
  MvPolynomial.funext fun x ↦ by
    rw [eval_chartY, chartPt_eq_smul, eval_smul_of_isHomogeneous hP, map_mul, map_pow, eval_X,
      eval_dehomY]

/-- The chart is injective. -/
theorem chartY_eq_zero (s : σ) (y0 : σ → K) {P : MvPolynomial σ K} (h : chartY s y0 P = 0) :
    P = 0 := by
  have hv : ∀ y : σ → K, y s ≠ 0 → eval y P = 0 := fun y hy ↦ by
    let x : σ → K := fun v ↦ if v = s then y s else y v / y s - y0 v
    have hx : chartPt s y0 x = y := by
      funext v
      unfold chartPt
      by_cases hvs : v = s
      · subst hvs; simp [x]
      · simp only [x, if_neg hvs, if_pos rfl, sub_add_cancel]
        field_simp
    rw [← hx, ← eval_chartY, h, map_zero]
  have h2 : X s * P = 0 := MvPolynomial.funext fun y ↦ by
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y s = 0
    · rw [hy, zero_mul]
    · rw [hv y hy, mul_zero]
  exact (mul_eq_zero.mp h2).resolve_left (X_ne_zero s)

theorem chartY_injective (s : σ) (y0 : σ → K) {P Q : MvPolynomial σ K}
    (h : chartY s y0 P = chartY s y0 Q) : P = Q :=
  sub_eq_zero.mp (chartY_eq_zero s y0 (by rw [map_sub, h, sub_self]))

/-- The chart maps `𝔪 ^ n` into `(X s ^ n)`. -/
theorem chartY_mem_pow (s : σ) (y0 : σ → K) {P : MvPolynomial σ K} {n : ℕ}
    (hP : P ∈ idealOfVars σ K ^ n) : X s ^ n ∣ chartY s y0 P := by
  have h1 : idealOfVars σ K ≤ Ideal.comap (chartY s y0) (Ideal.span {X s}) := by
    rw [idealOfVars, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap, chartY, aeval_X, Ideal.mem_span_singleton]
    split_ifs
    · exact dvd_rfl
    · exact dvd_mul_right _ _
  have h3 := ((Ideal.pow_right_mono h1 n).trans (Ideal.le_comap_pow _ n)) hP
  rwa [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h3

/-- Every polynomial times a power of `X s` lies in the image of the chart. -/
theorem chartY_exists_preimage (s : σ) (y0 : σ → K) (g : MvPolynomial σ K) :
    ∃ (M : ℕ) (g' : MvPolynomial σ K), chartY s y0 g' = X s ^ M * g := by
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp [chartY]⟩
  | add p q hp hq =>
    obtain ⟨M1, p', hp'⟩ := hp
    obtain ⟨M2, q', hq'⟩ := hq
    refine ⟨M1 + M2, X s ^ M2 * p' + X s ^ M1 * q', ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, chartY_X_s, hp', hq']
    ring
  | mul_X p v ih =>
    obtain ⟨M, p', hp'⟩ := ih
    by_cases hv : v = s
    · subst hv
      exact ⟨M, p' * X v, by rw [map_mul, hp', chartY_X_s]; ring⟩
    · refine ⟨M + 1, p' * (X v - C (y0 v) * X s), ?_⟩
      have hXv : chartY s y0 (X v) = X s * (X v + C (y0 v)) := by simp [chartY, hv]
      rw [map_mul, map_sub, map_mul, hXv, hp', chartY_X_s]
      simp only [chartY, algHom_C, MvPolynomial.algebraMap_eq]
      ring

/-- The dehomogenization does not depend on the variable `X s`. -/
theorem eval_dehomY_update (s : σ) (y0 x : σ → K) (c : K) (P : MvPolynomial σ K) :
    eval (Function.update x s c) (dehomY s y0 P) = eval x (dehomY s y0 P) := by
  rw [eval_dehomY, eval_dehomY]
  have h : dehomPt s y0 (Function.update x s c) = dehomPt s y0 x := by
    funext v
    unfold dehomPt
    by_cases hv : v = s
    · simp [hv]
    · simp [hv, Function.update_of_ne hv]
  rw [h]

/-- `X s` divides a dehomogenization only if it is zero. -/
theorem eq_zero_of_X_dvd_dehomY (s : σ) (y0 : σ → K) {P : MvPolynomial σ K}
    (h : X s ∣ dehomY s y0 P) : dehomY s y0 P = 0 := by
  obtain ⟨q, hq⟩ := h
  refine MvPolynomial.funext fun x ↦ ?_
  rw [← eval_dehomY_update s y0 x 0, hq, map_mul, eval_X, Function.update_self, zero_mul,
    map_zero]

end Chart

/-! ### Krull's intersection theorem -/

/-- **Krull's intersection theorem**, divisibility form: if `B ∈ (A) + 𝔪 ^ k` for every `k`, then
`A ∣ (r - 1) B` for some `r ∈ 𝔪`. -/
theorem exists_dvd_of_cascade [Finite σ] {A B : MvPolynomial σ K}
    (hcas : ∀ k : ℕ, ∃ t : MvPolynomial σ K, B - t * A ∈ idealOfVars σ K ^ k) :
    ∃ r ∈ idealOfVars σ K, A ∣ (r - 1) * B := by
  classical
  set I := idealOfVars σ K with hI
  set J : Ideal (MvPolynomial σ K) := Ideal.span {A} with hJ
  have hsm (r a : MvPolynomial σ K) :
      r • (Ideal.Quotient.mk J a) = Ideal.Quotient.mk J (r * a) := rfl
  have hx : Ideal.Quotient.mk J B ∈
      (⨅ i : ℕ, I ^ i • ⊤ : Submodule (MvPolynomial σ K) (MvPolynomial σ K ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨t, ht⟩ := hcas i
    have hxe : Ideal.Quotient.mk J B = (B - t * A) • (Ideal.Quotient.mk J 1) := by
      rw [hsm, mul_one]
      refine Ideal.Quotient.eq.mpr ?_
      have : B - (B - t * A) = t * A := by ring
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rw [hxe]
    exact Submodule.smul_mem_smul ht Submodule.mem_top
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff I (Ideal.Quotient.mk J B)).mp hx
  rw [hsm] at hr
  have hmem : (r : MvPolynomial σ K) * B - B ∈ J := Ideal.Quotient.eq.mp hr
  refine ⟨r, r.2, ?_⟩
  have := Ideal.mem_span_singleton.mp hmem
  rwa [show (r : MvPolynomial σ K) * B - B = ((r : MvPolynomial σ K) - 1) * B by ring] at this

/-! ### The End -/

section End

variable [DecidableEq σ]

/-- A polynomial without zeros over an algebraically closed field is a nonzero constant. -/
theorem eq_C_of_forall_eval_ne_zero [IsAlgClosed K] {P : MvPolynomial σ K}
    (h : ∀ x : σ → K, eval x P ≠ 0) : ∃ c : K, P = C c := by
  classical
  have hz : zeroLocus K (Ideal.span {P}) = ∅ := by
    ext x
    simp only [mem_zeroLocus_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨P, Ideal.subset_span rfl, h x⟩
  have hrad := vanishingIdeal_zeroLocus_eq_radical (K := K) (Ideal.span {P})
  rw [hz] at hrad
  have h1 : (1 : MvPolynomial σ K) ∈ (Ideal.span {P}).radical := by
    rw [← hrad]
    intro x hx
    exact absurd hx (Set.notMem_empty x)
  obtain ⟨n, hn⟩ := h1
  rw [one_pow, Ideal.mem_span_singleton] at hn
  obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp (isUnit_of_dvd_one hn)
  exact ⟨c, hc⟩

variable [IsAlgClosed K]

/-- A homogeneous polynomial of degree `a` that is not `c X s ^ a` has a zero on `X s = 1`. -/
theorem exists_dehom_zero {L : MvPolynomial σ K} {a : ℕ} (hL : L.IsHomogeneous a) (s : σ)
    (hnot : ∀ c : K, L ≠ C c * X s ^ a) : ∃ y0 : σ → K, eval 0 (dehomY s y0 L) = 0 := by
  by_contra hall
  push_neg at hall
  have hne : ∀ z : σ → K, eval z (dehomY s 0 L) ≠ 0 := fun z ↦ by
    have h1 := hall z
    have h2 : dehomPt s z 0 = dehomPt s 0 z := by
      funext v; unfold dehomPt; split_ifs <;> simp
    rwa [eval_dehomY, h2, ← eval_dehomY] at h1
  obtain ⟨c, hc⟩ := eq_C_of_forall_eval_ne_zero hne
  apply hnot c
  refine chartY_injective s 0 ?_
  rw [chartY_hom s 0 hL, hc, map_mul, map_pow, chartY_X_s]
  simp [chartY]
  ring

/-- **The End of Theorem RL** (one shared slot). If the localized cascade runs to all orders, the
lowest form of `A` is `c X s ^ a`. -/
theorem rl_end {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a)
    (hL : homogeneousComponent a A ≠ 0) (s : σ)
    (hnot : ∀ c : K, homogeneousComponent a A ≠ C c * X s ^ a)
    (hcas : ∀ k : ℕ, ∃ (N : ℕ) (t : MvPolynomial σ K), t ∈ idealOfVars σ K ^ N ∧
      X s ^ N * B - t * A ∈ idealOfVars σ K ^ (a + (k + N))) : False := by
  classical
  have hLh : (homogeneousComponent a A).IsHomogeneous a := homogeneousComponent_isHomogeneous a A
  obtain ⟨y0, hy0⟩ := exists_dehom_zero hLh s hnot
  have hXs : (X s : MvPolynomial σ K) ≠ 0 := X_ne_zero s
  -- `φ A = X s ^ a * Ã`, `Ã = dehom L + X s R`
  obtain ⟨R, hR⟩ : X s ^ (a + 1) ∣ chartY s y0 (A - homogeneousComponent a A) :=
    chartY_mem_pow s y0 (sub_hc_mem hAa)
  obtain ⟨At, hAt, hφA⟩ : ∃ At : MvPolynomial σ K,
      At = dehomY s y0 (homogeneousComponent a A) + X s * R ∧ chartY s y0 A = X s ^ a * At := by
    refine ⟨_, rfl, ?_⟩
    rw [map_sub, chartY_hom s y0 hLh] at hR
    linear_combination hR
  obtain ⟨Bt, hφB⟩ : X s ^ a ∣ chartY s y0 B := chartY_mem_pow s y0 hBa
  have hAt0 : eval 0 At = 0 := by
    rw [hAt, map_add, map_mul, eval_X, hy0]
    simp
  have hdehom : dehomY s y0 (homogeneousComponent a A) ≠ 0 := fun h0 ↦ hL (chartY_eq_zero s y0 (by
    rw [chartY_hom s y0 hLh, h0, mul_zero]))
  have hXAt : ¬ X s ∣ At := fun hd ↦ hdehom (eq_zero_of_X_dvd_dehomY s y0
    ((dvd_add_left (dvd_mul_right (X s) R)).mp (hAt ▸ hd)))
  -- the cascade in the chart
  have hcas' : ∀ k : ℕ, ∃ t' : MvPolynomial σ K, Bt - t' * At ∈ idealOfVars σ K ^ k := by
    intro k
    obtain ⟨N, t, ht, hrem⟩ := hcas k
    obtain ⟨tt, htt⟩ := chartY_mem_pow s y0 ht
    obtain ⟨q, hq⟩ := chartY_mem_pow s y0 hrem
    refine ⟨tt, ?_⟩
    have hφrem : chartY s y0 (X s ^ N * B - t * A) = X s ^ (N + a) * (Bt - tt * At) := by
      rw [map_sub, map_mul, map_mul, map_pow, chartY_X_s, hφB, htt, hφA]
      ring
    rw [hφrem] at hq
    have hq' : Bt - tt * At = X s ^ k * q := by
      apply mul_left_cancel₀ (pow_ne_zero (N + a) hXs)
      rw [hq]
      ring
    rw [hq']
    exact Ideal.mul_mem_right _ _ (isHomogeneous_mem_pow (isHomogeneous_X_pow s k))
  obtain ⟨r, hr, hdvd⟩ := exists_dvd_of_cascade hcas'
  -- pull the divisibility back to `A, B`
  obtain ⟨M, u', hu'⟩ := chartY_exists_preimage s y0 (r - 1)
  obtain ⟨w, hw⟩ := hdvd
  obtain ⟨M2, w', hw'⟩ := chartY_exists_preimage s y0 (X s ^ M * w)
  have hφeq : chartY s y0 (A * w') = chartY s y0 (X s ^ M2 * u' * B) := by
    rw [map_mul, map_mul, map_mul, map_pow, chartY_X_s, hφA, hw', hu', hφB]
    linear_combination (-(X s ^ (M2 + M + a) : MvPolynomial σ K)) * hw
  have hAdvd : A ∣ X s ^ M2 * u' :=
    hcop.dvd_of_dvd_mul_right ⟨w', (chartY_injective s y0 hφeq).symm⟩
  have hAtdvd : At ∣ X s ^ (M2 + M) * (r - 1) := by
    have h1 := map_dvd (chartY s y0) hAdvd
    rw [hφA, map_mul, map_pow, chartY_X_s, hu'] at h1
    obtain ⟨z, hz⟩ := h1
    refine ⟨X s ^ a * z, ?_⟩
    rw [pow_add]
    linear_combination hz
  have hrel : IsRelPrime At (X s) :=
    ((MvPolynomial.X_prime : Prime (X s : MvPolynomial σ K)).irreducible.isRelPrime_iff_not_dvd.mpr
      hXAt).symm
  have hAtu : At ∣ r - 1 := (hrel.pow_right (n := M2 + M)).dvd_of_dvd_mul_left hAtdvd
  obtain ⟨z, hz⟩ := hAtu
  have hev := congrArg (eval (0 : σ → K)) hz
  rw [map_mul, hAt0, zero_mul, map_sub, map_one, eval_zero_of_mem_idealOfVars hr] at hev
  simp at hev

end End

/-! ### Theorem RL -/

/-- The cross identity for `(A, X s ^ N * B)` when the slot `s` is exactly shared. -/
theorem cross_X_pow {F₁ F₂ : σ → Ser τ K} {A B : MvPolynomial σ K} {s : σ} (N : ℕ)
    (hsh : F₁ s = F₂ s)
    (hcross : aeval F₁ B * aeval F₂ A = aeval F₂ B * aeval F₁ A) :
    aeval F₁ (X s ^ N * B) * aeval F₂ A = aeval F₂ (X s ^ N * B) * aeval F₁ A := by
  simp only [map_mul, map_pow, aeval_X, hsh]
  linear_combination (F₂ s) ^ N * hcross

/-- A homogeneous polynomial that only depends on `X s` is `c X s ^ d`. -/
theorem eq_C_mul_X_pow_of_eval [DecidableEq σ] [Infinite K] {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) (s : σ)
    (h : ∀ x : σ → K, eval x P = eval (Pi.single s (x s)) P) :
    P = C (eval (Pi.single s 1) P) * X s ^ d :=
  MvPolynomial.funext fun x ↦ by
    rw [h x, show (Pi.single s (x s) : σ → K) = x s • Pi.single s 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], eval_smul_of_isHomogeneous hP, map_mul,
      map_pow, eval_C, eval_X]
    ring

/-- **Theorem RL for one shared slot.** In the setting of Theorem R (`reg_false_of_order`), with
a slot `s` exactly shared by the source faces, and `Ncl` contained in every subspace closed under
`J_i J_j⁻¹` (targets `Dom`, sources `Sf`): the lowest form `L` of `A` has a factor `D` that is
invariant along `Ncl` and is not a polynomial in `X s`, or `L = c X s ^ a`. -/
theorem rl_one_slot [DecidableEq σ] [IsAlgClosed K] {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a)
    (hL : homogeneousComponent a A ≠ 0) (Dom Sf : Set ι) (hDS : Dom ⊆ Sf)
    (hcross : ∀ i ∈ Sf, ∀ j ∈ Sf,
      aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (honto : ∀ i ∈ Dom, Function.Surjective (act (M i)))
    (huse : ∀ i ∈ Sf, pull (M i) (homogeneousComponent a A) ≠ 0) (s : σ)
    (hshare : ∀ i ∈ Sf, ∀ j ∈ Sf, F i s = F j s) (Ncl : Submodule K (σ → K))
    (hN : ∀ T : Submodule K (σ → K),
      (∀ i ∈ Dom, ∀ j ∈ Sf, ∀ n : τ → K, act (M j) n ∈ T → act (M i) n ∈ T) → Ncl ≤ T) :
    (∃ D : MvPolynomial σ K, D ∣ homogeneousComponent a A ∧ (∀ e ∈ Ncl, shift e D = D) ∧
        ∃ x : σ → K, eval x D ≠ eval (Pi.single s (x s)) D) ∨
      ∃ c : K, homogeneousComponent a A = C c * X s ^ a := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨hI, hII⟩ := hcon
  set L := homogeneousComponent a A with hLdef
  have hLhom : L.IsHomogeneous a := homogeneousComponent_isHomogeneous a A
  have hcas : ∀ k : ℕ, ∃ (N : ℕ) (t : MvPolynomial σ K), t ∈ idealOfVars σ K ^ N ∧
      X s ^ N * B - t * A ∈ idealOfVars σ K ^ (a + (k + N)) := by
    intro k
    induction k with
    | zero => exact ⟨0, 0, by simp, by simpa using hBa⟩
    | succ k ih =>
      obtain ⟨N, t, ht, hrem⟩ := ih
      set H := homogeneousComponent (a + (k + N)) (X s ^ N * B - t * A) with hHdef
      have hHhom : H.IsHomogeneous (a + (k + N)) := homogeneousComponent_isHomogeneous _ _
      have hsub := sub_hc_mem hrem
      by_cases hH0 : H = 0
      · refine ⟨N, t, ht, ?_⟩
        rw [← hHdef, hH0, sub_zero] at hsub
        rwa [show a + (k + 1 + N) = a + (k + N) + 1 by omega]
      have hpair : ∀ i ∈ Sf, ∀ j ∈ Sf, ∃ π : MvPolynomial τ K,
          pull (M i) H * pull (M j) L - pull (M j) H * pull (M i) L =
            pull (M i) L * pull (M j) L * π := fun i hi j hj ↦
        pair_identity (hF0 i) (hF0 j) (hF1 i) (hF1 j) hAa hrem
          (cross_X_pow N (hshare i hi j hj) (hcross i hi j hj)) (huse i hi) (huse j hj)
      obtain ⟨T, hT1, hT2⟩ := exists_polyDiff_submodule H L hL M Dom Sf honto huse
        fun i hi j hj ↦ hpair i (hDS hi) j hj
      obtain ⟨G, H', L', hG, hH', hL', hHe, hLe, hrel, dG, dH', dL', hGh, hH'h, hL'h, hsH,
        hsL⟩ := exists_coprime_homog_factorization hHhom hLhom hH0 hL
      have hinv : ∀ e ∈ Ncl, shift e L' = L' := fun e he ↦ by
        have h1 := hT2 e (hN T hT1 he)
        rw [hHe, hLe] at h1
        exact (transInv_of_polyDiff hrel hL' hL'h (polyDiff_of_mul hG h1)).1
      have hL'L : L' ∣ L := ⟨G, by rw [hLe, mul_comm]⟩
      have hmono := eq_C_mul_X_pow_of_eval hL'h s (hI L' hL'L hinv)
      set c := eval (Pi.single s 1) L' with hc
      have hc0 : c ≠ 0 := fun h0 ↦ hL' (by rw [hmono, h0, map_zero, zero_mul])
      have hcc : (C c : MvPolynomial σ K) * C c⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
      refine ⟨N + dL', X s ^ dL' * t + C c⁻¹ * H', ?_, ?_⟩
      · refine Ideal.add_mem _ ?_ ?_
        · have h1 := Ideal.mul_mem_mul (isHomogeneous_mem_pow (isHomogeneous_X_pow s dL')) ht
          rwa [← pow_add, add_comm dL' N] at h1
        · refine Ideal.mul_mem_left _ _ ?_
          exact Ideal.pow_le_pow_right (by omega) (isHomogeneous_mem_pow hH'h)
      · have hkey : X s ^ (N + dL') * B - (X s ^ dL' * t + C c⁻¹ * H') * A =
            X s ^ dL' * (X s ^ N * B - t * A - H) - C c⁻¹ * H' * (A - L) := by
          have hLx : L = G * (C c * X s ^ dL') := by rw [hLe, ← hmono]
          rw [hLx, hHe, pow_add]
          linear_combination (-(H' * G * X s ^ dL')) * hcc
        rw [hkey]
        refine Ideal.sub_mem _ ?_ ?_
        · have h1 := Ideal.mul_mem_mul (isHomogeneous_mem_pow (isHomogeneous_X_pow s dL')) hsub
          rwa [← pow_add, show dL' + (a + (k + N) + 1) = a + (k + 1 + (N + dL')) by omega] at h1
        · have h1 := Ideal.mul_mem_mul (isHomogeneous_mem_pow hH'h) (sub_hc_mem hAa)
          rw [← pow_add, show dH' + (a + 1) = a + (k + 1 + (N + dL')) by omega] at h1
          rw [mul_assoc]
          exact Ideal.mul_mem_left _ _ h1
  exact rl_end hcop a hAa hBa hL s hII hcas

end IntegrableSystems.BHCC.RegCascade
