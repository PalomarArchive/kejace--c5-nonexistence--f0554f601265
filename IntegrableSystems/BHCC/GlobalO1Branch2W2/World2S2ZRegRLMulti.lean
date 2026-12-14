/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZRegRL

/-!
# Theorem RL for several shared slots, and Lemma U (`World2S2ZRegRLMulti`)

Theorem RL of `docs/conjectures/o1-sing02-close.md`, section 11.2, for a finite set `Sig` of
exactly shared slots, in the setting of `World2S2ZRegRL` (which treats one slot), and Lemma U of
section 11.3 (a unipotent face action excludes the first alternative).

The cascade is run with shifts whose denominators are polynomials in the shared slots, written
without fractions: `C_k` is `G * B - t * A ∈ 𝔪 ^ (a + (k + g))` with `G` homogeneous of degree
`g`, a polynomial in the slots `Sig` (`InSig`), and `t ∈ 𝔪 ^ g`. Because the slots `Sig` are
shared exactly, `G` has the same series on every source face, so the pair `(A, G * B)` satisfies
the cross identities and the closedness step and Lemma D apply to the remainder. Each reduced
denominator `D` that appears is invariant along the closure and satisfies the pair identity with
its numerator; a hypothesis `hU` (Lemma U, or the trivial case `W = span (e*_Sig)`) puts it into
`K[X_Sig]`, and the cascade continues with `G := D * G`.

* `InSig Sig P`: `P` only depends on the slots `Sig`.
* `exists_rl_good_point`: if the lowest form `L` is not in `K[X_Sig]`, a zero `p` of `L` with
  `p s = 1` at which no factor of `L` in `K[X_Sig]` vanishes (Nullstellensatz).
* `rl_end_multi` (**the End**): Krull in the chart of the blow-up at `p`, after inverting the
  denominator modulo `𝔪 ^ k`.
* `rl_multi_false` (**Theorem RL**, several slots, closed form): with `hU`, `L ∈ K[X_Sig]`.
* `inSig_of_unipotent` (**Lemma U**): if `W = span (e*_Sig, λ)` and the source face `2` acts on
  `λ` by `λ ↦ λ + κ e*_l` (`l ∈ Sig`, `κ ≠ 0`) relative to the onto face `0`, then every reduced
  denominator is in `K[X_Sig]` (characteristic zero).
* `not_inSig_of_unusable` (**test CII**): an unusable face whose `Sig`-rows are onto excludes
  `L ∈ K[X_Sig]`.
* `rl_multi_split_false`: the scenario split over three non-onto faces used on the leaf `F3`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.RegCascade

open MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {K : Type*} [Field K]

/-! ### Polynomials in the shared slots -/

section Sig

variable [DecidableEq σ]

/-- The projection onto the slots `Sig`. -/
def projS (Sig : Finset σ) (x : σ → K) : σ → K := fun v ↦ if v ∈ Sig then x v else 0

/-- `P` only depends on the slots `Sig`. -/
def InSig (Sig : Finset σ) (P : MvPolynomial σ K) : Prop :=
  ∀ x : σ → K, eval x P = eval (projS Sig x) P

/-- The substitution `X v ↦ X v` for `v ∈ Sig`, `X v ↦ 0` otherwise. -/
def projSub (Sig : Finset σ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun v ↦ if v ∈ Sig then X v else 0

theorem eval_projSub (Sig : Finset σ) (x : σ → K) (P : MvPolynomial σ K) :
    eval x (projSub Sig P) = eval (projS Sig x) P := by
  rw [projSub, eval_aeval_rc]
  have h : (fun v ↦ eval x (if v ∈ Sig then (X v : MvPolynomial σ K) else 0)) = projS Sig x := by
    funext v
    unfold projS
    split_ifs <;> simp
  rw [h]

theorem projS_projS (Sig : Finset σ) (x : σ → K) : projS Sig (projS Sig x) = projS Sig x := by
  funext v
  unfold projS
  split_ifs <;> rfl

theorem projS_congr {Sig : Finset σ} {x y : σ → K} (h : ∀ v ∈ Sig, x v = y v) :
    projS Sig x = projS Sig y := by
  funext v
  unfold projS
  split_ifs with hv
  · exact h v hv
  · rfl

theorem inSig_mul {Sig : Finset σ} {P Q : MvPolynomial σ K} (hP : InSig Sig P)
    (hQ : InSig Sig Q) : InSig Sig (P * Q) := fun x ↦ by
  rw [map_mul, map_mul, hP x, hQ x]

theorem inSig_one (Sig : Finset σ) : InSig Sig (1 : MvPolynomial σ K) := fun x ↦ by simp

theorem projSub_eq [Infinite K] {Sig : Finset σ} {P : MvPolynomial σ K} (h : InSig Sig P) :
    projSub Sig P = P :=
  MvPolynomial.funext fun x ↦ by rw [eval_projSub, ← h x]

/-- A polynomial in the slots `Sig` has the same image under two substitutions that agree on
`Sig`. -/
theorem aeval_eq_of_inSig [Infinite K] {Sig : Finset σ} {P : MvPolynomial σ K} (hP : InSig Sig P)
    {A : Type*} [CommSemiring A] [Algebra K A] {F₁ F₂ : σ → A} (h : ∀ v ∈ Sig, F₁ v = F₂ v) :
    aeval F₁ P = aeval F₂ P := by
  rw [← projSub_eq hP, projSub, ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval]
  congr 2
  funext v
  split_ifs with hv
  · rw [aeval_X, aeval_X, h v hv]
  · rw [map_zero, map_zero]

/-- A factor of `L` in `K[X_Sig]` does not vanish at `p` if `L` is nonzero at a point that agrees
with `p` on `Sig`. -/
theorem eval_ne_zero_of_inSig_dvd {Sig : Finset σ} {D L : MvPolynomial σ K} (hD : InSig Sig D)
    (hDL : D ∣ L) {p q : σ → K} (hpq : ∀ v ∈ Sig, q v = p v) (hq : eval q L ≠ 0) :
    eval p D ≠ 0 := by
  obtain ⟨R, rfl⟩ := hDL
  intro h0
  apply hq
  rw [map_mul, hD q, projS_congr hpq, ← hD p, h0, zero_mul]

/-- **The good point** of the End. If the homogeneous `L` is not a polynomial in the slots `Sig`,
it has a zero `p` with `p s = 1` (`s ∈ Sig`) and a nonzero value at a point `q` that agrees with
`p` on `Sig`. -/
theorem exists_rl_good_point [IsAlgClosed K] {L : MvPolynomial σ K} {a : ℕ}
    (hL : L.IsHomogeneous a) {Sig : Finset σ} {s : σ} (hs : s ∈ Sig) (hII : ¬ InSig Sig L) :
    ∃ p q : σ → K, p s = 1 ∧ eval p L = 0 ∧ (∀ v ∈ Sig, q v = p v) ∧ eval q L ≠ 0 := by
  classical
  -- a point with `x s ≠ 0` at which `L` is not a function of the shared slots
  obtain ⟨x, hxs, hx⟩ : ∃ x : σ → K, x s ≠ 0 ∧ eval x L ≠ eval (projS Sig x) L := by
    by_contra hall
    push Not at hall
    apply hII
    have h0 : X s * (L - projSub Sig L) = 0 := MvPolynomial.funext fun x ↦ by
      rw [map_mul, map_sub, eval_X, eval_projSub, map_zero]
      by_cases h : x s = 0
      · rw [h, zero_mul]
      · rw [hall x h, sub_self, mul_zero]
    have h1 := (mul_eq_zero.mp h0).resolve_left (X_ne_zero s)
    intro y
    have := congrArg (eval y) h1
    rwa [map_sub, eval_projSub, map_zero, sub_eq_zero] at this
  -- the slice through `x` along the slots outside `Sig`
  set f : MvPolynomial σ K := aeval (fun v ↦ if v ∈ Sig then C (x v) else X v) L with hf
  have hfe : ∀ z : σ → K, eval z f = eval (fun v ↦ if v ∈ Sig then x v else z v) L := by
    intro z
    rw [hf, eval_aeval_rc]
    have h : (fun v ↦ eval z (if v ∈ Sig then C (x v) else (X v : MvPolynomial σ K))) =
        fun v ↦ if v ∈ Sig then x v else z v := by
      funext v
      split_ifs <;> simp
    rw [h]
  obtain ⟨z0, hz0⟩ : ∃ z0 : σ → K, eval z0 f = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨c, hc⟩ := eq_C_of_forall_eval_ne_zero hne
    apply hx
    have h1 := hfe x
    have h2 := hfe 0
    rw [hc, eval_C] at h1 h2
    have e1 : (fun v ↦ if v ∈ Sig then x v else x v) = x := by
      funext v
      split_ifs <;> rfl
    have e2 : (fun v ↦ if v ∈ Sig then x v else (0 : σ → K) v) = projS Sig x := rfl
    rw [e1] at h1
    rw [e2] at h2
    rw [← h1, ← h2]
  set p0 : σ → K := fun v ↦ if v ∈ Sig then x v else z0 v with hp0def
  have hp0 : eval p0 L = 0 := by rw [← hfe z0]; exact hz0
  have hp0s : p0 s = x s := if_pos hs
  obtain ⟨q0, hq0, hq0L⟩ : ∃ q0 : σ → K, (∀ v ∈ Sig, q0 v = p0 v) ∧ eval q0 L ≠ 0 := by
    by_cases hxL : eval x L = 0
    · exact ⟨projS Sig x, fun v hv ↦ by simp [projS, p0, hv], fun h0 ↦ hx (by rw [hxL, h0])⟩
    · exact ⟨x, fun v hv ↦ by simp [p0, hv], hxL⟩
  refine ⟨(x s)⁻¹ • p0, (x s)⁻¹ • q0, ?_, ?_, fun v hv ↦ ?_, ?_⟩
  · rw [Pi.smul_apply, hp0s, smul_eq_mul, inv_mul_cancel₀ hxs]
  · rw [eval_smul_of_isHomogeneous hL, hp0, mul_zero]
  · rw [Pi.smul_apply, Pi.smul_apply, hq0 v hv]
  · rw [eval_smul_of_isHomogeneous hL]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hxs)) hq0L

end Sig

/-! ### The End -/

theorem mem_idealOfVars_of_eval_zero {P : MvPolynomial σ K} (h : eval (0 : σ → K) P = 0) :
    P ∈ idealOfVars σ K := by
  rw [← pow_one (idealOfVars σ K), mem_pow_iff_hc]
  intro m hm
  obtain rfl : m = 0 := by omega
  rw [homogeneousComponent_zero, ← constantCoeff_eq, ← eval_zero, h, map_zero]

section End

variable [DecidableEq σ] [IsAlgClosed K]

/-- **The End of Theorem RL** (several shared slots). If the localized cascade, with
denominators `G` nonzero at the zero `p` of `L` (`p s = 1`), runs to all orders, `False`. -/
theorem rl_end_multi {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a)
    (hL : homogeneousComponent a A ≠ 0) (s : σ) (p : σ → K) (hps : p s = 1)
    (hLp : eval p (homogeneousComponent a A) = 0)
    (hcas : ∀ k : ℕ, ∃ (g : ℕ) (G t : MvPolynomial σ K), G.IsHomogeneous g ∧ eval p G ≠ 0 ∧
      t ∈ idealOfVars σ K ^ g ∧ G * B - t * A ∈ idealOfVars σ K ^ (a + (k + g))) : False := by
  classical
  have hLh : (homogeneousComponent a A).IsHomogeneous a := homogeneousComponent_isHomogeneous a A
  have hp : dehomPt s p 0 = p := by
    funext v
    unfold dehomPt
    by_cases hv : v = s
    · subst hv; simp [hps]
    · simp [hv]
  have hy0 : eval 0 (dehomY s p (homogeneousComponent a A)) = 0 := by
    rw [eval_dehomY, hp, hLp]
  have hXs : (X s : MvPolynomial σ K) ≠ 0 := X_ne_zero s
  obtain ⟨R, hR⟩ : X s ^ (a + 1) ∣ chartY s p (A - homogeneousComponent a A) :=
    chartY_mem_pow s p (sub_hc_mem hAa)
  obtain ⟨At, hAt, hφA⟩ : ∃ At : MvPolynomial σ K,
      At = dehomY s p (homogeneousComponent a A) + X s * R ∧ chartY s p A = X s ^ a * At := by
    refine ⟨_, rfl, ?_⟩
    rw [map_sub, chartY_hom s p hLh] at hR
    linear_combination hR
  obtain ⟨Bt, hφB⟩ : X s ^ a ∣ chartY s p B := chartY_mem_pow s p hBa
  have hAt0 : eval 0 At = 0 := by
    rw [hAt, map_add, map_mul, eval_X, hy0]
    simp
  have hdehom : dehomY s p (homogeneousComponent a A) ≠ 0 := fun h0 ↦ hL (chartY_eq_zero s p (by
    rw [chartY_hom s p hLh, h0, mul_zero]))
  have hXAt : ¬ X s ∣ At := fun hd ↦ hdehom (eq_zero_of_X_dvd_dehomY s p
    ((dvd_add_left (dvd_mul_right (X s) R)).mp (hAt ▸ hd)))
  -- the cascade in the chart, with the denominator inverted modulo `𝔪 ^ k`
  have hcas' : ∀ k : ℕ, ∃ t' : MvPolynomial σ K, Bt - t' * At ∈ idealOfVars σ K ^ k := by
    intro k
    obtain ⟨g, G, t, hG, hGp, ht, hrem⟩ := hcas k
    obtain ⟨tt, htt⟩ := chartY_mem_pow s p ht
    obtain ⟨q, hq⟩ := chartY_mem_pow s p hrem
    set dG := dehomY s p G with hdG
    have hdG0 : eval 0 dG ≠ 0 := by rw [hdG, eval_dehomY, hp]; exact hGp
    have hφrem : chartY s p (G * B - t * A) = X s ^ (g + a) * (dG * Bt - tt * At) := by
      rw [map_sub, map_mul, map_mul, chartY_hom s p hG, hφB, htt, hφA]
      ring
    rw [hφrem] at hq
    have hq' : dG * Bt - tt * At = X s ^ k * q := by
      apply mul_left_cancel₀ (pow_ne_zero (g + a) hXs)
      rw [hq]
      ring
    set c := eval 0 dG with hc
    set n : MvPolynomial σ K := 1 - C c⁻¹ * dG with hn
    have hn0 : n ∈ idealOfVars σ K := mem_idealOfVars_of_eval_zero (by
      rw [hn, map_sub, map_one, map_mul, eval_C, ← hc, inv_mul_cancel₀ hdG0, sub_self])
    set u : MvPolynomial σ K := C c⁻¹ * ∑ i ∈ Finset.range k, n ^ i with hu
    have hud : u * dG = 1 - n ^ k := by
      have hg := geom_sum_mul n k
      have h1 : C c⁻¹ * dG = 1 - n := by rw [hn]; ring
      calc u * dG = (∑ i ∈ Finset.range k, n ^ i) * (C c⁻¹ * dG) := by rw [hu]; ring
        _ = (∑ i ∈ Finset.range k, n ^ i) * (1 - n) := by rw [h1]
        _ = 1 - n ^ k := by linear_combination -hg
    refine ⟨u * tt, ?_⟩
    have hkey : Bt - u * tt * At = u * (X s ^ k * q) + n ^ k * Bt := by
      linear_combination u * hq' - Bt * hud
    rw [hkey]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
      (isHomogeneous_mem_pow (isHomogeneous_X_pow s k)))) (Ideal.mul_mem_right _ _
      (Ideal.pow_mem_pow hn0 k))
  obtain ⟨r, hr, hdvd⟩ := exists_dvd_of_cascade hcas'
  obtain ⟨M, u', hu'⟩ := chartY_exists_preimage s p (r - 1)
  obtain ⟨w, hw⟩ := hdvd
  obtain ⟨M2, w', hw'⟩ := chartY_exists_preimage s p (X s ^ M * w)
  have hφeq : chartY s p (A * w') = chartY s p (X s ^ M2 * u' * B) := by
    rw [map_mul, map_mul, map_mul, map_pow, chartY_X_s, hφA, hw', hu', hφB]
    linear_combination (-(X s ^ (M2 + M + a) : MvPolynomial σ K)) * hw
  have hAdvd : A ∣ X s ^ M2 * u' :=
    hcop.dvd_of_dvd_mul_right ⟨w', (chartY_injective s p hφeq).symm⟩
  have hAtdvd : At ∣ X s ^ (M2 + M) * (r - 1) := by
    have h1 := map_dvd (chartY s p) hAdvd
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

/-! ### Theorem RL for several shared slots -/

/-- **Theorem RL for several shared slots** (closed form). In the setting of Theorem R
(`reg_false_of_order`), with slots `Sig` (containing `s`) exactly shared by the source faces and
`Ncl` contained in every subspace closed under `J_i J_j⁻¹` (targets `Dom`, sources `Sf`): if every
reduced denominator of the cascade (a homogeneous factor `D` of `L`, coprime to its numerator
`H'`, invariant along `Ncl`, with the pair identities) is a polynomial in the slots `Sig` (`hU`),
then the lowest form `L` of `A` is a polynomial in the slots `Sig`. Stated as: `L ∉ K[X_Sig]`
is contradictory. -/
theorem rl_multi_false [DecidableEq σ] [IsAlgClosed K] {ι : Type*} (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    {A B : MvPolynomial σ K} (hcop : IsRelPrime A B) (a : ℕ)
    (hAa : A ∈ idealOfVars σ K ^ a) (hBa : B ∈ idealOfVars σ K ^ a)
    (hL : homogeneousComponent a A ≠ 0) (Dom Sf : Set ι) (hDS : Dom ⊆ Sf)
    (hcross : ∀ i ∈ Sf, ∀ j ∈ Sf,
      aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (honto : ∀ i ∈ Dom, Function.Surjective (act (M i)))
    (huse : ∀ i ∈ Sf, pull (M i) (homogeneousComponent a A) ≠ 0) (Sig : Finset σ) {s : σ}
    (hs : s ∈ Sig) (hshare : ∀ i ∈ Sf, ∀ j ∈ Sf, ∀ v ∈ Sig, F i v = F j v)
    (Ncl : Submodule K (σ → K))
    (hN : ∀ T : Submodule K (σ → K),
      (∀ i ∈ Dom, ∀ j ∈ Sf, ∀ n : τ → K, act (M j) n ∈ T → act (M i) n ∈ T) → Ncl ≤ T)
    (hU : ∀ (D H' : MvPolynomial σ K) (d : ℕ), D ≠ 0 → D.IsHomogeneous d → IsRelPrime H' D →
      D ∣ homogeneousComponent a A → (∀ e ∈ Ncl, shift e D = D) →
      (∀ i ∈ Sf, ∀ j ∈ Sf, ∃ π : MvPolynomial τ K,
        pull (M i) H' * pull (M j) D - pull (M j) H' * pull (M i) D =
          pull (M i) D * pull (M j) D * π) → InSig Sig D)
    (hII : ¬ InSig Sig (homogeneousComponent a A)) : False := by
  classical
  set L := homogeneousComponent a A with hLdef
  have hLhom : L.IsHomogeneous a := homogeneousComponent_isHomogeneous a A
  obtain ⟨p, q, hps, hLp, hpq, hqL⟩ := exists_rl_good_point hLhom hs hII
  have hcas : ∀ k : ℕ, ∃ (g : ℕ) (G t : MvPolynomial σ K), G.IsHomogeneous g ∧ InSig Sig G ∧
      eval p G ≠ 0 ∧ t ∈ idealOfVars σ K ^ g ∧
      G * B - t * A ∈ idealOfVars σ K ^ (a + (k + g)) := by
    intro k
    induction k with
    | zero => exact ⟨0, 1, 0, isHomogeneous_one _ _, inSig_one Sig, by simp, by simp,
        by simpa using hBa⟩
    | succ k ih =>
      obtain ⟨g, G, t, hGh, hGS, hGp, ht, hrem⟩ := ih
      set H := homogeneousComponent (a + (k + g)) (G * B - t * A) with hHdef
      have hHhom : H.IsHomogeneous (a + (k + g)) := homogeneousComponent_isHomogeneous _ _
      have hsub := sub_hc_mem hrem
      by_cases hH0 : H = 0
      · refine ⟨g, G, t, hGh, hGS, hGp, ht, ?_⟩
        rw [← hHdef, hH0, sub_zero] at hsub
        rwa [show a + (k + 1 + g) = a + (k + g) + 1 by omega]
      have hcrossG : ∀ i ∈ Sf, ∀ j ∈ Sf,
          aeval (F i) (G * B) * aeval (F j) A = aeval (F j) (G * B) * aeval (F i) A := by
        intro i hi j hj
        have hG := aeval_eq_of_inSig hGS (hshare i hi j hj)
        simp only [map_mul, hG]
        linear_combination aeval (F j) G * hcross i hi j hj
      have hpair : ∀ i ∈ Sf, ∀ j ∈ Sf, ∃ π : MvPolynomial τ K,
          pull (M i) H * pull (M j) L - pull (M j) H * pull (M i) L =
            pull (M i) L * pull (M j) L * π := fun i hi j hj ↦
        pair_identity (hF0 i) (hF0 j) (hF1 i) (hF1 j) hAa hrem (hcrossG i hi j hj) (huse i hi)
          (huse j hj)
      obtain ⟨T, hT1, hT2⟩ := exists_polyDiff_submodule H L hL M Dom Sf honto huse
        fun i hi j hj ↦ hpair i (hDS hi) j hj
      obtain ⟨G0, H', D, hG0, hH', hD, hHe, hLe, hrel, dG0, dH', dD, hG0h, hH'h, hDh, hsH,
        hsL⟩ := exists_coprime_homog_factorization hHhom hLhom hH0 hL
      have hinv : ∀ e ∈ Ncl, shift e D = D := fun e he ↦ by
        have h1 := hT2 e (hN T hT1 he)
        rw [hHe, hLe] at h1
        exact (transInv_of_polyDiff hrel hD hDh (polyDiff_of_mul hG0 h1)).1
      have hDL : D ∣ L := ⟨G0, by rw [hLe, mul_comm]⟩
      have hpair' : ∀ i ∈ Sf, ∀ j ∈ Sf, ∃ π : MvPolynomial τ K,
          pull (M i) H' * pull (M j) D - pull (M j) H' * pull (M i) D =
            pull (M i) D * pull (M j) D * π := by
        intro i hi j hj
        obtain ⟨π, hπ⟩ := hpair i hi j hj
        refine ⟨π, ?_⟩
        have hne : pull (M i) G0 * pull (M j) G0 ≠ 0 := by
          refine mul_ne_zero (fun h0 ↦ huse i hi ?_) (fun h0 ↦ huse j hj ?_)
          · rw [hLe, map_mul, h0, zero_mul]
          · rw [hLe, map_mul, h0, zero_mul]
        apply mul_left_cancel₀ hne
        rw [hHe, hLe] at hπ
        simp only [map_mul] at hπ
        linear_combination hπ
      have hDS := hU D H' dD hD hDh hrel hDL hinv hpair'
      have hDp : eval p D ≠ 0 := eval_ne_zero_of_inSig_dvd hDS hDL hpq hqL
      refine ⟨dD + g, D * G, D * t + H', hDh.mul hGh, inSig_mul hDS hGS, ?_, ?_, ?_⟩
      · rw [map_mul]
        exact mul_ne_zero hDp hGp
      · refine Ideal.add_mem _ ?_ ?_
        · have h1 := Ideal.mul_mem_mul (isHomogeneous_mem_pow hDh) ht
          rwa [← pow_add] at h1
        · exact Ideal.pow_le_pow_right (by omega) (isHomogeneous_mem_pow hH'h)
      · have hkey : D * G * B - (D * t + H') * A = D * (G * B - t * A - H) - H' * (A - L) := by
          rw [hHe, hLe]
          ring
        rw [hkey]
        refine Ideal.sub_mem _ ?_ ?_
        · have h1 := Ideal.mul_mem_mul (isHomogeneous_mem_pow hDh) hsub
          rwa [← pow_add, show dD + (a + (k + g) + 1) = a + (k + 1 + (dD + g)) by omega] at h1
        · have h1 := Ideal.mul_mem_mul (isHomogeneous_mem_pow hH'h) (sub_hc_mem hAa)
          rwa [← pow_add, show dH' + (a + 1) = a + (k + 1 + (dD + g)) by omega] at h1
  exact rl_end_multi hcop a hAa hBa hL s p hps hLp fun k ↦
    let ⟨g, G, t, h1, _, h3, h4, h5⟩ := hcas k
    ⟨g, G, t, h1, h3, h4, h5⟩

/-! ### The closure `span (e*_Sig, λ)` and Lemma U -/

/-- The common kernel of the slots `Sig` and the form `λ` (`λ = 0`: of the slots alone). -/
def sigLamSub (Sig : Finset σ) (lam : σ → K) : Submodule K (σ → K) where
  carrier := {e | (∀ u ∈ Sig, e u = 0) ∧ ∑ v, lam v * e v = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
  add_mem' := fun {x y} hx hy ↦ ⟨fun u hu ↦ by simp [hx.1 u hu, hy.1 u hu], by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx.2, hy.2, add_zero]⟩
  smul_mem' := fun c x hx ↦ ⟨fun u hu ↦ by simp [hx.1 u hu], by
    have h1 : ∑ v, lam v * (c • x) v = c * ∑ v, lam v * x v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, hx.2, mul_zero]⟩

theorem mem_sigLamSub {Sig : Finset σ} {lam e : σ → K} :
    e ∈ sigLamSub Sig lam ↔ (∀ u ∈ Sig, e u = 0) ∧ ∑ v, lam v * e v = 0 := Iff.rfl

/-- A polynomial invariant along a subspace takes the same value at points that differ by an
element of it. -/
theorem eval_eq_of_sub_mem {S : Submodule K (σ → K)} {D : MvPolynomial σ K}
    (hinv : ∀ e ∈ S, shift e D = D) {x y : σ → K} (h : x - y ∈ S) : eval x D = eval y D := by
  have h1 := congrArg (eval y) (hinv _ h)
  rwa [eval_shift, add_sub_cancel] at h1

section LemmaU

variable [DecidableEq σ]

/-- The trivial case `W = span (e*_Sig)`: a polynomial invariant along the common kernel of the
slots `Sig` is a polynomial in these slots. -/
theorem inSig_of_inv_sigSub {Sig : Finset σ} {D : MvPolynomial σ K}
    (hinv : ∀ e ∈ sigLamSub Sig 0, shift e D = D) : InSig Sig D := fun x ↦
  eval_eq_of_sub_mem hinv ⟨fun u hu ↦ by simp [projS, hu], by simp⟩

/-- **Test CII.** If `L ∘ J_b = 0` and the `Sig`-rows of `J_b` are onto `K ^ Sig`, then `L` is
not a nonzero polynomial in the slots `Sig`. -/
theorem not_inSig_of_unusable [Infinite K] {Sig : Finset σ} {L : MvPolynomial σ K} (hL : L ≠ 0)
    {Mb : σ → τ → K} (hb : pull Mb L = 0)
    (hc : ∀ y : σ → K, ∃ n : τ → K, ∀ u ∈ Sig, act Mb n u = y u) : ¬ InSig Sig L := by
  intro hS
  apply hL
  refine MvPolynomial.funext fun y ↦ ?_
  obtain ⟨n, hn⟩ := hc y
  rw [hS y, ← projS_congr hn, ← hS, ← eval_pull, hb, map_zero, map_zero]

/-- The representative `projS x + (λ x / λ_v0) e_v0` of `x` modulo `sigLamSub Sig λ`. -/
theorem sub_rep_mem {Sig : Finset σ} {lam : σ → K} (hlamS : ∀ u ∈ Sig, lam u = 0) {v0 : σ}
    (hv0 : lam v0 ≠ 0) (x y : σ → K) (t : K) (hxy : ∀ u ∈ Sig, x u = y u)
    (ht : ∑ v, lam v * x v = t * lam v0) :
    x - (projS Sig y + t • Pi.single v0 1) ∈ sigLamSub Sig lam := by
  have hv0S : v0 ∉ Sig := fun h ↦ hv0 (hlamS v0 h)
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have huv : u ≠ v0 := fun h ↦ hv0S (h ▸ hu)
    simp [projS, hu, hxy u hu, Pi.single_apply, huv]
  · have h1 : ∑ v, lam v * projS Sig y v = 0 := Finset.sum_eq_zero fun v _ ↦ by
      unfold projS
      split_ifs with hv
      · rw [hlamS v hv, zero_mul]
      · rw [mul_zero]
    have h2 : ∑ v, lam v * (t • (Pi.single v0 1 : σ → K)) v = t * lam v0 := by
      rw [Finset.sum_eq_single v0]
      · simp; ring
      · intro v _ hv; simp [Pi.single_apply, hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, h1, h2, ht, zero_add, sub_self]

/-- A one-variable polynomial with `g (t + h) = c g (t)` for a nonzero `h` is constant
(characteristic zero). -/
theorem poly_eval_eq_of_comp [CharZero K] [Infinite K] {g : Polynomial K} {h c : K} (hh : h ≠ 0)
    (hg : g.comp (Polynomial.X + Polynomial.C h) = Polynomial.C c * g) (t : K) :
    g.eval t = g.eval 0 := by
  by_cases hg0 : g = 0
  · rw [hg0]; simp
  have hc : c = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff hg
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C] at h1
    have h2 : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    have h3 : g.leadingCoeff * (c - 1) = 0 := by linear_combination -h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h2)
  subst hc
  have hstep : ∀ t : K, g.eval (t + h) = g.eval t := fun t ↦ by
    have := congrArg (Polynomial.eval t) hg
    simpa using this
  have hn : ∀ n : ℕ, g.eval ((n : K) * h) = g.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hstep, ih]
  have hz : g - Polynomial.C (g.eval 0) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : K) * h) ?_ fun n ↦ ?_
    · intro m n hmn
      exact Nat.cast_injective (mul_right_cancel₀ hh hmn)
    · simp [Polynomial.IsRoot, hn n]
  have := congrArg (Polynomial.eval t) hz
  simpa [sub_eq_zero] using this

/-- **Lemma U** (unipotent face action). Let `Sig` be a set of slots, `λ` a form with zero
`Sig` part and `λ_v0 ≠ 0`, and `J_0 = act M0` onto. Suppose the face `J_2 = act M2` has the same
`Sig`-rows as `J_0` and `λ ∘ J_2 = λ ∘ J_0 + κ e*_l ∘ J_0` with `l ∈ Sig`, `κ ≠ 0`. Then a
homogeneous `D`, invariant along `sigLamSub Sig λ`, coprime to `H'` and with the pair identity
of `H' / D` for the faces `0, 2`, is a polynomial in the slots `Sig`. -/
theorem inSig_of_unipotent [CharZero K] [Infinite K] {Sig : Finset σ} {lam : σ → K}
    (hlamS : ∀ u ∈ Sig, lam u = 0) {v0 : σ} (hv0 : lam v0 ≠ 0) {l : σ} (hl : l ∈ Sig) {κ : K}
    (hκ : κ ≠ 0) {M0 M2 : σ → τ → K} (h0 : Function.Surjective (act M0))
    (hsh : ∀ (n : τ → K), ∀ u ∈ Sig, act M2 n u = act M0 n u)
    (hun : ∀ n : τ → K, ∑ v, lam v * act M2 n v = ∑ v, lam v * act M0 n v + κ * act M0 n l)
    {D H' : MvPolynomial σ K} {d : ℕ} (hD : D ≠ 0) (hDh : D.IsHomogeneous d)
    (hrel : IsRelPrime H' D) (hinv : ∀ e ∈ sigLamSub Sig lam, shift e D = D)
    (hpair : ∃ π : MvPolynomial τ K,
      pull M0 H' * pull M2 D - pull M2 H' * pull M0 D = pull M0 D * pull M2 D * π) :
    InSig Sig D := by
  classical
  have hv0S : v0 ∉ Sig := fun h ↦ hv0 (hlamS v0 h)
  have hlv0 : l ≠ v0 := fun h ↦ hv0S (h ▸ hl)
  obtain ⟨N, hN⟩ := exists_rightInv M0 h0
  -- `T x = J_2 N x`: identity on `Sig`, `λ ↦ λ + κ e*_l`
  set T : (σ → K) → (σ → K) := fun x ↦ act M2 (act N x) with hT
  have hTS : ∀ x, ∀ u ∈ Sig, T x u = x u := fun x u hu ↦ by
    rw [hT]
    dsimp only
    rw [hsh _ u hu, hN]
  have hTl : ∀ x, ∑ v, lam v * T x v = ∑ v, lam v * x v + κ * x l := fun x ↦ by
    rw [hT]
    dsimp only
    rw [hun, hN]
  -- `D ∘ T = c D`
  set D2 := pull N (pull M2 D) with hD2
  have hD2e : ∀ x, eval x D2 = eval (T x) D := fun x ↦ by rw [hD2, eval_pull, eval_pull]
  obtain ⟨π, hπ⟩ := hpair
  have hπ' := congrArg (pull N) hπ
  simp only [map_sub, map_mul, pull_pull_rightInv hN] at hπ'
  have hdvd : D ∣ D2 := hrel.symm.dvd_of_dvd_mul_left
    ⟨pull N (pull M2 H') + D2 * pull N π, by rw [← hD2] at hπ'; linear_combination hπ'⟩
  obtain ⟨qq, hqq⟩ := hdvd
  obtain ⟨c, hc⟩ : ∃ c : K, qq = C c := by
    by_cases hD20 : D2 = 0
    · refine ⟨0, ?_⟩
      rw [hD20] at hqq
      rw [map_zero]
      exact ((mul_eq_zero.mp hqq.symm).resolve_left hD)
    · have hq0 : qq ≠ 0 := fun h0 ↦ hD20 (by rw [hqq, h0, mul_zero])
      have hD2h : D2.IsHomogeneous d := by
        have h1 : (pull M2 D).IsHomogeneous d := by
          have h := hDh.aeval (g := fun v ↦ linForm (M2 v)) fun v ↦ linForm_isHomogeneous _
          rw [one_mul] at h
          exact h
        have h2 := h1.aeval (g := fun v ↦ linForm (N v)) fun v ↦ linForm_isHomogeneous _
        rw [one_mul] at h2
        rw [hD2]
        exact h2
      rw [hqq] at hD2h
      obtain ⟨dD', dq, hsum, hDh', hqh⟩ := isHomogeneous_of_mul hD hq0 hD2h
      have : dD' = d := hDh'.inj_right hDh hD
      exact eq_C_of_isHomogeneous_zero (by rwa [show dq = 0 by omega] at hqh)
  have hTc : ∀ x, eval (T x) D = c * eval x D := fun x ↦ by
    rw [← hD2e, hqq, hc, map_mul, eval_C, mul_comm]
  -- along the line `projS y + t e_v0`
  have hline : ∀ y : σ → K, y l ≠ 0 → eval y D = eval (projS Sig y) D := by
    intro y hyl
    set h := κ * y l / lam v0 with hh
    have hh0 : h ≠ 0 := div_ne_zero (mul_ne_zero hκ hyl) hv0
    set gp : Polynomial K := aeval (fun v ↦ Polynomial.C (projS Sig y v) +
      if v = v0 then Polynomial.X else 0) D with hgp
    have hgpe : ∀ t, gp.eval t = eval (projS Sig y + t • Pi.single v0 1) D := fun t ↦ by
      rw [hgp, eval_aeval_poly]
      have h' : (fun v ↦ Polynomial.eval t (Polynomial.C (projS Sig y v) +
          if v = v0 then Polynomial.X else 0)) = projS Sig y + t • Pi.single v0 1 := by
        funext v
        by_cases hv : v = v0
        · subst hv; simp
        · simp [hv, Pi.single_apply]
      rw [h']
    have hcomp : gp.comp (Polynomial.X + Polynomial.C h) = Polynomial.C c * gp := by
      refine Polynomial.funext fun t ↦ ?_
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, hgpe, hgpe, ← hTc]
      symm
      refine eval_eq_of_sub_mem hinv (sub_rep_mem hlamS hv0 _ _ _ ?_ ?_)
      · intro u hu
        have hu0 : u ≠ v0 := fun h' ↦ hv0S (h' ▸ hu)
        rw [hTS _ u hu]
        simp [projS, hu, Pi.single_apply, hu0]
      · rw [hTl]
        have e1 : (projS Sig y + t • (Pi.single v0 1 : σ → K)) l = y l := by
          simp [projS, hl, Pi.single_apply, hlv0]
        have e2 : ∑ v, lam v * (projS Sig y + t • (Pi.single v0 1 : σ → K)) v = t * lam v0 := by
          have h1 : ∑ v, lam v * projS Sig y v = 0 := Finset.sum_eq_zero fun v _ ↦ by
            unfold projS
            split_ifs with hv
            · rw [hlamS v hv, zero_mul]
            · rw [mul_zero]
          have h2 : ∑ v, lam v * (t • (Pi.single v0 1 : σ → K)) v = t * lam v0 := by
            rw [Finset.sum_eq_single v0]
            · simp; ring
            · intro v _ hv; simp [Pi.single_apply, hv]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, zero_add]
        rw [e1, e2, hh]
        field_simp
    have hrep : eval y D = gp.eval ((∑ v, lam v * y v) / lam v0) := by
      rw [hgpe]
      refine eval_eq_of_sub_mem hinv (sub_rep_mem hlamS hv0 _ _ _ (fun _ _ ↦ rfl) ?_)
      rw [div_mul_cancel₀ _ hv0]
    have hzero : eval (projS Sig y) D = gp.eval 0 := by
      rw [hgpe, zero_smul, add_zero]
    rw [hrep, hzero, poly_eval_eq_of_comp hh0 hcomp]
  -- density in the slot `l`
  have hpoly : X l * (D - projSub Sig D) = 0 := MvPolynomial.funext fun y ↦ by
    rw [map_mul, map_sub, eval_X, eval_projSub, map_zero]
    by_cases hy : y l = 0
    · rw [hy, zero_mul]
    · rw [hline y hy, sub_self, mul_zero]
  have h1 := (mul_eq_zero.mp hpoly).resolve_left (X_ne_zero l)
  intro y
  have := congrArg (eval y) h1
  rwa [map_sub, eval_projSub, map_zero, sub_eq_zero] at this

end LemmaU

end IntegrableSystems.BHCC.RegCascade
