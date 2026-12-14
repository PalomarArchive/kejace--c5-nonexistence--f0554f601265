module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1GoodCore

/-!
# World II, stratum `(1,1)`, lane L4t: the curve of the first elimination step (pole shape)

In the first step of the certificate of Lemma 13.2 (`docs/conjectures/o1-branch2-world2.md`, §13.5)
for the pair `(1,2)`, three coordinates of upper face `1` (`e13`, `e134`, `θ₀`) cannot be moved
one at a time by translations of the data. The coordinate `θ₀` is moved along the curve of data
on which `θ₁` is constant: the shared `N`-datum `z = e34` moves, and the shared `s`-datum `σ = e3`
is solved so that `θ₁` stays fixed. Along this curve
`θ₀ = A + β (d + n) − c' (d + n)² / (c' n² / (a + β n) − β' d)`
(`n = N₁`, `d = N₀ − N₁`, `a = φ' η_{q¹} − θ₁`), which takes infinitely many values when
`a d ≠ 0` and `a c' β' + d (β β' + c')² ≠ 0` (`curveR2_spec`).

Kernel-checked.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.PoleJetGood

open MvPolynomial Function

section Curve

variable {K : Type*} [Field K] (V : PJV) (P : R2Par K)

/-- All five data read by `θ_i` lie outside `W`. -/
def avoid (i : Fin 5) (W : Finset V5) : Prop :=
  lo i V.q ∉ W ∧ lo i V.v1 ∉ W ∧ lo i V.v2 ∉ W ∧ bot5 ∉ W ∧ lo i V.s ∉ W

instance (i : Fin 5) (W : Finset V5) : Decidable (avoid V i W) := by
  unfold avoid; infer_instance

/-- `θ_i` and `θ_{i'}` read the same data. -/
def featSame (i i' : Fin 5) : Prop :=
  lo i V.q = lo i' V.q ∧ lo i V.v1 = lo i' V.v1 ∧ lo i V.v2 = lo i' V.v2 ∧ lo i V.s = lo i' V.s

instance (i i' : Fin 5) : Decidable (featSame V i i') := by
  unfold featSame; infer_instance

theorem th2_eq_of_featSame {i i' : Fin 5} (h : featSame V i i') (η : V5 → K) :
    th2 V P i η = th2 V P i' η := by
  obtain ⟨hq, h1, h2, hs⟩ := h
  simp only [th2, den2, ee2, nn2, hq, h1, h2, hs]

theorem den2_eq_of_featSame {i i' : Fin 5} (h : featSame V i i') (η : V5 → K) :
    den2 V P i η = den2 V P i' η := by
  obtain ⟨hq, h1, h2, hs⟩ := h
  simp only [den2, ee2, nn2, h1, h2, hs]

theorem den2_eq_of_agree {i : Fin 5} {W : Finset V5} (h : avoid V i W) {η η' : V5 → K}
    (hag : ∀ a, a ∉ W → η' a = η a) : den2 V P i η' = den2 V P i η := by
  obtain ⟨-, h1, h2, hb, hs⟩ := h
  simp only [den2, ee2, nn2, hag _ h1, hag _ h2, hag _ hb, hag _ hs]

theorem th2_eq_of_agree {i : Fin 5} {W : Finset V5} (h : avoid V i W) {η η' : V5 → K}
    (hag : ∀ a, a ∉ W → η' a = η a) : th2 V P i η' = th2 V P i η := by
  have hd := den2_eq_of_agree V P h hag
  obtain ⟨hq, h1, h2, -, -⟩ := h
  simp only [th2, hd, nn2, hag _ hq, hag _ h1, hag _ h2]

/-- Coordinate `v` of upper face `j` is kept by a change of the data in `W` that keeps `θ_{ib}`. -/
def slotCurve (j : Fin 5) (W : Finset V5) (ib : Fin 5) (v : V4) : Prop :=
  if v = top4 then True else if Cube.weight v = 3 then
    avoid V (j.succAbove (lagIdx v)) W ∨ featSame V (j.succAbove (lagIdx v)) ib
  else up j v ∉ W

instance (j : Fin 5) (W : Finset V5) (ib : Fin 5) (v : V4) : Decidable (slotCurve V j W ib v) := by
  unfold slotCurve; infer_instance

theorem phi2_eq_of_slotCurve {j : Fin 5} {W : Finset V5} {ib : Fin 5} {v : V4}
    (h : slotCurve V j W ib v) {η η' : V5 → K} (hag : ∀ a, a ∉ W → η' a = η a)
    (hib : th2 V P ib η' = th2 V P ib η) : phi2 V P j η' v = phi2 V P j η v := by
  unfold slotCurve at h
  unfold phi2 mt
  split_ifs at h ⊢ with h1 h2
  · rfl
  · rcases h with h | h
    · exact th2_eq_of_agree V P h hag
    · rw [th2_eq_of_featSame V P h, th2_eq_of_featSame V P h, hib]
  · exact hag _ h

/-- **Clearing a common denominator along a rational path.** -/
theorem exists_cleared_poly {ι : Type*} (g : MvPolynomial ι K) (Pa : ι → Polynomial K)
    (D : Polynomial K) : ∃ (m : ℕ) (H : Polynomial K), ∀ n : K, D.eval n ≠ 0 →
      H.eval n = D.eval n ^ m * eval (fun a ↦ (Pa a).eval n / D.eval n) g := by
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨0, Polynomial.C c, fun n _ ↦ by simp⟩
  | add p q ihp ihq =>
    obtain ⟨m₁, H₁, h₁⟩ := ihp
    obtain ⟨m₂, H₂, h₂⟩ := ihq
    refine ⟨m₁ + m₂, H₁ * D ^ m₂ + H₂ * D ^ m₁, fun n hn ↦ ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_pow, h₁ n hn, h₂ n hn, map_add]
    ring
  | mul_X p s ih =>
    obtain ⟨m, H, hH⟩ := ih
    refine ⟨m + 1, H * Pa s, fun n hn ↦ ?_⟩
    rw [Polynomial.eval_mul, hH n hn, map_mul, eval_X, pow_succ]
    field_simp

/-- `a = φ' η_{q^{ib}} − θ_{ib}(η)`. -/
def curveA (ib : Fin 5) (η : V5 → K) : K := P.phi * η (lo ib V.q) - th2 V P ib η

/-- The curve: move `z = lo ib v₂` to `η_{x_b} − n` and solve `σ = lo ib s` so that `θ_{ib}` is
constant. -/
def curveR2 (ib : Fin 5) (η : V5 → K) (n : K) : V5 → K :=
  update (update η (lo ib V.v2) (η (lo ib V.v1) - n)) (lo ib V.s)
    ((η bot5 - P.beta' * n - P.c * n ^ 2 / (curveA V P ib η + P.beta * n)) / P.psi)

theorem curveR2_v2 {ib : Fin 5} (hzs : lo ib V.v2 ≠ lo ib V.s) (η : V5 → K) (n : K) :
    curveR2 V P ib η n (lo ib V.v2) = η (lo ib V.v1) - n := by
  rw [curveR2, update_of_ne hzs, update_self]

theorem curveR2_s (ib : Fin 5) (η : V5 → K) (n : K) :
    curveR2 V P ib η n (lo ib V.s) =
      (η bot5 - P.beta' * n - P.c * n ^ 2 / (curveA V P ib η + P.beta * n)) / P.psi := by
  rw [curveR2, update_self]

theorem curveR2_ne {ib : Fin 5} (η : V5 → K) (n : K) {w : V5} (h1 : w ≠ lo ib V.v2)
    (h2 : w ≠ lo ib V.s) : curveR2 V P ib η n w = η w := by
  rw [curveR2, update_of_ne h2, update_of_ne h1]

theorem curveR2_of_not_mem (ib : Fin 5) (η : V5 → K) (n : K) {w : V5}
    (hw : w ∉ ({lo ib V.v2, lo ib V.s} : Finset V5)) : curveR2 V P ib η n w = η w := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact curveR2_ne V P η n hw.1 hw.2

/-- **The curve of the first elimination step.** Along `curveR2` the coefficient `θ_{ib}` is
constant, all lower solves stay defined, `g` stays nonzero, and `θ_{ia}` takes infinitely many
values. -/
theorem curveR2_spec [Infinite K] [CharZero K] (hc : P.c ≠ 0) (hψ : P.psi ≠ 0) {ia ib : Fin 5}
    (hz : lo ia V.v2 = lo ib V.v2) (hs : lo ia V.s = lo ib V.s)
    (hzs : lo ib V.v2 ≠ lo ib V.s) (hb1 : lo ib V.v1 ≠ lo ib V.v2)
    (hb1' : lo ib V.v1 ≠ lo ib V.s) (hbq : lo ib V.q ≠ lo ib V.v2)
    (hbq' : lo ib V.q ≠ lo ib V.s) (hbot : bot5 ≠ lo ib V.v2) (hbot' : bot5 ≠ lo ib V.s)
    (ha1 : lo ia V.v1 ≠ lo ib V.v2) (ha1' : lo ia V.v1 ≠ lo ib V.s)
    (haq : lo ia V.q ≠ lo ib V.v2) (haq' : lo ia V.q ≠ lo ib V.s)
    (g : MvPolynomial V5 K) (η : V5 → K) (hgη : eval η g ≠ 0) (hden : ∀ i, den2 V P i η ≠ 0)
    (hN : nn2 V ib η ≠ 0) (hd : η (lo ia V.v1) - η (lo ib V.v1) ≠ 0)
    (ha : curveA V P ib η ≠ 0)
    (hG : curveA V P ib η * P.c * P.beta' +
      (η (lo ia V.v1) - η (lo ib V.v1)) * (P.beta * P.beta' + P.c) ^ 2 ≠ 0) :
    ∃ T : Set K, (∀ n ∈ T, (∀ i, (avoid V i {lo ib V.v2, lo ib V.s} ∨ featSame V i ib ∨
        featSame V i ia) → den2 V P i (curveR2 V P ib η n) ≠ 0) ∧
        eval (curveR2 V P ib η n) g ≠ 0 ∧
        th2 V P ib (curveR2 V P ib η n) = th2 V P ib η) ∧
      ((fun n ↦ th2 V P ia (curveR2 V P ib η n)) '' T).Infinite := by
  classical
  obtain ⟨a, haeq⟩ : ∃ a, curveA V P ib η = a := ⟨_, rfl⟩
  obtain ⟨d, hdeq⟩ : ∃ d, η (lo ia V.v1) - η (lo ib V.v1) = d := ⟨_, rfl⟩
  rw [haeq] at ha hG
  rw [hdeq] at hd hG
  have hag : ∀ n w, w ∉ ({lo ib V.v2, lo ib V.s} : Finset V5) → curveR2 V P ib η n w = η w :=
    fun n w hw ↦ curveR2_of_not_mem V P ib η n hw
  -- values along the curve
  have hNb : ∀ n, nn2 V ib (curveR2 V P ib η n) = n := fun n ↦ by
    rw [nn2, curveR2_ne V P η n hb1 hb1', curveR2_v2 V P hzs]; ring
  have hNa : ∀ n, nn2 V ia (curveR2 V P ib η n) = d + n := fun n ↦ by
    rw [nn2, curveR2_ne V P η n ha1 ha1', hz, curveR2_v2 V P hzs, ← hdeq]; ring
  have hEb : ∀ n, a + P.beta * n ≠ 0 →
      ee2 V P ib (curveR2 V P ib η n) = P.beta' * n + P.c * n ^ 2 / (a + P.beta * n) :=
    fun n hn ↦ by
      rw [ee2, curveR2_ne V P η n hbot hbot', curveR2_s, haeq]
      field_simp
      ring
  have hEa : ∀ n, ee2 V P ia (curveR2 V P ib η n) = ee2 V P ib (curveR2 V P ib η n) :=
    fun n ↦ by simp only [ee2, hs]
  have hDb : ∀ n, a + P.beta * n ≠ 0 →
      den2 V P ib (curveR2 V P ib η n) = P.c * n ^ 2 / (a + P.beta * n) := fun n hn ↦ by
    rw [den2, hEb n hn, hNb]; ring
  have hDa : ∀ n, a + P.beta * n ≠ 0 → den2 V P ia (curveR2 V P ib η n) =
      P.c * n ^ 2 / (a + P.beta * n) - P.beta' * d := fun n hn ↦ by
    rw [den2, hEa, hEb n hn, hNa]; ring
  have hThb : ∀ n, n ≠ 0 → a + P.beta * n ≠ 0 →
      th2 V P ib (curveR2 V P ib η n) = th2 V P ib η := fun n hn0 hn ↦ by
    rw [th2, curveR2_ne V P η n hbq hbq', hNb, hDb n hn]
    have : P.c * n ^ 2 / (P.c * n ^ 2 / (a + P.beta * n)) = a + P.beta * n := by
      field_simp
    rw [this, ← haeq, curveA]; ring
  have hTha : ∀ n, a + P.beta * n ≠ 0 → th2 V P ia (curveR2 V P ib η n) =
      P.phi * η (lo ia V.q) + P.beta * (d + n) -
        P.c * (d + n) ^ 2 / (P.c * n ^ 2 / (a + P.beta * n) - P.beta' * d) :=
    fun n hn ↦ by rw [th2, curveR2_ne V P η n haq haq', hNa, hDa n hn]
  -- the polynomials
  let lin : Polynomial K := Polynomial.C a + Polynomial.C P.beta * Polynomial.X
  let Qp : Polynomial K := Polynomial.C P.c * Polynomial.X ^ 2 - Polynomial.C (P.beta' * d) * lin
  have hlin : ∀ n, lin.eval n = a + P.beta * n := fun n ↦ by simp [lin]
  have hQp : ∀ n, Qp.eval n = P.c * n ^ 2 - P.beta' * d * (a + P.beta * n) := fun n ↦ by
    simp [Qp, lin]
  -- clearing `g` along the curve
  let D : Polynomial K := Polynomial.C P.psi * lin
  let Pa : V5 → Polynomial K := fun w ↦
    if w = lo ib V.s then
      (Polynomial.C (η bot5) - Polynomial.C P.beta' * Polynomial.X) * lin -
        Polynomial.C P.c * Polynomial.X ^ 2
    else if w = lo ib V.v2 then (Polynomial.C (η (lo ib V.v1)) - Polynomial.X) * D
    else Polynomial.C (η w) * D
  obtain ⟨m, H, hH⟩ := exists_cleared_poly g Pa D
  have hDev : ∀ n, D.eval n = P.psi * (a + P.beta * n) := fun n ↦ by simp [D, lin]
  have hcurve_eq : ∀ n, a + P.beta * n ≠ 0 →
      (fun w ↦ (Pa w).eval n / D.eval n) = curveR2 V P ib η n := fun n hn ↦ by
    funext w
    by_cases h1 : w = lo ib V.s
    · rw [h1, curveR2_s, haeq, hDev]
      simp only [Pa, if_pos rfl, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, hlin]
      generalize a + P.beta * n = L at hn ⊢
      field_simp
    · by_cases h2 : w = lo ib V.v2
      · rw [h2, curveR2_v2 V P hzs, hDev]
        simp only [Pa, hzs, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_X, hDev]
        generalize a + P.beta * n = L at hn ⊢
        field_simp
      · rw [curveR2_ne V P η n h2 h1, hDev]
        simp only [Pa, if_neg h1, if_neg h2, Polynomial.eval_mul, Polynomial.eval_C, hDev]
        generalize a + P.beta * n = L at hn ⊢
        field_simp
  -- at `n₀ = N_b(η)` the curve passes through `η`
  have hlin0 : a + P.beta * nn2 V ib η = P.c * nn2 V ib η ^ 2 / den2 V P ib η := by
    rw [← haeq, curveA, th2]; ring
  have hlin0' : a + P.beta * nn2 V ib η ≠ 0 := by
    rw [hlin0]; exact div_ne_zero (mul_ne_zero hc (pow_ne_zero 2 hN)) (hden ib)
  have hcurve0 : curveR2 V P ib η (nn2 V ib η) = η := by
    funext w
    by_cases h1 : w = lo ib V.s
    · rw [h1, curveR2_s, haeq]
      have hfrac : P.c * nn2 V ib η ^ 2 / (a + P.beta * nn2 V ib η) = den2 V P ib η := by
        rw [hlin0]; field_simp [hden ib]
      rw [hfrac]
      simp only [den2, ee2]
      field_simp
      ring
    · by_cases h2 : w = lo ib V.v2
      · rw [h2, curveR2_v2 V P hzs, nn2]; ring
      · exact curveR2_ne V P η _ h2 h1
  have hD0 : D.eval (nn2 V ib η) ≠ 0 := by rw [hDev]; exact mul_ne_zero hψ hlin0'
  have hH0 : H ≠ 0 := by
    intro h0
    have := hH (nn2 V ib η) hD0
    rw [h0, Polynomial.eval_zero, hcurve_eq _ hlin0', hcurve0] at this
    exact hgη ((mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hD0))
  have hlinne : lin ≠ 0 := fun h0 ↦ ha (by simpa [hlin] using congrArg (Polynomial.eval 0) h0)
  have hQne : Qp ≠ 0 := by
    intro h0
    have e0 := congrArg (Polynomial.eval 0) h0
    have e1 := congrArg (Polynomial.eval 1) h0
    have e2 := congrArg (Polynomial.eval (-1)) h0
    simp only [hQp, Polynomial.eval_zero] at e0 e1 e2
    exact hc (by linear_combination (e1 + e2 - 2 * e0) / 2)
  let Tp : Polynomial K := Polynomial.X * lin * Qp * H
  have hTp : Tp ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hlinne) hQne) hH0
  have hTev : ∀ n, Tp.eval n = n * (a + P.beta * n) *
      (P.c * n ^ 2 - P.beta' * d * (a + P.beta * n)) * H.eval n :=
    fun n ↦ by simp only [Tp, Polynomial.eval_mul, Polynomial.eval_X, hlin, hQp]
  refine ⟨{n | Tp.eval n ≠ 0}, fun n hn ↦ ?_, ?_⟩
  · simp only [Set.mem_setOf_eq, hTev, mul_ne_zero_iff] at hn
    obtain ⟨⟨⟨hn0, hnl⟩, hnQ⟩, hnH⟩ := hn
    refine ⟨fun i hi ↦ ?_, ?_, hThb n hn0 hnl⟩
    · rcases hi with h | h | h
      · rw [den2_eq_of_agree V P h (hag n)]; exact hden i
      · rw [den2_eq_of_featSame V P h, hDb n hnl]
        exact div_ne_zero (mul_ne_zero hc (pow_ne_zero 2 hn0)) hnl
      · rw [den2_eq_of_featSame V P h, hDa n hnl]
        intro h0
        apply hnQ
        rw [sub_eq_zero, div_eq_iff hnl] at h0
        linear_combination h0
    · have hD : D.eval n ≠ 0 := by rw [hDev]; exact mul_ne_zero hψ hnl
      have := hH n hD
      rw [hcurve_eq n hnl] at this
      intro h0
      rw [h0, mul_zero] at this
      exact hnH this
  · have hTinf : {n | Tp.eval n ≠ 0}.Infinite := infinite_setOf_eval_ne hTp
    let Pz : K → Polynomial K := fun w ↦
      (Polynomial.C (P.phi * η (lo ia V.q) + P.beta * d - w) + Polynomial.C P.beta * Polynomial.X) *
        Qp - Polynomial.C P.c * (Polynomial.C d + Polynomial.X) ^ 2 * lin
    have hPz : ∀ w n, (Pz w).eval n =
        (P.phi * η (lo ia V.q) + P.beta * d - w + P.beta * n) *
          (P.c * n ^ 2 - P.beta' * d * (a + P.beta * n)) -
        P.c * (d + n) ^ 2 * (a + P.beta * n) := fun w n ↦ by
      simp only [Pz, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, hQp, hlin]
    refine infinite_image_of_fiberPoly hTinf _ Pz (fun w hw ↦ ?_) (fun n hn ↦ ?_)
    · have h0 := congrArg (Polynomial.eval 0) hw
      have h1 := congrArg (Polynomial.eval 1) hw
      have hm := congrArg (Polynomial.eval (-1)) hw
      simp only [hPz, Polynomial.eval_zero] at h0 h1 hm
      have he0' : a * d * (P.beta' * (P.phi * η (lo ia V.q) - w) + P.beta * P.beta' * d +
          P.c * d) = 0 := by linear_combination -h0
      have he0 : P.beta' * (P.phi * η (lo ia V.q) - w) + P.beta * P.beta' * d + P.c * d = 0 :=
        (mul_eq_zero.mp he0').resolve_left (mul_ne_zero ha hd)
      apply hG
      linear_combination P.c * he0 - P.beta' * (h1 + hm - 2 * h0) / 2
    · simp only [Set.mem_setOf_eq, hTev, mul_ne_zero_iff] at hn
      obtain ⟨⟨⟨hn0, hnl⟩, hnQ⟩, -⟩ := hn
      show (Pz (th2 V P ia (curveR2 V P ib η n))).eval n = 0
      rw [hPz, hTha n hnl]
      have hQn : P.c * n ^ 2 / (a + P.beta * n) - P.beta' * d =
          (P.c * n ^ 2 - P.beta' * d * (a + P.beta * n)) / (a + P.beta * n) := by
        rw [eq_div_iff hnl, sub_mul, div_mul_cancel₀ _ hnl]
      rw [hQn]
      generalize P.c * n ^ 2 - P.beta' * d * (a + P.beta * n) = Q at hnQ ⊢
      generalize a + P.beta * n = L at hnl ⊢
      rw [show ∀ A B : K, A + P.beta * d - (A + P.beta * (d + n) - B) + P.beta * n = B from
        fun A B ↦ by ring, div_div_eq_mul_div, div_mul_cancel₀ _ hnQ, sub_self]

/-! ### The generic set and the curve step, packaged -/

/-- The polynomial conditions of the generic set, factor by factor. -/
theorem pj_parts (g aP dP GP : MvPolynomial V5 K) (η : V5 → K)
    (h : eval η (g * (∏ i, denP V P i) * (∏ i, nnP V i) * (∏ i, eeP V P i) * dP * aP * GP) ≠ 0) :
    eval η g ≠ 0 ∧ (∀ i, den2 V P i η ≠ 0) ∧ (∀ i, nn2 V i η ≠ 0) ∧ (∀ i, ee2 V P i η ≠ 0) ∧
      eval η dP ≠ 0 ∧ eval η aP ≠ 0 ∧ eval η GP ≠ 0 := by
  simp only [map_mul, map_prod, eval_denP, eval_nnP, eval_eeP, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at h
  obtain ⟨⟨⟨⟨⟨⟨hg, hd⟩, hn⟩, he⟩, hdd⟩, ha⟩, hG⟩ := h
  exact ⟨hg, hd, hn, he, hdd, ha, hG⟩

/-- The generic set is nonempty: every factor is a nonzero polynomial. -/
theorem pj_M_ne_zero [Infinite K] (hc : P.c ≠ 0) (hψ : P.psi ≠ 0) {ia ib : Fin 5}
    (g : MvPolynomial V5 K) (hg : g ≠ 0)
    (h1 : ∀ i : Fin 5, lo i V.s ≠ bot5 ∧ lo i V.v1 ≠ bot5 ∧ lo i V.v2 ≠ bot5 ∧ lo i V.v1 ≠ lo i V.v2)
    (h2 : lo ia V.v1 ≠ lo ib V.v1) (h3 : lo ia V.v1 ≠ bot5) (h4 : lo ib V.v2 ≠ lo ia V.v1)
    (h5 : lo ib V.s ≠ lo ia V.v1) (h6 : lo ib V.s ≠ lo ib V.v1) :
    g * (∏ i, denP V P i) * (∏ i, nnP V i) * (∏ i, eeP V P i) *
      (X (lo ia V.v1) - X (lo ib V.v1)) *
      (C P.c * nnP V ib ^ 2 - C P.beta * nnP V ib * denP V P ib) *
      ((C P.c * nnP V ib ^ 2 - C P.beta * nnP V ib * denP V P ib) * C (P.c * P.beta') +
        (X (lo ia V.v1) - X (lo ib V.v1)) * C ((P.beta * P.beta' + P.c) ^ 2) * denP V P ib) ≠ 0 := by
  classical
  have ne_of_eval : ∀ (p : MvPolynomial V5 K) (η : V5 → K), eval η p ≠ 0 → p ≠ 0 :=
    fun p η h h0 ↦ h (by rw [h0, map_zero])
  let pb : V5 → K := fun w ↦ if w = bot5 then 1 else 0
  have hden : ∀ i, denP V P i ≠ 0 := fun i ↦ ne_of_eval _ pb (by
    obtain ⟨hs, hv1, hv2, -⟩ := h1 i
    simp [pb, den2, ee2, nn2, hs, hv1, hv2])
  have hnn : ∀ i, nnP V i ≠ 0 := fun i ↦ ne_of_eval _ (fun w ↦ if w = lo i V.v1 then 1 else 0) (by
    obtain ⟨-, -, -, h12⟩ := h1 i
    simp [nn2, Ne.symm h12])
  have hee : ∀ i, eeP V P i ≠ 0 := fun i ↦ ne_of_eval _ pb (by
    obtain ⟨hs, -, -, -⟩ := h1 i
    simp [pb, ee2, hs])
  have hdP : X (lo ia V.v1) - X (lo ib V.v1) ≠ (0 : MvPolynomial V5 K) :=
    ne_of_eval _ (fun w ↦ if w = lo ia V.v1 then 1 else 0) (by simp [Ne.symm h2])
  obtain ⟨hs, hv1, hv2, h12⟩ := h1 ib
  have haP : C P.c * nnP V ib ^ 2 - C P.beta * nnP V ib * denP V P ib ≠ 0 := by
    by_cases hk : P.c + P.beta * P.beta' = 0
    · have hβ : P.beta ≠ 0 := fun h0 ↦ hc (by rw [h0, zero_mul, add_zero] at hk; exact hk)
      refine ne_of_eval _ (fun w ↦ if w = lo ib V.v1 then 1 else if w = bot5 then 1 else 0) ?_
      simp [den2, ee2, nn2, hs, hv1, hv2, Ne.symm h12, Ne.symm hv1, h6]
      intro h0; apply hβ; linear_combination -h0 + hk
    · refine ne_of_eval _ (fun w ↦ if w = lo ib V.v1 then 1 else 0) ?_
      simp [den2, ee2, nn2, hs, hv1, hv2, Ne.symm h12, Ne.symm hv1, h6]
      intro h0; apply hk; linear_combination h0
  have hGP : (C P.c * nnP V ib ^ 2 - C P.beta * nnP V ib * denP V P ib) * C (P.c * P.beta') +
      (X (lo ia V.v1) - X (lo ib V.v1)) * C ((P.beta * P.beta' + P.c) ^ 2) * denP V P ib ≠ 0 := by
    by_cases hk : P.beta * P.beta' + P.c = 0
    · have hβ' : P.beta' ≠ 0 := fun h0 ↦ hc (by rw [h0, mul_zero, zero_add] at hk; exact hk)
      rw [hk]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero, mul_zero,
        zero_mul, add_zero]
      exact mul_ne_zero haP (by rw [Ne, C_eq_zero]; exact mul_ne_zero hc hβ')
    · refine ne_of_eval _ (fun w ↦ if w = bot5 then 1 else if w = lo ia V.v1 then 1 else 0) ?_
      simp [den2, ee2, nn2, hs, hv1, hv2, Ne.symm h3, Ne.symm h2, h4, h5, Ne.symm h4]
      exact hk
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hg
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden i)) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hnn i))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hee i)) hdP) haP) hGP

/-- **The curve step, packaged**: removal of the `θ_{ia}`-coordinate `u` of face `j`. -/
theorem pj_curve_step [Infinite K] [CharZero K] (hc : P.c ≠ 0) (hψ : P.psi ≠ 0)
    (M : MvPolynomial V5 K) (g : MvPolynomial V5 K)
    (hMG : ∀ η, eval η M ≠ 0 → η ∈ {η | η ∈ good2 V P ∧ eval η g ≠ 0})
    {j j' ia ib : Fin 5} {u : V4}
    (hparts : ∀ η, eval η M ≠ 0 → eval η g ≠ 0 ∧ (∀ i, den2 V P i η ≠ 0) ∧
      (∀ i, nn2 V i η ≠ 0) ∧ (∀ i, ee2 V P i η ≠ 0) ∧
      eval η (X (lo ia V.v1) - X (lo ib V.v1)) ≠ 0 ∧
      eval η (C P.c * nnP V ib ^ 2 - C P.beta * nnP V ib * denP V P ib) ≠ 0 ∧
      eval η ((C P.c * nnP V ib ^ 2 - C P.beta * nnP V ib * denP V P ib) * C (P.c * P.beta') +
        (X (lo ia V.v1) - X (lo ib V.v1)) * C ((P.beta * P.beta' + P.c) ^ 2) * denP V P ib) ≠ 0)
    {F : MvPolynomial V4 K} {Cs : Finset V4} (hF : DepOn F (Cs : Set V4))
    (hS : DenseOn (phi2 V P j '' {η | eval η M ≠ 0}) (Cs : Set V4))
    (hinv : ∀ η ∈ {η | η ∈ good2 V P ∧ eval η g ≠ 0},
      eval (phi2 V P j η) F = eval (phi2 V P j' η) F)
    (hz : lo ia V.v2 = lo ib V.v2) (hs : lo ia V.s = lo ib V.s)
    (hzs : lo ib V.v2 ≠ lo ib V.s) (hb1 : lo ib V.v1 ≠ lo ib V.v2)
    (hb1' : lo ib V.v1 ≠ lo ib V.s) (hbq : lo ib V.q ≠ lo ib V.v2)
    (hbq' : lo ib V.q ≠ lo ib V.s) (hbot : bot5 ≠ lo ib V.v2) (hbot' : bot5 ≠ lo ib V.s)
    (ha1 : lo ia V.v1 ≠ lo ib V.v2) (ha1' : lo ia V.v1 ≠ lo ib V.s)
    (haq : lo ia V.q ≠ lo ib V.v2) (haq' : lo ia V.q ≠ lo ib V.s)
    (hall : ∀ i, avoid V i {lo ib V.v2, lo ib V.s} ∨ featSame V i ib ∨ featSame V i ia)
    (hu : u ≠ top4 ∧ Cube.weight u = 3 ∧ j.succAbove (lagIdx u) = ia)
    (hfix : ∀ v ∈ Cs, v ≠ u → slotCurve V j {lo ib V.v2, lo ib V.s} ib v)
    (hfix' : ∀ v ∈ Cs, slotCurve V j' {lo ib V.v2, lo ib V.s} ib v) :
    DepOn F ((Cs.erase u : Finset V4) : Set V4) := by
  rw [Finset.coe_erase]
  refine depOn_diff_img _ _ {η | eval η M ≠ 0} _ (fun η hη ↦ hMG η hη) hF hS hinv fun η hη ↦ ?_
  obtain ⟨hgη, hden, hnn, -, hdd, haP, hGP⟩ := hparts η hη
  have hden_b := hden ib
  generalize hAP : C P.c * nnP V ib ^ 2 - C P.beta * nnP V ib * denP V P ib = AP at haP hGP
  have haden : curveA V P ib η * den2 V P ib η = eval η AP := by
    rw [← hAP]
    simp only [map_sub, map_mul, map_pow, eval_C, eval_nnP, eval_denP, curveA, th2]
    field_simp
    ring
  have ha : curveA V P ib η ≠ 0 := fun h0 ↦ haP (by rw [← haden, h0, zero_mul])
  have hd : η (lo ia V.v1) - η (lo ib V.v1) ≠ 0 := by simpa using hdd
  have hG : curveA V P ib η * P.c * P.beta' +
      (η (lo ia V.v1) - η (lo ib V.v1)) * (P.beta * P.beta' + P.c) ^ 2 ≠ 0 := by
    intro h0
    apply hGP
    simp only [map_add, map_mul, map_sub, eval_C, eval_X, eval_denP, ← haden]
    linear_combination den2 V P ib η * h0
  obtain ⟨T, hT, himg⟩ := curveR2_spec V P hc hψ hz hs hzs hb1 hb1' hbq hbq' hbot hbot' ha1 ha1'
    haq haq' g η hgη hden (hnn ib) hd ha hG
  refine ⟨curveR2 V P ib η, T, fun n hn ↦ ⟨fun i ↦ (hT n hn).1 i (hall i), (hT n hn).2.1⟩, ?_, ?_,
    ?_⟩
  · intro n hn v hv hvu
    exact phi2_eq_of_slotCurve V P (hfix v hv hvu) (fun w hw ↦ curveR2_of_not_mem V P ib η n hw)
      (hT n hn).2.2
  · intro n hn v hv
    exact phi2_eq_of_slotCurve V P (hfix' v hv) (fun w hw ↦ curveR2_of_not_mem V P ib η n hw)
      (hT n hn).2.2
  · have : (fun n ↦ phi2 V P j (curveR2 V P ib η n) u) = fun n ↦ th2 V P ia (curveR2 V P ib η n) :=
      funext fun n ↦ mt_of_wt3 _ _ j _ hu.1 hu.2.1 hu.2.2
    rw [this]
    exact himg

end Curve

end PoleJetGood

end IntegrableSystems.BHCC.GlobalO1Branch2W2
