module

/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2FaceZero
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Base
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotW2ZeroRevS2Grad

/-!
# The all-order `X_l0` cascade (Theorem C / C'' of the `r = 2` DPV analysis, objective LO-11)

This file formalizes Theorem C'' Part 1 of `scripts/cas/o1-r2-dpv-c5/results/summary.md` section 8
(rounds `docs/research/rounds/20261205-O1-r2-x0-cascade/` and `.../20261205-O1-r2-x0-cascade-2/`),
with the per-`J` input P2' kept as the explicit open hypothesis `FourFaceRatio` and (D1) for face
`1` kept as the explicit hypothesis `FaceOneDom`.

Notation: `U = oneStepProfY R x 0` is the upper base point, `A` and `B` are `∂_top R` and
`topAt c R` shifted to `U` (local coordinates, `R = s A + B` with `s` the shifted top variable),
`L` is the leading form of `A` (order `a`), `l0V = lagW3 0` is the `l0` slot, and
`F_i = polePathVt R x η t i` is the first-order profile of upper face `i`.

## The Laurent cascade without Laurent polynomials

The round's cascade uses `N_g = B - g(w_l0) A` with `g` a Laurent polynomial. Since every exponent
of `g` is at least `-a`, we use instead `cascN l0V a A B G = X_l0 ^ a B - G(X_l0) A` with `G` a
polynomial (`G = Z ^ a g`). Every statement then lives in `MvPolynomial (Vertex 4) K`:

* `cascN_series_pair`, `cascN_lowest_pair`: the shifted cross identity (round Lemma 3) and its
  lowest-order coefficient, for formal profiles that agree in the `l0` slot.
* `poleUpSer_l0V`, `ppSer_l0V`: the `l0` slot is the same series on faces `1..4` (round Lemma 1).
* `polePath_eval_pair_cascN`: the pole-path pair identity for the leading form of `cascN` at faces
  `i, j ∈ {1, ..., 4}`, for every `G` (generalizes `polePath_eval_pair_r2`, which is the case
  `G = 0`, from `topAt c R` to the shifted top slices; this is step 1 of LO-11).
* `cascade_step`, `cascade_exists`: if every leading form of `cascN` is `κ X_l0 ^ (k - a) L`, the
  order of `cascN` can be raised without bound (round Lemma 4).
* `exists_mobius_of_cascade`: once the order exceeds `a + 2 + deg A + deg B`, the `X_l0`-coefficient
  relations `(E_n)`, `n ≤ 2`, give `B (p + q X_l0) = A (r + s X_l0)` with `(p, q) ≠ 0` (round
  Lemmas 5-6 in the finite form of Remark L; all four branches, including the pole branch `m = 1`).
  The cascade terminates by degree bounds: no power-series limit is used.

## The lower faces

* `lower_mobius`, `ps_mobius_coeff`: on lower face `m`, the lower top `T_m = -qB qA⁻¹` satisfies
  `(c - T_m)(p + q w) = r + s w`, `w` the lower `l0` slot minus `U_l0`.
* `slot_ratio`: if `Φ = p + q (Z_l0 - U_l0) ≠ 0`, the slot `1011` of `F_1` (lower top `Θ_2`) is
  `(q r - p s) / Φ²` times the slot `0011` (`η_{01011}`) at every good parameter.
* `false_of_mobius`: every Möbius shape contradicts `FaceOneDom` (round Lemma 7); the degenerate
  case `Φ = 0` reduces to `B = (s / q) A`.

## Main results

* `FourFaceRatio` (open, P2'), `FaceOneDom` (open, D1 for face `1`).
* `exists_mobius_of_fourFaceRatio`: pole-path hypotheses at `x` + `FourFaceRatio` give the Möbius
  shape of `R`.
* `false_of_fourFaceRatio`: pole-path hypotheses at `x` + `FourFaceRatio` + `FaceOneDom` give
  `False`. No irreducibility, no `(G)`, no `a ≥ 1`, nothing about face `0`.
* `false_of_dpvR2_fourFaceRatio`: a `DoublePoleVanishData` polynomial with
  `2 ≤ globalMinOrderBT` does not exist if `FaceOneDom` and `FourFaceRatio` hold at generic `x`.

The open inputs are `FourFaceRatio` (P2' at the tangent-cone datum; certified mod `p` at the census
`J`, not symbolically) and `FaceOneDom` (D1). Neither is proved here.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### Orders and homogeneous parts -/

section CascadeAlgebra

variable {σ : Type*} [DecidableEq σ]

theorem finsupp_sum_id_eq_degree (m : σ →₀ ℕ) : m.sum (fun _ e ↦ e) = m.degree := rfl

/-- All homogeneous parts of `P` of degree `< M` vanish (`P` has order at least `M` at `0`). -/
def VanBelow (M : ℕ) (P : MvPolynomial σ K) : Prop := ∀ n < M, homogPartBT n P = 0

theorem vanBelow_iff {M : ℕ} {P : MvPolynomial σ K} :
    VanBelow M P ↔ ∀ m : σ →₀ ℕ, m.degree < M → P.coeff m = 0 := by
  constructor
  · intro h m hm
    have h1 := congrArg (fun Q : MvPolynomial σ K ↦ Q.coeff m) (h (m.sum fun _ e ↦ e) hm)
    simp only [coeff_homogPartBT, ite_eq_left rfl, MvPolynomial.coeff_zero] at h1
    exact h1
  · intro h n hn
    ext m
    rw [coeff_homogPartBT, MvPolynomial.coeff_zero, finsupp_sum_id_eq_degree]
    split_ifs with hm
    · exact h m (hm ▸ hn)
    · rfl

theorem coeff_X_pow_mul_bt (v : σ) (e : ℕ) (P : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (X v ^ e * P).coeff m = if e ≤ m v then P.coeff (m - Finsupp.single v e) else 0 := by
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  simp only [Finsupp.single_le_iff, one_mul]

theorem degree_sub_single_add {v : σ} {e : ℕ} {m : σ →₀ ℕ} (he : e ≤ m v) :
    (m - Finsupp.single v e).degree + e = m.degree := by
  conv_rhs => rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr he)]
  rw [map_add, Finsupp.degree_single]

theorem degree_add_single (m : σ →₀ ℕ) (v : σ) (e : ℕ) :
    (m + Finsupp.single v e).degree = m.degree + e := by
  rw [map_add, Finsupp.degree_single]

/-- `X_v ^ e * A` has order at least `e + a` when `A` has order at least `a`. -/
theorem vanBelow_X_pow_mul {v : σ} {e a : ℕ} {A : MvPolynomial σ K} (hA : VanBelow a A) :
    VanBelow (e + a) (X v ^ e * A) := by
  rw [vanBelow_iff] at hA ⊢
  intro m hm
  rw [coeff_X_pow_mul_bt]
  split_ifs with he
  · exact hA _ (by have := degree_sub_single_add he; omega)
  · rfl

/-- The degree-`(e + a)` part of `X_v ^ e * A` is `X_v ^ e` times the degree-`a` part of `A`. -/
theorem homogPartBT_X_pow_mul (v : σ) (e a : ℕ) (A : MvPolynomial σ K) :
    homogPartBT (e + a) (X v ^ e * A) = X v ^ e * homogPartBT a A := by
  ext m
  rw [coeff_homogPartBT, coeff_X_pow_mul_bt, coeff_X_pow_mul_bt, coeff_homogPartBT,
    finsupp_sum_id_eq_degree, finsupp_sum_id_eq_degree]
  by_cases he : e ≤ m v
  · have hd := degree_sub_single_add he
    by_cases hm : m.degree = e + a
    · rw [ite_eq_left hm, ite_eq_left he, ite_eq_left he, ite_eq_left (by omega)]
    · rw [ite_eq_right hm, ite_eq_left he, ite_eq_right (by omega)]
  · rw [ite_eq_right he, ite_eq_right he, ite_self]

theorem homogPartBT_sub_C_mul (n : ℕ) (P Q : MvPolynomial σ K) (κ : K) :
    homogPartBT n (P - C κ * Q) = homogPartBT n P - C κ * homogPartBT n Q := by
  ext m
  rw [coeff_sub, coeff_C_mul, coeff_homogPartBT, coeff_homogPartBT, coeff_homogPartBT, coeff_sub,
    coeff_C_mul]
  split_ifs <;> ring

/-! ### The cascade polynomial -/

/-- **The cascade polynomial.** `N_G = X_v ^ a * B - G(X_v) * A`. With `A`, `B` the local slope and
constant term of `R` at the base point (`R = s A + B`, `s` the shifted top variable), `v` the `l0`
slot and `a` the order of `A`, this is `X_l0 ^ a` times the Laurent cascade polynomial
`B - g(w_l0) A` of Theorem C'' with `g = Z ^ (-a) G` (`docs/research/rounds/
20261205-O1-r2-x0-cascade-2/draft-0.md`, Lemma 3 and Remark L): multiplying by `X_l0 ^ a` turns
the Laurent statement into a polynomial one. -/
def cascN (v : σ) (a : ℕ) (A B : MvPolynomial σ K) (G : Polynomial K) : MvPolynomial σ K :=
  X v ^ a * B - Polynomial.aeval (X v) G * A

theorem cascN_add_monomial (v : σ) (a : ℕ) (A B : MvPolynomial σ K) (G : Polynomial K) (κ : K)
    (e : ℕ) :
    cascN v a A B (G + Polynomial.C κ * Polynomial.X ^ e) =
      cascN v a A B G - C κ * (X v ^ e * A) := by
  unfold cascN
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
    MvPolynomial.algebraMap_eq]
  ring

theorem vanBelow_cascN_zero (v : σ) (a : ℕ) (A B : MvPolynomial σ K) :
    VanBelow a (cascN v a A B 0) := by
  have h : VanBelow (a + 0) (X v ^ a * B) := vanBelow_X_pow_mul (fun n hn ↦ absurd hn (by omega))
  simpa [cascN] using h

/-- **One cascade step.** If `N_G` has order at least `k ≥ a` and its degree-`k` part is
`κ X_v ^ (k - a) L` (`L` the degree-`a` part of `A`, which has order at least `a`), then adding
`κ Z ^ (k - a)` to `G` raises the order of `N_G` to at least `k + 1`. -/
theorem cascade_step {v : σ} {a k : ℕ} {A B : MvPolynomial σ K} (hA : VanBelow a A) (hak : a ≤ k)
    {G : Polynomial K} (hG : VanBelow k (cascN v a A B G)) {κ : K}
    (hκ : homogPartBT k (cascN v a A B G) = C κ * X v ^ (k - a) * homogPartBT a A) :
    VanBelow (k + 1) (cascN v a A B (G + Polynomial.C κ * Polynomial.X ^ (k - a))) := by
  intro n hn
  rw [cascN_add_monomial, homogPartBT_sub_C_mul]
  rcases Nat.lt_or_ge n k with hlt | hge
  · rw [hG n hlt, vanBelow_X_pow_mul hA n (by omega), mul_zero, sub_zero]
  · have hnk : n = k := by omega
    subst hnk
    have hX := homogPartBT_X_pow_mul v (n - a) a A
    rw [Nat.sub_add_cancel hak] at hX
    rw [hX, hκ]
    ring

/-- **The cascade.** If at every stage the leading form of `N_G` (of degree `k ≥ a`) is
`κ X_v ^ (k - a) L`, then for every `n` some `G` gives `N_G` of order at least `a + n`. -/
theorem cascade_exists {v : σ} {a : ℕ} {A B : MvPolynomial σ K} (hA : VanBelow a A)
    (hratio : ∀ (G : Polynomial K) (k : ℕ), a ≤ k → VanBelow k (cascN v a A B G) →
      ∃ κ : K, homogPartBT k (cascN v a A B G) = C κ * X v ^ (k - a) * homogPartBT a A) :
    ∀ n : ℕ, ∃ G : Polynomial K, VanBelow (a + n) (cascN v a A B G) := by
  intro n
  induction n with
  | zero => exact ⟨0, by simpa using vanBelow_cascN_zero v a A B⟩
  | succ n ih =>
    obtain ⟨G, hG⟩ := ih
    obtain ⟨κ, hκ⟩ := hratio G (a + n) (by omega) hG
    exact ⟨_, cascade_step hA (by omega) hG hκ⟩

/-! ### The coefficient analysis -/

theorem coeff_eq_zero_of_two_le {v : σ} {P : MvPolynomial σ K} (hP : P.degreeOf v ≤ 1)
    {m : σ →₀ ℕ} (hm : 2 ≤ m v) : P.coeff m = 0 := by
  by_contra h
  have := monomial_le_degreeOf v (mem_support_iff.mpr h)
  omega

theorem coeff_eq_zero_of_totalDegree_lt {P : MvPolynomial σ K} {m : σ →₀ ℕ}
    (hm : P.totalDegree < m.degree) : P.coeff m = 0 := by
  by_contra h
  have := le_totalDegree (mem_support_iff.mpr h)
  rw [finsupp_sum_id_eq_degree] at this
  omega

theorem add_single_sub_single {v : σ} {m : σ →₀ ℕ} (hm : m v = 0) {i j : ℕ} (_hij : i ≤ j) :
    m + Finsupp.single v j - Finsupp.single v i = m + Finsupp.single v (j - i) := by
  ext w
  by_cases hw : w = v
  · subst hw; simp [hm]
  · simp [Finsupp.single_apply, Ne.symm hw]

theorem coeff_X_pow_mul_add_single {v : σ} {m : σ →₀ ℕ} (hm : m v = 0) (a j : ℕ)
    (B : MvPolynomial σ K) :
    (X v ^ a * B).coeff (m + Finsupp.single v j) =
      if a ≤ j then B.coeff (m + Finsupp.single v (j - a)) else 0 := by
  rw [coeff_X_pow_mul_bt]
  have hj : (m + Finsupp.single v j) v = j := by simp [hm]
  rw [hj]
  split_ifs with ha
  · rw [add_single_sub_single hm ha]
  · rfl

theorem coeff_aeval_mul_add_single {v : σ} {A : MvPolynomial σ K} (hA : A.degreeOf v ≤ 1)
    (G : Polynomial K) {m : σ →₀ ℕ} (hm : m v = 0) (j : ℕ) :
    (Polynomial.aeval (X v) G * A).coeff (m + Finsupp.single v j) =
      G.coeff j * A.coeff m +
        if 1 ≤ j then G.coeff (j - 1) * A.coeff (m + Finsupp.single v 1) else 0 := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (Polynomial.aeval (X v : MvPolynomial σ K)) p q, add_mul, MvPolynomial.coeff_add, hp,
      hq, Polynomial.coeff_add, Polynomial.coeff_add]
    split_ifs <;> ring
  | monomial n c =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul_add_single hm, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    by_cases hnj : n ≤ j
    · rw [ite_eq_left hnj]
      rcases Nat.lt_or_ge (j - n) 2 with h2 | h2
      · rcases (show j - n = 0 ∨ j - n = 1 by omega) with h0 | h1
        · have hn : n = j := by omega
          subst hn
          rw [h0, Finsupp.single_zero, add_zero, ite_eq_left rfl]
          split_ifs with h1 h2
          · omega
          · ring
          · ring
        · have hn : n = j - 1 := by omega
          rw [h1, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hn]
          ring
      · rw [coeff_eq_zero_of_two_le hA (by simpa [hm] using h2), ite_eq_right (by omega)]
        split_ifs <;> first | (exfalso; omega) | ring
    · rw [ite_eq_right hnj, ite_eq_right (by omega)]
      split_ifs <;> first | (exfalso; omega) | ring

/-- The coefficient relations `(E_n)` of the cascade, at a monomial `m` free of `v`, for
`j ≤ a + 2` (`j = n + a` in the Laurent indexing of the round). -/
theorem cascade_rel {v : σ} {a : ℕ} {A B : MvPolynomial σ K} (hA : A.degreeOf v ≤ 1)
    {G : Polynomial K} (hG : VanBelow (a + 3 + A.totalDegree + B.totalDegree) (cascN v a A B G))
    {m : σ →₀ ℕ} (hm : m v = 0) {j : ℕ} (hj : j ≤ a + 2) :
    (if a ≤ j then B.coeff (m + Finsupp.single v (j - a)) else 0) =
      G.coeff j * A.coeff m +
        if 1 ≤ j then G.coeff (j - 1) * A.coeff (m + Finsupp.single v 1) else 0 := by
  by_cases hdeg : m.degree ≤ A.totalDegree + B.totalDegree
  · have h0 := (vanBelow_iff.mp hG) (m + Finsupp.single v j)
      (by rw [degree_add_single]; omega)
    rw [cascN, coeff_sub, coeff_X_pow_mul_add_single hm, coeff_aeval_mul_add_single hA G hm] at h0
    exact sub_eq_zero.mp h0
  · have hAz : ∀ e, A.coeff (m + Finsupp.single v e) = 0 := fun e ↦
      coeff_eq_zero_of_totalDegree_lt (by rw [degree_add_single]; omega)
    have hBz : ∀ e, B.coeff (m + Finsupp.single v e) = 0 := fun e ↦
      coeff_eq_zero_of_totalDegree_lt (by rw [degree_add_single]; omega)
    have hA0 : A.coeff m = 0 := by simpa using hAz 0
    rw [hBz, hAz, hA0]
    simp

/-- **The Möbius identity from coefficient relations.** For `A`, `B` of degree at most one in
`X_v`, the three relations at every `v`-free monomial give `B (p + q X_v) = A (r + s X_v)`. -/
theorem mul_lin_eq_of_coeff {v : σ} {A B : MvPolynomial σ K} (hA : A.degreeOf v ≤ 1)
    (hB : B.degreeOf v ≤ 1) {p q r s : K}
    (h : ∀ m : σ →₀ ℕ, m v = 0 →
      p * B.coeff m = r * A.coeff m ∧
      p * B.coeff (m + Finsupp.single v 1) + q * B.coeff m =
        r * A.coeff (m + Finsupp.single v 1) + s * A.coeff m ∧
      q * B.coeff (m + Finsupp.single v 1) = s * A.coeff (m + Finsupp.single v 1)) :
    B * (C p + C q * X v) = A * (C r + C s * X v) := by
  ext n
  have hexp (P : MvPolynomial σ K) (a b : K) :
      (P * (C a + C b * X v)).coeff n =
        a * P.coeff n + b * (if v ∈ n.support then P.coeff (n - Finsupp.single v 1) else 0) := by
    rw [mul_add, MvPolynomial.coeff_add, mul_comm, coeff_C_mul, show P * (C b * X v) = C b * (P * X v) by ring,
      coeff_C_mul, coeff_mul_X']
  rw [hexp, hexp]
  rcases (show n v = 0 ∨ n v = 1 ∨ n v = 2 ∨ 3 ≤ n v by omega) with h0 | h1 | h2 | h3
  · have hns : v ∉ n.support := by simpa using h0
    rw [ite_eq_right hns, ite_eq_right hns, mul_zero, mul_zero, add_zero, add_zero]
    exact (h n h0).1
  · have hns : v ∈ n.support := by simp [h1]
    rw [ite_eq_left hns, ite_eq_left hns]
    set m := n - Finsupp.single v 1 with hm_def
    have hmv : m v = 0 := by simp [hm_def, h1]
    have hn : n = m + Finsupp.single v 1 := by
      rw [hm_def, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))]
    rw [hn]
    linear_combination (h m hmv).2.1
  · have hns : v ∈ n.support := by simp [h2]
    rw [ite_eq_left hns, ite_eq_left hns, coeff_eq_zero_of_two_le hA (by omega),
      coeff_eq_zero_of_two_le hB (by omega)]
    set m := n - Finsupp.single v 2 with hm_def
    have hmv : m v = 0 := by simp [hm_def, h2]
    have hn1 : n - Finsupp.single v 1 = m + Finsupp.single v 1 := by
      ext w
      by_cases hw : w = v
      · subst hw; simp [hm_def, h2]
      · simp [hm_def, Finsupp.single_apply, Ne.symm hw]
    rw [hn1]
    linear_combination (h m hmv).2.2
  · have hns : v ∈ n.support := by simp; omega
    have hv1 : 2 ≤ (n - Finsupp.single v 1 : σ →₀ ℕ) v := by simp; omega
    rw [ite_eq_left hns, ite_eq_left hns, coeff_eq_zero_of_two_le hA (by omega),
      coeff_eq_zero_of_two_le hB (by omega), coeff_eq_zero_of_two_le hA hv1,
      coeff_eq_zero_of_two_le hB hv1]
    ring

theorem eq_zero_of_coeff_split {v : σ} {A : MvPolynomial σ K} (hA : A.degreeOf v ≤ 1)
    (h0 : ∀ m : σ →₀ ℕ, m v = 0 → A.coeff m = 0)
    (h1 : ∀ m : σ →₀ ℕ, m v = 0 → A.coeff (m + Finsupp.single v 1) = 0) : A = 0 := by
  ext n
  rw [MvPolynomial.coeff_zero]
  rcases (show n v = 0 ∨ n v = 1 ∨ 2 ≤ n v by omega) with hn0 | hn1 | hn2
  · exact h0 n hn0
  · set m := n - Finsupp.single v 1 with hm_def
    have hmv : m v = 0 := by simp [hm_def, hn1]
    have hn : n = m + Finsupp.single v 1 := by
      rw [hm_def, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))]
    rw [hn]; exact h1 m hmv
  · exact coeff_eq_zero_of_two_le hA hn2

/-- **The coefficient analysis (Lemma 6 of round `20261205-O1-r2-x0-cascade-2`, finite form of
Remark L).** If `A ≠ 0` and `B` have degree at most one in `X_v` and `N_G` has order above
`a + 2 + deg A + deg B`, then `B (p + q X_v) = A (r + s X_v)` for some `p, q, r, s` with
`(p, q) ≠ 0`. The four branches of the round (`R = (X_top - κ) A`, the Möbius copy rule
`A_0 * l`, `(X_l0 - t0)(X_top - κ) A_1`, and the pole branch `A_1 (s w + g_0 w + g_{-1})`) are
all of this form. -/
theorem exists_mobius_of_cascade {v : σ} {a : ℕ} {A B : MvPolynomial σ K}
    (hA : A.degreeOf v ≤ 1) (hB : B.degreeOf v ≤ 1) (hA0 : A ≠ 0) {G : Polynomial K}
    (hG : VanBelow (a + 3 + A.totalDegree + B.totalDegree) (cascN v a A B G)) :
    ∃ p q r s : K, (p ≠ 0 ∨ q ≠ 0) ∧ B * (C p + C q * X v) = A * (C r + C s * X v) := by
  classical
  have hrel := fun {m : σ →₀ ℕ} (hm : m v = 0) {j : ℕ} (hj : j ≤ a + 2) ↦
    cascade_rel (B := B) hA hG hm hj
  by_cases hneg : ∃ j, j < a ∧ G.coeff j ≠ 0
  · -- a negative Laurent power: `A_0 = 0`, and only the pole branch survives
    have hj0 := Nat.find_spec hneg
    set j0 := Nat.find hneg with hj0_def
    have hmin : ∀ j < j0, G.coeff j = 0 := fun j hj ↦ by
      by_contra hne
      exact Nat.find_min hneg hj ⟨by omega, hne⟩
    have ha0 : ∀ m : σ →₀ ℕ, m v = 0 → A.coeff m = 0 := by
      intro m hm
      have h := hrel hm (j := j0) (by omega)
      rw [ite_eq_right (by omega)] at h
      have hprev : (if 1 ≤ j0 then G.coeff (j0 - 1) * A.coeff (m + Finsupp.single v 1) else 0)
          = 0 := by
        split_ifs
        · rw [hmin _ (by omega), zero_mul]
        · rfl
      rw [hprev, add_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hj0.2
    have hstep : ∀ m : σ →₀ ℕ, m v = 0 →
        (if a ≤ j0 + 1 then B.coeff (m + Finsupp.single v (j0 + 1 - a)) else 0) =
          G.coeff j0 * A.coeff (m + Finsupp.single v 1) := by
      intro m hm
      have h := hrel hm (j := j0 + 1) (by omega)
      rw [ha0 m hm, mul_zero, zero_add, ite_eq_left (show 1 ≤ j0 + 1 by omega), Nat.add_sub_cancel] at h
      exact h
    rcases Nat.lt_or_ge (j0 + 1) a with hlt | hge
    · exfalso
      refine hA0 (eq_zero_of_coeff_split hA ha0 fun m hm ↦ ?_)
      have h := hstep m hm
      rw [ite_eq_right (by omega)] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hj0.2
    · have hja : j0 + 1 = a := by omega
      refine ⟨0, 1, G.coeff j0, G.coeff a, Or.inr one_ne_zero, mul_lin_eq_of_coeff hA hB ?_⟩
      intro m hm
      have hb0 := hstep m hm
      rw [ite_eq_left (by omega), show j0 + 1 - a = 0 by omega, Finsupp.single_zero, add_zero] at hb0
      have hb1 := hrel hm (j := a + 1) (by omega)
      rw [ite_eq_left (by omega), show a + 1 - a = 1 by omega, ha0 m hm, mul_zero, zero_add,
        ite_eq_left (by omega), show a + 1 - 1 = a by omega] at hb1
      refine ⟨by rw [ha0 m hm]; ring, ?_, ?_⟩
      · rw [ha0 m hm, hb0]; ring
      · rw [hb1]; ring
  · push Not at hneg
    have hb0 : ∀ m : σ →₀ ℕ, m v = 0 → B.coeff m = G.coeff a * A.coeff m := by
      intro m hm
      have h := hrel hm (j := a) (by omega)
      rw [ite_eq_left le_rfl, Nat.sub_self, Finsupp.single_zero, add_zero] at h
      rw [h]
      split_ifs
      · rw [hneg (a - 1) (by omega), zero_mul, add_zero]
      · rw [add_zero]
    have hb1 : ∀ m : σ →₀ ℕ, m v = 0 → B.coeff (m + Finsupp.single v 1) =
        G.coeff (a + 1) * A.coeff m + G.coeff a * A.coeff (m + Finsupp.single v 1) := by
      intro m hm
      have h := hrel hm (j := a + 1) (by omega)
      rw [ite_eq_left (by omega), show a + 1 - a = 1 by omega, ite_eq_left (by omega),
        show a + 1 - 1 = a by omega] at h
      exact h
    have hb2 : ∀ m : σ →₀ ℕ, m v = 0 →
        G.coeff (a + 2) * A.coeff m + G.coeff (a + 1) * A.coeff (m + Finsupp.single v 1) = 0 := by
      intro m hm
      have h := hrel hm (j := a + 2) le_rfl
      rw [ite_eq_left (by omega), coeff_eq_zero_of_two_le hB (by simp [hm]), ite_eq_left (by omega),
        show a + 2 - 1 = a + 1 by omega] at h
      exact h.symm
    by_cases hg1 : G.coeff (a + 1) = 0
    · refine ⟨1, 0, G.coeff a, 0, Or.inl one_ne_zero, mul_lin_eq_of_coeff hA hB ?_⟩
      intro m hm
      refine ⟨by rw [hb0 m hm]; ring, ?_, by ring⟩
      rw [hb1 m hm, hb0 m hm, hg1]; ring
    · set ρ := G.coeff (a + 2) / G.coeff (a + 1) with hρ
      have ha1 : ∀ m : σ →₀ ℕ, m v = 0 →
          A.coeff (m + Finsupp.single v 1) = -ρ * A.coeff m := by
        intro m hm
        have h := hb2 m hm
        rw [hρ]
        field_simp
        linear_combination h
      refine ⟨1, -ρ, G.coeff a, G.coeff (a + 1) - G.coeff a * ρ, Or.inl one_ne_zero,
        mul_lin_eq_of_coeff hA hB ?_⟩
      intro m hm
      refine ⟨by rw [hb0 m hm]; ring, ?_, ?_⟩
      · rw [hb1 m hm, hb0 m hm, ha1 m hm]; ring
      · rw [hb1 m hm, ha1 m hm]; ring

end CascadeAlgebra

/-! ### The lowest-order pair identity along formal series -/

section Series

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem eval₂_PS_aeval_X_congr {v : σ} {d₁ d₂ : σ → PowerSeries K} (h : d₁ v = d₂ v)
    (G : Polynomial K) :
    eval₂ PowerSeries.C d₁ (Polynomial.aeval (X v : MvPolynomial σ K) G) =
      eval₂ PowerSeries.C d₂ (Polynomial.aeval (X v : MvPolynomial σ K) G) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (Polynomial.aeval (X v : MvPolynomial σ K)) p q, eval₂_add, eval₂_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, eval₂_mul, eval₂_pow,
      eval₂_X, eval₂_C, h]

/-- **Shifted cross identity (Lemma 3 of round `20261205-O1-r2-x0-cascade-2`, polynomial form).**
If two formal profiles agree in the slot `v` and satisfy the cross identity for `(B, A)`, they
satisfy it for `(N_G, A)`. -/
theorem cascN_series_pair {v : σ} (a : ℕ) {A B : MvPolynomial σ K} (G : Polynomial K)
    {d₁ d₂ : σ → PowerSeries K} (hl : d₁ v = d₂ v)
    (hcr : eval₂ PowerSeries.C d₁ B * eval₂ PowerSeries.C d₂ A =
      eval₂ PowerSeries.C d₂ B * eval₂ PowerSeries.C d₁ A) :
    eval₂ PowerSeries.C d₁ (cascN v a A B G) * eval₂ PowerSeries.C d₂ A =
      eval₂ PowerSeries.C d₂ (cascN v a A B G) * eval₂ PowerSeries.C d₁ A := by
  have hg := eval₂_PS_aeval_X_congr hl G
  simp only [cascN, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X]
  rw [hg, hl]
  linear_combination d₂ v ^ a * hcr

/-- **Lowest-order pair identity.** If `A` has order at least `a`, `N_G` has order at least `k`,
the profiles have zero constant term, agree in the slot `v` and satisfy the cross identity for
`(B, A)`, then the order-`(k + a)` coefficient gives the pair identity for the leading forms at
the first-order profiles. -/
theorem cascN_lowest_pair {v : σ} {a k : ℕ} {A B : MvPolynomial σ K} {G : Polynomial K}
    (hA : VanBelow a A) (hN : VanBelow k (cascN v a A B G)) {d₁ d₂ : σ → PowerSeries K}
    (h1 : ∀ w, PowerSeries.coeff 0 (d₁ w) = 0) (h2 : ∀ w, PowerSeries.coeff 0 (d₂ w) = 0)
    (hl : d₁ v = d₂ v)
    (hcr : eval₂ PowerSeries.C d₁ B * eval₂ PowerSeries.C d₂ A =
      eval₂ PowerSeries.C d₂ B * eval₂ PowerSeries.C d₁ A) :
    eval (fun w ↦ PowerSeries.coeff 1 (d₁ w)) (homogPartBT k (cascN v a A B G)) *
        eval (fun w ↦ PowerSeries.coeff 1 (d₂ w)) (homogPartBT a A) =
      eval (fun w ↦ PowerSeries.coeff 1 (d₂ w)) (homogPartBT k (cascN v a A B G)) *
        eval (fun w ↦ PowerSeries.coeff 1 (d₁ w)) (homogPartBT a A) := by
  have hser := congrArg (PowerSeries.coeff (k + a)) (cascN_series_pair a G hl hcr)
  have hprod : ∀ e₁ e₂ : σ → PowerSeries K, (∀ w, PowerSeries.coeff 0 (e₁ w) = 0) →
      (∀ w, PowerSeries.coeff 0 (e₂ w) = 0) →
      PowerSeries.coeff (k + a)
          (eval₂ PowerSeries.C e₁ (cascN v a A B G) * eval₂ PowerSeries.C e₂ A) =
        eval (fun w ↦ PowerSeries.coeff 1 (e₁ w)) (homogPartBT k (cascN v a A B G)) *
          eval (fun w ↦ PowerSeries.coeff 1 (e₂ w)) (homogPartBT a A) := by
    intro e₁ e₂ he₁ he₂
    obtain ⟨hNl, hNk⟩ := coeff_eval₂_PS_of_minOrder hN he₁
    obtain ⟨hAl, hAa⟩ := coeff_eval₂_PS_of_minOrder hA he₂
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, a)]
    · rw [hNk, hAa]
    · intro p hp hne
      have hadd := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 < k
      · rw [hNl p.1 hp1, zero_mul]
      · have hp2 : p.2 < a := by
          by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [hAl p.2 hp2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : k + a = k + a)) hnot
  rw [hprod d₁ d₂ h1 h2, hprod d₂ d₁ h2 h1] at hser
  exact hser

end Series

/-! ### The pole path -/

/-- The straight path of lower face `m` of the `r = 2` pole path at `x`, parameters `(η, t)`. -/
def lowW (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (t : K) (m : Fin 5) :
    Vertex 4 → PowerSeries K :=
  linSer (poleZ (xShift0 R x 0)) (lowEta (update η bot5 t) m)

/-- The lower slope `A(lower_m) / ε` of the pole path. -/
def lowQA (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (t : K) (m : Fin 5) :
    PowerSeries K :=
  divX (eval₂ PowerSeries.C (lowW R x η t m) (pderiv top4V R))

/-- The lower constant term `B(lower_m) / ε` of the pole path. -/
def lowQB (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (t : K) (m : Fin 5) :
    PowerSeries K :=
  divX (eval₂ PowerSeries.C (lowW R x η t m) (killVarBT top4V R))

/-- The upper-face profile series of the pole path, shifted by the base point
`U = oneStepProfY R x 0` (the `d_p` of `polePath_core_exp_s14`). -/
def ppSer (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (t : K) (m' : Fin 5)
    (v : Vertex 4) : PowerSeries K :=
  poleUpSer (polePath R (xShift0 R x 0) (update η bot5 t)) (lowQA R x η t) (lowQB R x η t) m' v -
    PowerSeries.C (oneStepProfY R x 0 v)

/-- **The common `l0` slot (Lemma 1 of round `20261205-O1-r2-x0-cascade`).** On faces `1..4` the
`l0` slot of the upper profile is the same series (the lower top `T_0`). -/
theorem poleUpSer_l0V (a : Cube.InitialVertex 4 → PowerSeries K) (qA qB : Fin 5 → PowerSeries K)
    {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) :
    poleUpSer a qA qB i l0V = poleUpSer a qA qB j l0V := by
  have hfe : (Fin.insertNth (α := fun _ ↦ Bool) i true l0V) = Fin.insertNth j true l0V :=
    (faceEmb_l0V_of_ne_zero hi).trans (faceEmb_l0V_of_ne_zero hj).symm
  unfold poleUpSer
  rw [hfe]

theorem ppSer_l0V (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (t : K)
    {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) : ppSer R x η t i l0V = ppSer R x η t j l0V := by
  unfold ppSer
  rw [poleUpSer_l0V _ _ _ hi hj]

/-- The pole-path facts used below, extracted from `polePath_core_exp_s14`: the profiles have
zero constant term, their first-order coefficients are `polePathVt`, and the cross identity
holds for the pair `(topAt c R, ∂_top R)` in local coordinates. -/
theorem ppSer_facts [Infinite K] {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hcons : Consistent5 (polyFn R)) (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hDr_van : ∀ n < 2, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    (c : K) (i j : Fin 5) (η : Vertex 5 → K) (t : K) (ht : PolePathGood R x η t) :
    (∀ m' v, PowerSeries.coeff 0 (ppSer R x η t m' v) = 0) ∧
    (∀ m', (fun v ↦ PowerSeries.coeff 1 (ppSer R x η t m' v)) = polePathVt R x η t m') ∧
    (eval₂ PowerSeries.C (ppSer R x η t i) (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) *
        eval₂ PowerSeries.C (ppSer R x η t j) (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) =
      eval₂ PowerSeries.C (ppSer R x η t j) (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) *
        eval₂ PowerSeries.C (ppSer R x η t i) (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))) := by
  obtain ⟨hcr, hinf0, hlt1, hdiff1⟩ :=
    polePath_core_exp_s14 hMAR hcons hΔR hαx hAx (le_refl 2) hDr_van c i j η t ht
  refine ⟨fun m' v ↦ ?_, fun m' ↦ ?_, hcr⟩
  · have h := hlt1 m' v 0 (by omega)
    rw [hinf0 m' v] at h
    exact h
  · funext v
    have h1 := hdiff1 m' v
    have hinf1 := congrFun (hinf_tau η m') v
    simp only [Nat.reduceSub] at h1
    change PowerSeries.coeff 1 (ppSer R x η t m' v) - _ = _ at h1
    unfold polePathVt
    linear_combination h1 + hinf1

/-- **The pole-path pair identity for the cascade polynomial.** For faces `i, j ∈ {1, ..., 4}`, every
polynomial `G` and every order `k` of `N_G` (local coordinates at `U = oneStepProfY R x 0`, `A` and
`B` the local `∂_top R` and `topAt c R`, `v = l0`), the leading forms satisfy the pole-path pair
identity at every good parameter. This generalizes `polePath_eval_pair_r2` (the case `G = 0`
read without the factor `X_l0 ^ a`) from `topAt c R` to `X_l0 ^ a topAt c R - G(X_l0) ∂_top R`. -/
theorem polePath_eval_pair_cascN [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (hcons : Consistent5 (polyFn R)) (hΔR : allDegDisc R = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hDr_van : ∀ n < 2, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    (c : K) {a k : ℕ} {G : Polynomial K}
    (ha : VanBelow a (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)))
    (hk : VanBelow k (cascN l0V a (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))
      (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) G))
    {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) (η : Vertex 5 → K) (t : K)
    (ht : PolePathGood R x η t) :
    eval (polePathVt R x η t i) (homogPartBT k (cascN l0V a
        (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))
        (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) G)) *
      eval (polePathVt R x η t j) (homogPartBT a (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))) =
    eval (polePathVt R x η t j) (homogPartBT k (cascN l0V a
        (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))
        (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) G)) *
      eval (polePathVt R x η t i) (homogPartBT a (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))) := by
  obtain ⟨h0, h1, hcr⟩ := ppSer_facts hMAR hcons hΔR hαx hAx hDr_van hinf_tau c i j η t ht
  have h := cascN_lowest_pair ha hk (h0 i) (h0 j) (ppSer_l0V R x η t hi hj) hcr
  rwa [h1 i, h1 j] at h

/-! ### The lower faces -/

/-- At the pole point the lower slope and constant term vanish, and the order-one lower slope is
`α t + poleCForm`. The proof is the corresponding block of `polePath_core_exp_s14`. -/
theorem lowQ_facts {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hΔR : allDegDisc R = 0) {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0)
    (η : Vertex 5 → K) (t : K) (m : Fin 5) :
    PowerSeries.coeff 0 (eval₂ PowerSeries.C (lowW R x η t m) (pderiv top4V R)) = 0 ∧
    PowerSeries.coeff 0 (eval₂ PowerSeries.C (lowW R x η t m) (killVarBT top4V R)) = 0 ∧
    PowerSeries.constantCoeff (lowQA R x η t m) =
      eval (midTriple x) (allDegAlpha R) * t + poleCForm R (xShift0 R x 0) m η := by
  set α := eval (midTriple x) (allDegAlpha R)
  set x_pole := xShift0 R x 0
  set ηt : Vertex 5 → K := update η bot5 t
  have hlow_layB : lower4 (layB (x_pole 0) (x_pole 1) (x_pole 2) (x_pole 3)) 0 = poleZ x_pole := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      simp [lower4, ext0, poleZ, weightFin5_top4V,
        show ¬ Cube.weight (Fin.cons false top4V : Vertex 5) < 4 by decide]
    · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ 0 hv]
      simp only [Pi.zero_apply, zero_mul, add_zero]
      unfold topProfile poleZ
      have hw : (weightFin5 v : ℕ) = Cube.weight v :=
        (by decide : ∀ v' : Vertex 4, (weightFin5 v' : ℕ) = Cube.weight v') v
      have hle := Cube.CountingCompletion.weight_le v
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h' | h' | h' | h' | h' <;>
        simp [show weightFin5 v = ⟨Cube.weight v, by omega⟩ from Fin.ext hw, h']
  have hA_pole0 : eval (poleZ x_pole) (pderiv top4V R) = 0 := by
    have h1 := (eval_layB_A_B hMAR x_pole 0).1
    rw [← hlow_layB, h1, eval_allDegA_xShift0 R hαx 0, mul_zero]
  have hB_pole0 : eval (poleZ x_pole) (killVarBT top4V R) = 0 := by
    have h1 := (eval_layB_A_B hMAR x_pole 0).2
    rw [← hlow_layB, h1]
    have hB_def : eval x_pole (allDegB R) =
        eval (midTriple x) (allDegBeta R) * (-(eval (midTriple x) (allDegGamma R) / α)) +
          eval (midTriple x) (allDegDelta R) := by
      unfold allDegB
      have hmx : x_pole ∘ Fin.succ = midTriple x := by funext q; fin_cases q <;> rfl
      simp only [map_add, map_mul, eval_rename, eval_X, hmx]
      have hx0 : x_pole 0 = -(eval (midTriple x) (allDegGamma R) / α) := by
        simp [x_pole, xShift0, α, neg_div]
      rw [hx0]
    rw [hB_def]
    have hdisc := congrArg (MvPolynomial.eval (midTriple x)) hΔR
    simp only [allDegDisc, map_sub, map_mul, map_zero] at hdisc
    have hsum_eq :
        eval (midTriple x) (allDegBeta R) * (-(eval (midTriple x) (allDegGamma R) / α)) +
          eval (midTriple x) (allDegDelta R) =
        (eval (midTriple x) (allDegAlpha R) * eval (midTriple x) (allDegDelta R) -
          eval (midTriple x) (allDegBeta R) * eval (midTriple x) (allDegGamma R)) / α := by
      dsimp only [α]
      rw [eq_div_iff hαx, add_mul, mul_assoc, neg_mul, div_mul_cancel₀ _ hαx]
      ring
    rw [hsum_eq, hdisc, zero_div]
  have hpoleZ_mid (v : Vertex 4) (hvb : v ≠ bot4V) (hvt : v ≠ top4V) :
      poleZ x_pole v = midProf (midTriple x) v := by
    unfold poleZ midProf
    have hw : weightFin5 v = 1 ∨ weightFin5 v = 2 ∨ weightFin5 v = 3 := by
      have h4 : weightFin5 v ≠ 4 := fun h ↦ hvt ((weightFin5_eq_four_iff v).mp h)
      have h0' : weightFin5 v ≠ 0 := fun h ↦
        hvb ((by decide : ∀ u : Vertex 4, weightFin5 u = 0 → u = bot4V) v h)
      generalize weightFin5 v = k at h4 h0'
      fin_cases k <;> simp_all
    rcases hw with hw | hw | hw <;> simp [hw, x_pole, xShift0, midTriple]
  have hbot_p : eval (poleZ x_pole) (botTopC11 R) = α := by
    have h11 := eval_botTopC11_midProf_s14 hMAR (midTriple x)
    dsimp only [α]; rw [← h11]
    rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hvb : v = bot4V
    · subst hvb
      have h0 : s bot4V = 0 := Nat.eq_zero_of_le_zero
        ((botTopC11_deg_bot_top hMAR).1 ▸ MvPolynomial.monomial_le_degreeOf bot4V hs)
      rw [h0, pow_zero, pow_zero]
    · by_cases hvt : v = top4V
      · subst hvt
        have h0 : s top4V = 0 := Nat.eq_zero_of_le_zero
          ((botTopC11_deg_bot_top hMAR).2 ▸ MvPolynomial.monomial_le_degreeOf top4V hs)
        rw [h0, pow_zero, pow_zero]
      · rw [hpoleZ_mid v hvb hvt]
  refine ⟨by rw [lowW, coeff_zero_linSer, hA_pole0], by rw [lowW, coeff_zero_linSer, hB_pole0], ?_⟩
  unfold lowQA lowW
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_divX, coeff_one_linSer,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ bot4V)]
  have hlow_bot : lowEta ηt m bot4V = t := by
    have h5 : (Fin.insertNth (α := fun _ ↦ Bool) m false bot4V : Vertex 5) = bot5 :=
      (by decide : ∀ m' : Fin 5,
        (Fin.insertNth (α := fun _ ↦ Bool) m' false bot4V : Vertex 5) = bot5) m
    dsimp only [lowEta, ηt]; rw [ite_eq_right (by decide : bot4V ≠ top4V), h5, update_self]
  have hbt : pderiv bot4V (pderiv top4V R) = botTopC11 R := rfl
  rw [hbt, hbot_p, hlow_bot]
  congr 1; exact poleCForm_update_bot5 R x_pole m η t

theorem insertNth_l0V_ne_bot5 (m : Fin 5) :
    (Fin.insertNth (α := fun _ ↦ Bool) m false l0V : Vertex 5) ≠ bot5 := by
  revert m; decide

/-- **The lower-face Möbius relation.** If the local slope `A` and constant term `B` (of
`topAt c R`) satisfy `B (p + q X_l0) = A (r + s X_l0)`, then on lower face `m`, at a good
parameter, the lower top `T_m = -qB · qA⁻¹` satisfies `(c - T_m)(p + q w) = r + s w` with `w` the
lower `l0` slot minus `U_l0`. -/
theorem lower_mobius {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hΔR : allDegDisc R = 0) {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0)
    {c p q r s : K}
    (hshape : shiftPolyBT (oneStepProfY R x 0) (topAt c R) * (C p + C q * X l0V) =
      shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R) * (C r + C s * X l0V))
    {η : Vertex 5 → K} {t : K} (ht : PolePathGood R x η t) (m : Fin 5) :
    (PowerSeries.C c + lowQB R x η t m * (lowQA R x η t m)⁻¹) *
        (PowerSeries.C p + PowerSeries.C q *
          (PowerSeries.C (poleZ (xShift0 R x 0) l0V) +
            PowerSeries.C (η (Fin.insertNth m false l0V)) * PowerSeries.X -
            PowerSeries.C (oneStepProfY R x 0 l0V))) =
      PowerSeries.C r + PowerSeries.C s *
          (PowerSeries.C (poleZ (xShift0 R x 0) l0V) +
            PowerSeries.C (η (Fin.insertNth m false l0V)) * PowerSeries.X -
            PowerSeries.C (oneStepProfY R x 0 l0V)) := by
  obtain ⟨hA0, hB0, hqA0⟩ := lowQ_facts hMAR hΔR hαx η t m
  set U := oneStepProfY R x 0
  set w := lowW R x η t m
  have hsh : ∀ P : MvPolynomial (Vertex 4) K,
      eval₂ PowerSeries.C (fun v ↦ w v - PowerSeries.C (U v)) (shiftPolyBT U P) =
        eval₂ PowerSeries.C w P := by
    intro P
    unfold shiftPolyBT
    rw [eval₂_eval₂_ps_s14]
    congr 1; funext v; simp [eval₂_add, eval₂_X, eval₂_C]
  have hev := congrArg (eval₂ PowerSeries.C (fun v ↦ w v - PowerSeries.C (U v))) hshape
  simp only [eval₂_mul, eval₂_add, eval₂_C, eval₂_X, hsh] at hev
  unfold topAt at hev
  simp only [eval₂_add, eval₂_mul, eval₂_C] at hev
  have hwl : w l0V = PowerSeries.C (poleZ (xShift0 R x 0) l0V) +
      PowerSeries.C (η (Fin.insertNth m false l0V)) * PowerSeries.X := by
    simp only [w, lowW, linSer, lowEta, ite_eq_right l0V_ne_top,
      update_of_ne (insertNth_l0V_ne_bot5 m)]
  have hAm : eval₂ PowerSeries.C w (pderiv top4V R) = PowerSeries.X * lowQA R x η t m :=
    (X_mul_divX hA0).symm
  have hBm : eval₂ PowerSeries.C w (killVarBT top4V R) = PowerSeries.X * lowQB R x η t m :=
    (X_mul_divX hB0).symm
  rw [hAm, hBm, hwl] at hev
  have hqA_ne : PowerSeries.constantCoeff (lowQA R x η t m) ≠ 0 := by rw [hqA0]; exact ht m
  have hinv : lowQA R x η t m * (lowQA R x η t m)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hqA_ne
  have hqA : lowQA R x η t m ≠ 0 := fun h ↦ hqA_ne (by rw [h, map_zero])
  set P : PowerSeries K := PowerSeries.C p + PowerSeries.C q *
    (PowerSeries.C (poleZ (xShift0 R x 0) l0V) +
      PowerSeries.C (η (Fin.insertNth m false l0V)) * PowerSeries.X - PowerSeries.C (U l0V))
  set Q : PowerSeries K := PowerSeries.C r + PowerSeries.C s *
    (PowerSeries.C (poleZ (xShift0 R x 0) l0V) +
      PowerSeries.C (η (Fin.insertNth m false l0V)) * PowerSeries.X - PowerSeries.C (U l0V))
  have key : (lowQB R x η t m + PowerSeries.C c * lowQA R x η t m) * P = lowQA R x η t m * Q := by
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := K))
    linear_combination hev
  apply mul_left_cancel₀ hqA
  linear_combination key + lowQB R x η t m * P * hinv

/-- Coefficients `0` and `1` of a power-series Möbius relation. -/
theorem ps_mobius_coeff {c p q r s z u e : K} {T : PowerSeries K}
    (h : (PowerSeries.C c + T) *
        (PowerSeries.C p + PowerSeries.C q *
          (PowerSeries.C z + PowerSeries.C e * PowerSeries.X - PowerSeries.C u)) =
      PowerSeries.C r + PowerSeries.C s *
        (PowerSeries.C z + PowerSeries.C e * PowerSeries.X - PowerSeries.C u)) :
    (c + PowerSeries.coeff 0 T) * (p + q * (z - u)) = r + s * (z - u) ∧
      (c + PowerSeries.coeff 0 T) * (q * e) + PowerSeries.coeff 1 T * (p + q * (z - u)) =
        s * e := by
  have hx1 : ∀ f : PowerSeries K, PowerSeries.coeff 1 (PowerSeries.X * f) = PowerSeries.coeff 0 f :=
    fun f ↦ PowerSeries.coeff_succ_X_mul 0 f
  have hx0 : ∀ f : PowerSeries K, PowerSeries.coeff 0 (PowerSeries.X * f) = 0 :=
    fun f ↦ PowerSeries.coeff_zero_X_mul f
  have e1 : ∀ a b : K, PowerSeries.C a + PowerSeries.C b *
      (PowerSeries.C z + PowerSeries.C e * PowerSeries.X - PowerSeries.C u) =
      PowerSeries.C (a + b * (z - u)) + PowerSeries.C (b * e) * PowerSeries.X := by
    intro a b; simp only [map_add, map_mul, map_sub]; ring
  rw [e1, e1] at h
  have hexp : ∀ a b : K, (PowerSeries.C c + T) * (PowerSeries.C a + PowerSeries.C b * PowerSeries.X)
      = PowerSeries.C a * (PowerSeries.C c + T) +
        PowerSeries.C b * (PowerSeries.X * (PowerSeries.C c + T)) := fun a b ↦ by ring
  rw [hexp] at h
  have hC0 : PowerSeries.coeff 0 (PowerSeries.C c + T) = c + PowerSeries.coeff 0 T := by
    rw [map_add, PowerSeries.coeff_C, ite_eq_left rfl]
  have hC1 : PowerSeries.coeff 1 (PowerSeries.C c + T) = PowerSeries.coeff 1 T := by
    rw [map_add, PowerSeries.coeff_C, ite_eq_right one_ne_zero, zero_add]
  have hR0 : ∀ g d : K, PowerSeries.coeff 0 (PowerSeries.C g + PowerSeries.C d * PowerSeries.X) = g := by
    intro g d
    rw [map_add, PowerSeries.coeff_C, ite_eq_left rfl, mul_comm, hx0, add_zero]
  have hR1 : ∀ g d : K, PowerSeries.coeff 1 (PowerSeries.C g + PowerSeries.C d * PowerSeries.X) = d := by
    intro g d
    rw [map_add, PowerSeries.coeff_C, ite_eq_right one_ne_zero, mul_comm, hx1, PowerSeries.coeff_C,
      ite_eq_left rfl, zero_add]
  have h0 := congrArg (PowerSeries.coeff 0) h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hx0, hC0, hR0] at h0
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hx1, hC1, hC0, hR1] at h1
  constructor
  · linear_combination h0
  · linear_combination h1

/-- The slot `0011` of the 4-cube (`faceEmb 1` of it is the vertex `01011`). -/
abbrev w0011 : Vertex 4 := ![false, false, true, true]

theorem polePathVt_one_w0011 (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K)
    (t : K) : polePathVt R x η t 1 w0011 = η (Fin.insertNth 2 false l0V) := by
  rw [polePathVt_eq_polePathPt5]
  have h3 : Cube.weight (faceEmb 1 w0011) = 3 := by decide
  have hv : faceEmb 1 w0011 = Fin.insertNth 2 false l0V := by decide
  unfold polePathPt5
  rw [h3, hv]
  simp

theorem polePathVt_one_lagW3_one (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (η : Vertex 5 → K) (t : K)
    (h1 : (fun v ↦ PowerSeries.coeff 1 (ppSer R x η t 1 v)) = polePathVt R x η t 1) :
    polePathVt R x η t 1 (lagW3 1) =
      -PowerSeries.coeff 1 (lowQB R x η t 2 * (lowQA R x η t 2)⁻¹) := by
  rw [← h1]
  have hw : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) 1 true (lagW3 1) : Vertex 5) = 4 := by
    decide
  have hm : missCoord (Fin.insertNth (α := fun _ ↦ Bool) 1 true (lagW3 1) : Vertex 5) = 2 := by
    decide
  simp only [ppSer, poleUpSer, hw, hm, lt_irrefl, dite_false, ite_true, map_sub, neg_mul,
    map_neg, PowerSeries.coeff_C]
  simp

/-- **The slot ratio.** If `B (p + q X_l0) = A (r + s X_l0)` and `Φ = p + q (Z_l0 - U_l0) ≠ 0`,
then at every good parameter the slot `1011` of face `1` (the lower top `Θ_2`) is
`λ = (q r - p s) / Φ²` times the slot `0011` (the initial value `η_{01011}`): the lower tops are
Möbius copies of the lower `l0` slots (Lemma 7 of round `20261205-O1-r2-x0-cascade-2`). -/
theorem slot_ratio [Infinite K] {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hcons : Consistent5 (polyFn R)) (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hDr_van : ∀ n < 2, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    {c p q r s : K}
    (hshape : shiftPolyBT (oneStepProfY R x 0) (topAt c R) * (C p + C q * X l0V) =
      shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R) * (C r + C s * X l0V))
    (hΦ : p + q * (poleZ (xShift0 R x 0) l0V - oneStepProfY R x 0 l0V) ≠ 0)
    {η : Vertex 5 → K} {t : K} (ht : PolePathGood R x η t) :
    polePathVt R x η t 1 (lagW3 1) =
      (q * r - p * s) / (p + q * (poleZ (xShift0 R x 0) l0V - oneStepProfY R x 0 l0V)) ^ 2 *
        polePathVt R x η t 1 w0011 := by
  obtain ⟨-, h1, -⟩ := ppSer_facts hMAR hcons hΔR hαx hAx hDr_van hinf_tau c 1 1 η t ht
  obtain ⟨hc0, hc1⟩ := ps_mobius_coeff (lower_mobius hMAR hΔR hαx hshape ht 2)
  rw [polePathVt_one_lagW3_one R x η t (h1 1), polePathVt_one_w0011]
  set Φ := p + q * (poleZ (xShift0 R x 0) l0V - oneStepProfY R x 0 l0V)
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hΦ)]
  linear_combination (-Φ) * hc1 + q * η (Fin.insertNth 2 false l0V) * hc0

/-! ### The open inputs -/

/-- **(D1) for face `1`** at `x`: the first-order upper profile `F_1 = polePathVt R x η t 1` is
dominant on its `15` non-top coordinates, i.e. no nonzero polynomial free of `X_top` vanishes at
`F_1` for every good parameter `(η, t)`. This is the informal hypothesis (D1) of Theorem C''
restricted to face `1` (summary.md section 8: `[exact]`, lemma D1 / LO-1 in cell `{1,2,3}`); it is
an explicit hypothesis here and is not proved in Lean. -/
def FaceOneDom (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Prop :=
  ∀ P ∈ supported K nonTop4,
    (∀ (η : Vertex 5 → K) (t : K), PolePathGood R x η t → eval (polePathVt R x η t 1) P = 0) →
      P = 0

/-- **Open input: FourFaceRatio (P2', objective LO-11).** At `x`, with `L` the leading form (of
degree `a`) of `∂_top R` at `U = oneStepProfY R x 0`: every homogeneous `N` of degree `k ≥ a`,
free of `X_top`, satisfying the pole-path pair identity
`N(F_i) L(F_j) = N(F_j) L(F_i)` for all faces `i, j ∈ {1, 2, 3, 4}` (`F_i = polePathVt R x η t i`)
at every good parameter, is `κ X_l0 ^ (k - a) L`.

This is the per-`J` input of Theorem C'' (summary.md section 8; LO-11, LO-12): with (D1) for faces
`1..4`, it follows from (P2') (every rational `Φ` with `Φ(F_1) = ... = Φ(F_4)` lies in `K(X_l0)`)
because `N / L` is such a `Φ` and is homogeneous of degree `k - a`. P2' is certified at the census
`J` (mod-`p` same-`Φ` certificates, `lift/results/samephi.txt`, `p2prime-census.txt`), not
symbolically for all admissible `J`. It is **not** proved here. -/
def FourFaceRatio (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (L : MvPolynomial (Vertex 4) K)
    (a : ℕ) : Prop :=
  ∀ (k : ℕ) (N : MvPolynomial (Vertex 4) K), a ≤ k → N ∈ supported K nonTop4 →
    N.IsHomogeneous k →
    (∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → ∀ (η : Vertex 5 → K) (t : K), PolePathGood R x η t →
      eval (polePathVt R x η t i) N * eval (polePathVt R x η t j) L =
        eval (polePathVt R x η t j) N * eval (polePathVt R x η t i) L) →
    ∃ κ : K, N = C κ * X l0V ^ (k - a) * L

theorem exists_good_of_faceOneDom {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hdom : FaceOneDom R x) : ∃ (η : Vertex 5 → K) (t : K), PolePathGood R x η t := by
  by_contra hno
  push Not at hno
  have h := hdom 1 (Subalgebra.one_mem _) fun η t ht ↦ absurd ht (hno η t)
  exact one_ne_zero h

/-- **The slot ratio contradicts (D1).** -/
theorem false_of_slot_ratio {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hdom : FaceOneDom R x) (lam : K)
    (h : ∀ (η : Vertex 5 → K) (t : K), PolePathGood R x η t →
      polePathVt R x η t 1 (lagW3 1) = lam * polePathVt R x η t 1 w0011) : False := by
  classical
  have hmem : (X (lagW3 1) - C lam * X w0011 : MvPolynomial (Vertex 4) K) ∈ supported K nonTop4 :=
    Subalgebra.sub_mem _ (X_mem_supported.mpr (show lagW3 1 ≠ top4V by decide))
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ lam)
        (X_mem_supported.mpr (show w0011 ≠ top4V by decide)))
  have hP := hdom _ hmem fun η t ht ↦ by
    simp only [map_sub, map_mul, eval_X, eval_C]
    rw [h η t ht, sub_self]
  have hc := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff (Finsupp.single (lagW3 1) 1)) hP
  have hne : Finsupp.single w0011 1 ≠ Finsupp.single (lagW3 1) 1 := by
    intro h'
    have := Finsupp.single_left_injective (one_ne_zero (α := ℕ)) h'
    exact absurd this (by decide)
  simp only [MvPolynomial.coeff_sub, coeff_C_mul, coeff_X', ite_eq_left rfl, ite_eq_right hne] at hc
  simp at hc

/-- **Every Möbius shape contradicts (D1)** (Lemma 7 of round `20261205-O1-r2-x0-cascade-2`). If
`B (p + q X_l0) = A (r + s X_l0)` with `(p, q) ≠ 0`, where `A`, `B` are the local `∂_top R` and
`topAt c R` at `U`, then (D1) for face `1` fails. The degenerate case `p + q (Z_l0 - U_l0) = 0`
reduces to `B = (s / q) A` (the branch `R = (X_top - κ) A`). -/
theorem false_of_mobius [Infinite K] {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R)
    (hcons : Consistent5 (polyFn R)) (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hDr_van : ∀ n < 2, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    (hdom : FaceOneDom R x) {c p q r s : K} (hpq : p ≠ 0 ∨ q ≠ 0)
    (hshape : shiftPolyBT (oneStepProfY R x 0) (topAt c R) * (C p + C q * X l0V) =
      shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R) * (C r + C s * X l0V)) : False := by
  set d := poleZ (xShift0 R x 0) l0V - oneStepProfY R x 0 l0V with hd
  by_cases hΦ : p + q * d = 0
  · obtain ⟨η, t, ht⟩ := exists_good_of_faceOneDom hdom
    obtain ⟨hc0, -⟩ := ps_mobius_coeff (lower_mobius hMAR hΔR hαx hshape ht 0)
    rw [← hd, hΦ, mul_zero] at hc0
    have hq : q ≠ 0 := by
      rintro rfl
      rcases hpq with hp | hq
      · exact hp (by simpa using hΦ)
      · exact hq rfl
    have hXd : (X l0V - C d : MvPolynomial (Vertex 4) K) ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval (fun _ ↦ d + 1)) h0
      simp at this
    have hp : p = -(q * d) := by linear_combination hΦ
    have hr : r = -(s * d) := by linear_combination -hc0
    have hBA : C q * shiftPolyBT (oneStepProfY R x 0) (topAt c R) =
        C s * shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R) := by
      apply mul_left_cancel₀ hXd
      rw [hp, hr] at hshape
      simp only [map_neg, map_mul] at hshape
      linear_combination hshape
    have hshape' : shiftPolyBT (oneStepProfY R x 0) (topAt c R) * (C 1 + C 0 * X l0V) =
        shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R) * (C (s / q) + C 0 * X l0V) := by
      have hCq : C q * C q⁻¹ = (1 : MvPolynomial (Vertex 4) K) := by
        rw [← C_mul, mul_inv_cancel₀ hq, C_1]
      rw [div_eq_mul_inv, C_mul]
      simp only [map_zero, zero_mul, add_zero, C_1, mul_one]
      linear_combination C q⁻¹ * hBA - shiftPolyBT (oneStepProfY R x 0) (topAt c R) * hCq
    exact false_of_slot_ratio hdom _ fun η t ht ↦
      slot_ratio hMAR hcons hΔR hαx hAx hDr_van hinf_tau hshape' (by simp) ht
  · exact false_of_slot_ratio hdom _ fun η t ht ↦
      slot_ratio hMAR hcons hΔR hαx hAx hDr_van hinf_tau hshape hΦ ht

/-! ### Assembly -/

/-- **The all-order cascade gives a Möbius shape.** Under the pole-path hypotheses at `x` and
`FourFaceRatio`, the local constant term `B = topAt 0 R` and slope `A = ∂_top R` at
`U = oneStepProfY R x 0` satisfy `B (p + q X_l0) = A (r + s X_l0)` with `(p, q) ≠ 0`
(Lemmas 4-6 of round `20261205-O1-r2-x0-cascade-2`, finite form of Remark L: the cascade is run
to order `a + 3 + deg A + deg B`, so no formal limit is needed). -/
theorem exists_mobius_of_fourFaceRatio [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (hcons : Consistent5 (polyFn R)) (hΔR : allDegDisc R = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hDr_van : ∀ n < 2, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    (hA_ne : pderiv top4V R ≠ 0) {a : ℕ}
    (ha : IsLeadingOrderBT (oneStepProfY R x 0) (pderiv top4V R) a)
    (hratio : FourFaceRatio R x
      (homogPartBT a (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))) a) :
    ∃ p q r s : K, (p ≠ 0 ∨ q ≠ 0) ∧
      shiftPolyBT (oneStepProfY R x 0) (topAt 0 R) * (C p + C q * X l0V) =
        shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R) * (C r + C s * X l0V) := by
  classical
  set U := oneStepProfY R x 0
  set A := shiftPolyBT U (pderiv top4V R) with hA_def
  set B := shiftPolyBT U (topAt 0 R) with hB_def
  have hAv : VanBelow a A := ha.2
  have hMA0 : R.degreeOf top4V ≤ 1 := hMAR top4V
  have hXmem : (X l0V : MvPolynomial (Vertex 4) K) ∈ supported K nonTop4 :=
    X_mem_supported.mpr l0V_ne_top
  have hAmem : A ∈ supported K nonTop4 :=
    shiftPolyBT_mem_supported U (pderiv_top_mem_supported hMA0)
  have hBmem : B ∈ supported K nonTop4 :=
    shiftPolyBT_mem_supported U (topAt_mem_supported hMA0 0)
  have hNmem : ∀ G : Polynomial K, cascN l0V a A B G ∈ supported K nonTop4 := by
    intro G
    have hG : Polynomial.aeval (X l0V : MvPolynomial (Vertex 4) K) G ∈ supported K nonTop4 := by
      have := (Polynomial.aeval (⟨X l0V, hXmem⟩ : supported K nonTop4) G).2
      rwa [Polynomial.aeval_subalgebra_coe] at this
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hXmem a) hBmem)
      (Subalgebra.mul_mem _ hG hAmem)
  have hcasc : ∀ (G : Polynomial K) (k : ℕ), a ≤ k → VanBelow k (cascN l0V a A B G) →
      ∃ κ : K, homogPartBT k (cascN l0V a A B G) = C κ * X l0V ^ (k - a) * homogPartBT a A := by
    intro G k hak hk
    exact hratio k _ hak (homogPartBT_mem_supported k (hNmem G)) (homogPartBT_isHomogeneous k _)
      fun i j hi hj η t ht ↦
        polePath_eval_pair_cascN hMAR hcons hΔR hαx hAx hDr_van hinf_tau 0 hAv hk hi hj η t ht
  obtain ⟨G, hG⟩ := cascade_exists hAv hcasc (3 + A.totalDegree + B.totalDegree)
  have hAl : A.degreeOf l0V ≤ 1 :=
    degreeOf_shiftPolyBT_le_aw3 U (degreeOf_pderiv_le_of_le_one (hMAR l0V))
  have hBl : B.degreeOf l0V ≤ 1 :=
    degreeOf_shiftPolyBT_le_aw3 U (isMultiAffine_topAtPoly hMAR 0 l0V)
  have hA0 : A ≠ 0 := shiftPolyBT_ne_zero U hA_ne
  refine exists_mobius_of_cascade (a := a) hAl hBl hA0 (G := G) ?_
  rwa [show a + 3 + A.totalDegree + B.totalDegree = a + (3 + A.totalDegree + B.totalDegree) by
    omega]

/-- **Theorem C'' (Lean form, at one base point `x`).** A multiaffine Consistent5 `R` with
`∂_top R ≠ 0`, at a base point `x` where the `r = 2` pole path exists (the hypotheses of
`polePath_eval_pair_r2`), cannot satisfy both `FourFaceRatio` (P2') and (D1) for face `1`.
No irreducibility, no `(G)` (`X_l0 ∤ L`), no `a ≥ 1`, and nothing about face `0` is used. -/
theorem false_of_fourFaceRatio [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMAR : IsMultiAffine R) (hcons : Consistent5 (polyFn R)) (hΔR : allDegDisc R = 0)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hDr_van : ∀ n < 2, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    (hA_ne : pderiv top4V R ≠ 0) {a : ℕ}
    (ha : IsLeadingOrderBT (oneStepProfY R x 0) (pderiv top4V R) a)
    (hratio : FourFaceRatio R x
      (homogPartBT a (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))) a)
    (hdom : FaceOneDom R x) : False := by
  obtain ⟨p, q, r, s, hpq, hshape⟩ :=
    exists_mobius_of_fourFaceRatio hMAR hcons hΔR hαx hAx hDr_van hinf_tau hA_ne ha hratio
  exact false_of_mobius hMAR hcons hΔR hαx hAx hDr_van hinf_tau hdom hpq hshape

/-- **DPV at `r ≥ 2` modulo FourFaceRatio and (D1).** A `DoublePoleVanishData` polynomial with
`2 ≤ globalMinOrderBT (dpvCandR h)` does not exist if, at every `x` off a nonzero polynomial,
(D1) holds for face `1` and `FourFaceRatio` (P2') holds for the leading form of `∂_top R` at
`U = oneStepProfY R x 0`. These two are the only open inputs; compare `false_of_dpvR2RatioLemma`,
`false_of_pairDom`, `false_of_pairDom123_faceZero`. -/
theorem false_of_dpvR2_fourFaceRatio [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h))
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      FaceOneDom (complementPoly Q) x ∧
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q)) a →
        FourFaceRatio (complementPoly Q) x
          (homogPartBT a (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
            (pderiv top4V (complementPoly Q)))) a) :
    False := by
  classical
  obtain ⟨F₁, hF₁, hF₁x⟩ := hgen
  obtain ⟨hMA, hcons, hΔ, -, -, -, F₂, hF₂, hF₂x⟩ := dpv_polePath_hyps_generic h hr2
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hF₁ hF₂)
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hdom, hratio⟩ := hF₁x x hx.1
  obtain ⟨hαx, hAx, -, hDr, hinf⟩ := hF₂x x hx.2
  have hA_ne := pderiv_top4V_ne_zero_of_fullSupport (dpvCandR h).multiAffine
    (dpvCandR h).fullSupport
  have hexA : ∃ n : ℕ, homogPartBT n (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
      (pderiv top4V (complementPoly Q))) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero _ hA_ne)
  have hL : IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
      (pderiv top4V (complementPoly Q)) (Nat.find hexA) :=
    ⟨Nat.find_spec hexA, fun n hn ↦ by by_contra hne; exact Nat.find_min hexA hn hne⟩
  exact false_of_fourFaceRatio hMA hcons hΔ hαx hAx hDr hinf hA_ne hL (hratio _ hL) hdom

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
