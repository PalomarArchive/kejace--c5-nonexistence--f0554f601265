module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.AllDeadI1
public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3WallZeroRev

/-!
# Regime `I₁`: Theorem G of lane L8y and the reversal step (`RegimeI1Empty`)

Dossier `docs/conjectures/o1-level-inf-l8y.md`, §2e.

* `wronskianSub_w1Sub1_eq_zero_of_jet` (**Theorem G**, pure multiaffine algebra): if `P` is multiaffine,
  vanishes identically on `T₀ = {u₁ = u₂ = u₃}` and on `T_low = {u₀ = u₁ = u₂}`, and its first jets
  `M₂ = ∂_{u₂}P|_{T₀}`, `M₃ = ∂_{u₃}P|_{T₀}` are proportional on `T₀` (`rename tripleCollapse (jetBracket P) = 0`),
  then `W_{u₁}(P) = 0`.
* `tripleLowZero_of_tripleZero_revDirPoly`: `P ≡ 0` on `T_low` iff `revDirPoly P ≡ 0` on `T₀` (one direction).
* `inRegimeI1_revDirPoly`: direction reversal preserves Regime `I₁`.
* `gapRegimeI1_of_hypTripleDeadY0Zero_of_jet` (**Theorem H**, the chain): Regime `I₁` is empty given
  Theorem A⁺⁺ (`HypTripleDeadY0Zero K`) and Theorem F.1 (proportional jets on `T₀` when `P ≡ 0` on `T₀`),
  passed as hypotheses.

The pointwise algebra (`Aff4`, `Aff4.normalForm`, `theoremG_core`) works for functions of four
variables that are affine in each: the corner values are the coordinates, vanishing on `T₀` and on
`T_low` leaves five parameters, and `(y₀ - y₃) W(y) = (y₀ - y₂)(y₂ - y₃) H(y₀, y₃)` with `H` the jet
bracket (exact; found and checked with `scripts/cas/o1-l8y/check_theorem_g.py`'s normal form).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section RegimeI1EmptyAlg

variable {K : Type*} [Field K]

/-! ## 1. Pointwise algebra -/


/-- A function of four variables that is affine in each variable. -/
structure Aff4 (f : K → K → K → K → K) : Prop where
  h0 : ∀ a b c d, f a b c d = f 0 b c d + a * (f 1 b c d - f 0 b c d)
  h1 : ∀ a b c d, f a b c d = f a 0 c d + b * (f a 1 c d - f a 0 c d)
  h2 : ∀ a b c d, f a b c d = f a b 0 d + c * (f a b 1 d - f a b 0 d)
  h3 : ∀ a b c d, f a b c d = f a b c 0 + d * (f a b c 1 - f a b c 0)

theorem Aff4.expand {f : K → K → K → K → K} (hf : Aff4 f) (y0 y1 y2 y3 : K) :
    f y0 y1 y2 y3 =
      f 0 0 0 0 * ((1 - y0))*((1 - y1))*((1 - y2))*((1 - y3)) +
      f 0 0 0 1 * ((1 - y0))*((1 - y1))*((1 - y2))*(y3) +
      f 0 0 1 0 * ((1 - y0))*((1 - y1))*(y2)*((1 - y3)) +
      f 0 0 1 1 * ((1 - y0))*((1 - y1))*(y2)*(y3) +
      f 0 1 0 0 * ((1 - y0))*(y1)*((1 - y2))*((1 - y3)) +
      f 0 1 0 1 * ((1 - y0))*(y1)*((1 - y2))*(y3) +
      f 0 1 1 0 * ((1 - y0))*(y1)*(y2)*((1 - y3)) +
      f 0 1 1 1 * ((1 - y0))*(y1)*(y2)*(y3) +
      f 1 0 0 0 * (y0)*((1 - y1))*((1 - y2))*((1 - y3)) +
      f 1 0 0 1 * (y0)*((1 - y1))*((1 - y2))*(y3) +
      f 1 0 1 0 * (y0)*((1 - y1))*(y2)*((1 - y3)) +
      f 1 0 1 1 * (y0)*((1 - y1))*(y2)*(y3) +
      f 1 1 0 0 * (y0)*(y1)*((1 - y2))*((1 - y3)) +
      f 1 1 0 1 * (y0)*(y1)*((1 - y2))*(y3) +
      f 1 1 1 0 * (y0)*(y1)*(y2)*((1 - y3)) +
      f 1 1 1 1 * (y0)*(y1)*(y2)*(y3) := by
  rw [hf.h0 y0, hf.h1 0 y1, hf.h1 1 y1, hf.h2 0 0 y2, hf.h2 0 1 y2, hf.h2 1 0 y2, hf.h2 1 1 y2,
    hf.h3 0 0 0 y3, hf.h3 0 0 1 y3, hf.h3 0 1 0 y3, hf.h3 0 1 1 y3, hf.h3 1 0 0 y3,
    hf.h3 1 0 1 y3, hf.h3 1 1 0 y3, hf.h3 1 1 1 y3]
  ring

private theorem two_points {τ σ : K} (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1) (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hτσ : τ ≠ σ) {R S : K}
    (k1 : τ * (1 - τ) ^ 2 * R + τ ^ 2 * (1 - τ) * S = 0)
    (k2 : σ * (1 - σ) ^ 2 * R + σ ^ 2 * (1 - σ) * S = 0) : R = 0 ∧ S = 0 := by
  have hτ1' : (1 - τ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ1)
  have hσ1' : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ1)
  have hd : τ * (1 - τ) * (σ * (1 - σ)) * (σ - τ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hτ0 hτ1') (mul_ne_zero hσ0 hσ1'))
      (sub_ne_zero.mpr (Ne.symm hτσ))
  constructor
  · have h : τ * (1 - τ) * (σ * (1 - σ)) * (σ - τ) * R = 0 := by
      linear_combination (σ * σ * (1 - σ)) * k1 - (τ * τ * (1 - τ)) * k2
    exact (mul_eq_zero.mp h).resolve_left hd
  · have h : τ * (1 - τ) * (σ * (1 - σ)) * (σ - τ) * S = 0 := by
      linear_combination (-(σ * (1 - σ) * (1 - σ))) * k1 + (τ * (1 - τ) * (1 - τ)) * k2
    exact (mul_eq_zero.mp h).resolve_left hd

/-- **Normal form.** An affine-in-each-variable function vanishing on `T₀ = {y₁ = y₂ = y₃}` and on
`T_low = {y₀ = y₁ = y₂}` is `NF(p; y)` for five parameters. -/
theorem Aff4.normalForm [Infinite K] {f : K → K → K → K → K} (hf : Aff4 f)
    (hT0 : ∀ s t, f s t t t = 0) (hTL : ∀ t s, f t t t s = 0) :
    ∃ p1 p2 p3 p4 p5 : K, ∀ y0 y1 y2 y3,
      f y0 y1 y2 y3 =
        p1 * (y0*y1*y3 - y0*y1 - y0*y2*y3 + y0*y2 - y1*y3 + y1 + y2*y3 - y2) +
        p2 * (-y0*y1*y3 + y0*y2*y3 + y1*y3 - y2*y3) +
        p3 * (y0*y1*y3 - y0*y2*y3 + y0*y2 - y0*y3 - y1*y2 + y2*y3) +
        p4 * (y0*y1 - y0*y3 - y1*y2 + y2*y3) +
        p5 * (y0*y1*y3 - y0*y2*y3) := by
  classical
  obtain ⟨τ, hτ⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  obtain ⟨σ, hσ⟩ := Infinite.exists_notMem_finset ({0, 1, τ} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hτ hσ
  obtain ⟨hτ0, hτ1⟩ := hτ
  obtain ⟨hσ0, hσ1, hστ⟩ := hσ
  have z0000 := hT0 0 0
  have z0111 := hT0 0 1
  have z1000 := hT0 1 0
  have z1111 := hT0 1 1
  have z0001 := hTL 0 1
  have z1110 := hTL 1 0
  have a1 := hT0 0 τ
  have a2 := hT0 0 σ
  have b1 := hT0 1 τ
  have b2 := hT0 1 σ
  have c1 := hTL τ 0
  have c2 := hTL σ 0
  rw [hf.expand] at a1 a2 b1 b2 c1 c2
  rw [z0000, z0111, z1000, z1111, z0001, z1110] at a1 a2 b1 b2 c1 c2
  obtain ⟨R1, S⟩ := two_points hτ0 hτ1 hσ0 hσ1 (Ne.symm hστ)
    (R := f 0 0 1 0 + f 0 1 0 0) (S := f 0 0 1 1 + f 0 1 0 1 + f 0 1 1 0)
    (by linear_combination a1) (by linear_combination a2)
  obtain ⟨-, R3⟩ := two_points hτ0 hτ1 hσ0 hσ1 (Ne.symm hστ)
    (R := f 0 0 1 0 + f 0 1 0 0) (S := f 0 1 1 0 + f 1 0 1 0 + f 1 1 0 0)
    (by linear_combination c1) (by linear_combination c2)
  obtain ⟨R4, R5⟩ := two_points hτ0 hτ1 hσ0 hσ1 (Ne.symm hστ)
    (R := f 1 0 0 1 + f 1 0 1 0 + f 1 1 0 0) (S := f 1 0 1 1 + f 1 1 0 1)
    (by linear_combination b1) (by linear_combination b2)
  refine ⟨f 0 1 0 0, f 0 1 0 1, f 1 0 1 0, f 1 1 0 0, f 1 1 0 1, fun y0 y1 y2 y3 ↦ ?_⟩
  rw [hf.expand y0 y1 y2 y3, z0000, z0111, z1000, z1111, z0001, z1110]
  linear_combination ((1 - y0)*(1 - y1)*y2*(1 - y3)) * R1 +
    ((1 - y0)*(1 - y1)*y2*y3) * (S - R3) + ((1 - y0)*y1*y2*(1 - y3)) * R3 +
    (y0*(1 - y1)*(1 - y2)*y3) * R4 + (y0*(1 - y1)*y2*y3) * R5


/-- **Theorem G, pointwise.** -/
theorem theoremG_core [Infinite K] {fa fb : K → K → K → K → K} (ha : Aff4 fa) (hb : Aff4 fb)
    (hT0a : ∀ s t, fa s t t t = 0) (hTLa : ∀ t s, fa t t t s = 0)
    (hT0b : ∀ s t, fb s t t t = 0) (hTLb : ∀ t s, fb t t t s = 0)
    (hH : ∀ s t, (fa s t 1 t - fa s t 0 t) * (fb s t t 1 - fb s t t 0) -
      (fb s t 1 t - fb s t 0 t) * (fa s t t 1 - fa s t t 0) = 0)
    {y0 y1 y2 y3 : K} (hy : y0 ≠ y3) :
    (fa y0 1 y2 y3 - fa y0 0 y2 y3) * fb y0 y1 y2 y3 -
      fa y0 y1 y2 y3 * (fb y0 1 y2 y3 - fb y0 0 y2 y3) = 0 := by
  obtain ⟨p1, p2, p3, p4, p5, hp⟩ := ha.normalForm hT0a hTLa
  obtain ⟨q1, q2, q3, q4, q5, hq⟩ := hb.normalForm hT0b hTLb
  have h := hH y0 y3
  simp only [hp, hq] at h ⊢
  apply (mul_eq_zero.mp (?_ : (y0 - y3) * _ = 0)).resolve_left (sub_ne_zero.mpr hy)
  linear_combination (y0 - y2) * (y2 - y3) * h


end RegimeI1EmptyAlg

section RegimeI1EmptyPoly

variable {K : Type*} [Field K]

/-! ## 2. Evaluation on the four weight-1 coordinates -/

/-- `g` with the weight-1 coordinates `u₀, u₁, u₂, u₃` replaced. -/
private def upd4 (g : NonTop4 → K) (y0 y1 y2 y3 : K) : NonTop4 → K :=
  update (update (update (update g (w1Sub 0) y0) (w1Sub 1) y1) (w1Sub 2) y2) (w1Sub 3) y3

private theorem w1Sub_ne : w1Sub 0 ≠ w1Sub 1 ∧ w1Sub 0 ≠ w1Sub 2 ∧ w1Sub 0 ≠ w1Sub 3 ∧
    w1Sub 1 ≠ w1Sub 2 ∧ w1Sub 1 ≠ w1Sub 3 ∧ w1Sub 2 ≠ w1Sub 3 := by decide

omit [Field K] in
private theorem upd4_apply (g : NonTop4 → K) (y0 y1 y2 y3 : K) (v : NonTop4) :
    upd4 g y0 y1 y2 y3 v = if v = w1Sub 3 then y3 else if v = w1Sub 2 then y2 else
      if v = w1Sub 1 then y1 else if v = w1Sub 0 then y0 else g v := by
  simp only [upd4, update_apply]

omit [Field K] in
private theorem upd4_self (g : NonTop4 → K) :
    upd4 g (g (w1Sub 0)) (g (w1Sub 1)) (g (w1Sub 2)) (g (w1Sub 3)) = g := by
  funext v; rw [upd4_apply]; split_ifs <;> simp_all

omit [Field K] in
private theorem upd4_upd0 (g : NonTop4 → K) (a b c d y : K) :
    update (upd4 g a b c d) (w1Sub 0) y = upd4 g y b c d := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := w1Sub_ne
  funext v; rw [update_apply, upd4_apply, upd4_apply]; split_ifs <;> simp_all

omit [Field K] in
private theorem upd4_upd1 (g : NonTop4 → K) (a b c d y : K) :
    update (upd4 g a b c d) (w1Sub 1) y = upd4 g a y c d := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := w1Sub_ne
  funext v; rw [update_apply, upd4_apply, upd4_apply]; split_ifs <;> simp_all

omit [Field K] in
private theorem upd4_upd2 (g : NonTop4 → K) (a b c d y : K) :
    update (upd4 g a b c d) (w1Sub 2) y = upd4 g a b y d := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := w1Sub_ne
  funext v; rw [update_apply, upd4_apply, upd4_apply]; split_ifs <;> simp_all

omit [Field K] in
private theorem upd4_upd3 (g : NonTop4 → K) (a b c d y : K) :
    update (upd4 g a b c d) (w1Sub 3) y = upd4 g a b c y := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := w1Sub_ne
  funext v; rw [update_apply, upd4_apply, upd4_apply]; split_ifs <;> simp_all

private theorem tripleCollapse_cases (v : NonTop4) :
    tripleCollapse v = v ∨
      (tripleCollapse v = w1Sub 1 ∧ (v = w1Sub 1 ∨ v = w1Sub 2 ∨ v = w1Sub 3)) := by
  revert v; decide

private theorem tripleCollapseLow_cases (v : NonTop4) :
    tripleCollapseLow v = v ∨
      (tripleCollapseLow v = w1Sub 0 ∧ (v = w1Sub 0 ∨ v = w1Sub 1 ∨ v = w1Sub 2)) := by
  revert v; decide

omit [Field K] in
private theorem upd4_comp_tripleCollapse (g : NonTop4 → K) (s t : K) :
    upd4 g s t t t ∘ tripleCollapse = upd4 g s t t t := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := w1Sub_ne
  funext v
  rcases tripleCollapse_cases v with h | ⟨h, hv⟩
  · rw [comp_apply, h]
  · rw [comp_apply, h]
    rcases hv with rfl | rfl | rfl <;> simp only [upd4_apply] <;> simp_all

omit [Field K] in
private theorem upd4_comp_tripleCollapseLow (g : NonTop4 → K) (s t : K) :
    upd4 g t t t s ∘ tripleCollapseLow = upd4 g t t t s := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := w1Sub_ne
  funext v
  rcases tripleCollapseLow_cases v with h | ⟨h, hv⟩
  · rw [comp_apply, h]
  · rw [comp_apply, h]
    rcases hv with rfl | rfl | rfl <;> simp only [upd4_apply] <;> simp_all

private theorem eval_update_affine {Q : MvPolynomial NonTop4 K} {i : NonTop4} (hQ : Q.degreeOf i ≤ 1)
    (f : NonTop4 → K) (y : K) :
    eval (update f i y) Q =
      eval (update f i 0) Q + y * (eval (update f i 1) Q - eval (update f i 0) Q) := by
  classical
  have e1 := eval_update_of_degreeOf_le_one hQ f y
  have e2 := eval_update_of_degreeOf_le_one hQ f 1
  rw [e1, e2]; ring

private theorem eval_pderiv_affine {Q : MvPolynomial NonTop4 K} {i : NonTop4} (hQ : Q.degreeOf i ≤ 1)
    (f : NonTop4 → K) :
    eval f (pderiv i Q) = eval (update f i 1) Q - eval (update f i 0) Q := by
  classical
  have e2 := eval_update_of_degreeOf_le_one hQ f 1
  rw [e2]; ring

/-- The four-variable function of a polynomial on the weight-1 coordinates. -/
private def fn4 (Q : MvPolynomial NonTop4 K) (g : NonTop4 → K) : K → K → K → K → K :=
  fun a b c d ↦ eval (upd4 g a b c d) Q

private theorem aff4_fn4 {Q : MvPolynomial NonTop4 K} (hQ : ∀ v, Q.degreeOf v ≤ 1)
    (g : NonTop4 → K) : Aff4 (fn4 Q g) where
  h0 a b c d := by
    simp only [fn4]; rw [← upd4_upd0 g 0 b c d a, eval_update_affine (hQ _), upd4_upd0, upd4_upd0]
  h1 a b c d := by
    simp only [fn4]; rw [← upd4_upd1 g a 0 c d b, eval_update_affine (hQ _), upd4_upd1, upd4_upd1]
  h2 a b c d := by
    simp only [fn4]; rw [← upd4_upd2 g a b 0 d c, eval_update_affine (hQ _), upd4_upd2, upd4_upd2]
  h3 a b c d := by
    simp only [fn4]; rw [← upd4_upd3 g a b c 0 d, eval_update_affine (hQ _), upd4_upd3, upd4_upd3]

/-! ## 3. Theorem G -/

/-- The jet bracket `[M₂, M₃] = ∂_{u₂}A ∂_{u₃}B - ∂_{u₂}B ∂_{u₃}A`; its restriction to `T₀` vanishes
iff the first jets `M₂, M₃` of `P` along `T₀` are proportional. -/
def jetBracket (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K :=
  pderiv (w1Sub 2) (topASub P) * pderiv (w1Sub 3) (topBSub P) -
    pderiv (w1Sub 2) (topBSub P) * pderiv (w1Sub 3) (topASub P)

/-- **Theorem G (lane L8y, §2e).** A multiaffine `P` that vanishes identically on `T₀` and on
`T_low = {u₀ = u₁ = u₂}`, and whose first jets `M₂, M₃` along `T₀` are proportional, has
`W_{u₁}(P) = 0`. -/
theorem wronskianSub_w1Sub1_eq_zero_of_jet [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hT : TripleZero P)
    (hL : rename tripleCollapseLow (topASub P) = 0 ∧ rename tripleCollapseLow (topBSub P) = 0)
    (hJ : rename tripleCollapse (jetBracket P) = 0) :
    wronskianSub P (w1Sub 1) = 0 := by
  have hA : ∀ v, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hB : ∀ v, (topBSub P).degreeOf v ≤ 1 := fun v ↦ degreeOf_restrictNonTop_le hMA v
  have hq : (X (w1Sub 0) - X (w1Sub 3) : MvPolynomial NonTop4 K) ≠ 0 :=
    sub_ne_zero.mpr ((X_injective (σ := NonTop4) (R := K)).ne (by decide))
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hq fun g hg ↦ ?_
  simp only [map_sub, eval_X] at hg
  have hy : g (w1Sub 0) ≠ g (w1Sub 3) := sub_ne_zero.mp hg
  have hT0 : ∀ (Q : MvPolynomial NonTop4 K), rename tripleCollapse Q = 0 →
      ∀ s t, fn4 Q g s t t t = 0 := by
    intro Q hQ s t
    simp only [fn4]
    rw [← upd4_comp_tripleCollapse g s t, ← eval_rename, hQ, map_zero]
  have hTL : ∀ (Q : MvPolynomial NonTop4 K), rename tripleCollapseLow Q = 0 →
      ∀ t s, fn4 Q g t t t s = 0 := by
    intro Q hQ t s
    simp only [fn4]
    rw [← upd4_comp_tripleCollapseLow g s t, ← eval_rename, hQ, map_zero]
  have hH : ∀ s t, (fn4 (topASub P) g s t 1 t - fn4 (topASub P) g s t 0 t) *
      (fn4 (topBSub P) g s t t 1 - fn4 (topBSub P) g s t t 0) -
      (fn4 (topBSub P) g s t 1 t - fn4 (topBSub P) g s t 0 t) *
      (fn4 (topASub P) g s t t 1 - fn4 (topASub P) g s t t 0) = 0 := by
    intro s t
    have h := congrArg (MvPolynomial.eval (upd4 g s t t t)) hJ
    rw [eval_rename, upd4_comp_tripleCollapse, map_zero, jetBracket] at h
    simp only [map_sub, map_mul, eval_pderiv_affine (hA _), eval_pderiv_affine (hB _),
      upd4_upd2, upd4_upd3] at h
    simpa only [fn4] using h
  have key := theoremG_core (aff4_fn4 hA g) (aff4_fn4 hB g) (hT0 _ hT.1) (hTL _ hL.1)
    (hT0 _ hT.2) (hTL _ hL.2) hH (y1 := g (w1Sub 1)) (y2 := g (w1Sub 2)) hy
  rw [wronskianSub]
  conv_lhs => rw [← upd4_self g]
  simp only [map_sub, map_mul, eval_pderiv_affine (hA _), eval_pderiv_affine (hB _), upd4_upd1]
  simpa only [fn4] using key

/-! ## 4. Direction reversal -/

/-- Direction reversal preserves Regime `I₁` (`D = {u₀ = u₁ = u₂ = u₃}` is reversal invariant). -/
theorem inRegimeI1_revDirPoly {P : MvPolynomial (Vertex 4) K} (hI1 : InRegimeI1 P) :
    InRegimeI1 (OneStep.revDirPoly P) := by
  intro x hx
  rw [OneStep.eval_revDirPoly]
  refine hI1 _ fun v hv ↦ ?_
  have h1 : Cube.weight (OneStep.revVertex v) = 1 := by rw [OneStep.weight_revVertex]; exact hv
  have h2 : Cube.weight (OneStep.revVertex ![true, false, false, false]) = 1 := by decide
  rw [hx _ h1, hx _ h2]

/-- The collapse `{u₀ = u₁ = u₂}` with representative `u₂`. -/
private def tripleCollapseLowRev' (v : NonTop4) : NonTop4 :=
  revNonTop4 (tripleCollapse (revNonTop4 v))

private theorem tripleCollapse_comp_rev' :
    tripleCollapse ∘ revNonTop4 = revNonTop4 ∘ tripleCollapseLowRev' := by
  funext v; simp only [Function.comp_apply, tripleCollapseLowRev', revNonTop4_involutive]

private theorem tripleCollapseLow_comp_rev' :
    tripleCollapseLow ∘ tripleCollapseLowRev' = tripleCollapseLow := by
  funext v; revert v; decide

private theorem rename_low_eq_zero {Q : MvPolynomial NonTop4 K}
    (h : rename tripleCollapse (rename revNonTop4 Q) = 0) : rename tripleCollapseLow Q = 0 := by
  rw [rename_rename, tripleCollapse_comp_rev', ← rename_rename] at h
  have h' : rename tripleCollapseLowRev' Q = 0 :=
    (rename_injective _ revNonTop4_injective) (by rw [h, map_zero])
  rw [← tripleCollapseLow_comp_rev', ← rename_rename, h', map_zero]

/-- `revDirPoly P ≡ 0` on `T₀` means `P ≡ 0` on `T_low = {u₀ = u₁ = u₂}`. -/
theorem tripleLowZero_of_tripleZero_revDirPoly {P : MvPolynomial (Vertex 4) K}
    (h : TripleZero (OneStep.revDirPoly P)) :
    rename tripleCollapseLow (topASub P) = 0 ∧ rename tripleCollapseLow (topBSub P) = 0 := by
  obtain ⟨hA, hB⟩ := h
  rw [topASub_revDirPoly] at hA
  rw [topBSub_revDirPoly] at hB
  exact ⟨rename_low_eq_zero hA, rename_low_eq_zero hB⟩

/-! ## 5. Theorem H: the chain -/

/-- **Theorem H (lane L8y, §2e), the chain.** Regime `I₁` is empty, given Theorem A⁺⁺
(`HypTripleDeadY0Zero K`: `y₀` dead on `T₀` forces `P ≡ 0` on `T₀`) and Theorem F.1 (`P ≡ 0` on `T₀`
forces proportional first jets `M₂, M₃` on `T₀`), both passed as hypotheses. The remaining steps
(`y₀` dead on `T₀` in Regime `I₁`, reversal, Theorem G, `W_{u₁}(P) ≠ 0`) are kernel-checked. -/
theorem gapRegimeI1_of_hypTripleDeadY0Zero_of_jet [Infinite K] (HA : HypTripleDeadY0Zero K)
    (HF : ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → TripleZero P →
      rename tripleCollapse (jetBracket P) = 0) :
    GapRegimeI1 K := by
  intro P h hI1
  have hT := tripleZero_of_inRegimeI1_of_hypTripleDeadY0Zero HA h hI1
  have hT' := tripleZero_of_inRegimeI1_of_hypTripleDeadY0Zero HA
    (allDegCandidate_revDirPoly h) (inRegimeI1_revDirPoly hI1)
  exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine (w1Sub 1)
    (wronskianSub_w1Sub1_eq_zero_of_jet h.multiAffine hT
      (tripleLowZero_of_tripleZero_revDirPoly hT') (HF P h hT))

end RegimeI1EmptyPoly

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
