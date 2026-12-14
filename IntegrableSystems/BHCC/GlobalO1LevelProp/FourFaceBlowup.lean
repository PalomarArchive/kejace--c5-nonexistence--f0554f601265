module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.TriangularBlowup

/-!
# Master 4-Face `SmoothRat` Blowup Engine (`FourFaceBlowup.lean`)

Zero `sorry`, zero `native_decide`, zero custom axioms!

Provides the unified 4-face decoupled `SmoothRat` blowup engine for BOTH `k_up = 0` and `k_up = 2`
(handling BOTH Stage 1 `w1 = x₁, w2 = x₂ + ε de` and Stage 2 `w1 = x₁ + ε dv, e_{k_up,*} free`
via a single parameterized engine using the exact `solveWronskian` identity:
  `β_m * B = (∂_m B) * A + solveWronskian P (lagW3 m)`),
together with complete pure-kernel exclusions of:
- `not_topProp_order1` (ALL order-1 exact-top-proportional strata),
- `not_hC3_nonProp` (ALL `hC3` non-proportional strata),
- `not_hC4_of_allDegCandidate` (ALL `hC4` strata for all `q : Fin 4`)!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

section WronskianSmoothRat

/-! ## Section 1: The `solveWronskian` Identity & Order-`k` `SmoothRat` Toolkit -/

variable {K : Type*} [fieldK : Field K]

/-- Weight-1 pin set `F_w1 := {.inl 0, .inl 1, .inl 2, .inl 3}` (all four weight-1 vertices equal to `x₁`,
all six weight-2 and all four weight-3 vertices FREE). -/
def F_w1 : Finset V10 := {.inl 0, .inl 1, .inl 2, .inl 3}

lemma pinValid_F_w1 : PinValid F_w1 := by unfold PinValid F_w1; decide

include fieldK in
lemma pinProfile_F_w1_eq (x₁ x₂ : K) (a : Vertex 4 → K) (v : Vertex 4) :
    pinProfile F_w1 x₁ x₂ a v = if Cube.weight v = 1 then x₁ else a v := by
  unfold pinProfile F_w1
  revert v; intro v
  have hcase : (Cube.weight v = 1 ∧ ∃ j : Fin 4, v10OfVertex v = some (.inl j)) ∨
      (Cube.weight v ≠ 1 ∧ (v10OfVertex v = none ∨ ∃ s : Fin 6, v10OfVertex v = some (.inr s))) := by
    revert v; decide
  rcases hcase with ⟨hw1, j, hj⟩ | ⟨hw1, hnone | ⟨s, hs⟩⟩
  · rw [hj, ite_eq_left hw1]; dsimp only
    have hmem : (Sum.inl j : V10) ∈ ({.inl 0, .inl 1, .inl 2, .inl 3} : Finset V10) := by
      fin_cases j <;> decide
    rw [ite_eq_left hmem]
  · rw [hnone, ite_eq_right hw1]
  · rw [hs, ite_eq_right hw1]; dsimp only
    have hnot : (Sum.inr s : V10) ∉ ({.inl 0, .inl 1, .inl 2, .inl 3} : Finset V10) := by simp
    rw [ite_eq_right hnot]

/-- Evaluation invariance when `Q.degreeOf v₀ = 0`. -/
lemma eval_update_of_degreeOf_zero' {σ : Type*} {Q : MvPolynomial σ K} {v₀ : σ} [DecidableEq σ]
    (h0 : Q.degreeOf v₀ = 0) (f : σ → K) (c : K) :
    eval (Function.update f v₀ c) Q = eval f Q := by
  have h1 := eval_update_of_degreeOf_le_one (by rw [h0]; omega) f c
  have h2 := eval_update_of_degreeOf_le_one (by rw [h0]; omega) f (f v₀)
  rw [Function.update_eq_self] at h2
  have hp0 : pderiv v₀ Q = 0 :=
    pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr h0)
  rw [hp0, map_zero] at h1 h2; linear_combination h1 - h2

/-- `pderiv v Q` has `degreeOf v = 0` whenever `Q.degreeOf v ≤ 1`. -/
lemma degreeOf_pderiv_self_zero {σ : Type*} {Q : MvPolynomial σ K} {v : σ}
    (hMA : Q.degreeOf v ≤ 1) : (pderiv v Q).degreeOf v = 0 := by
  rw [degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun s hs ↦ ?_
  have hm : s + Finsupp.single v 1 ∈ Q.support := by
    rw [mem_support_iff] at hs ⊢; rw [coeff_pderiv] at hs; exact left_ne_zero_of_mul hs
  have hle := (monomial_le_degreeOf v hm).trans hMA
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega

/-- `solveWronskian P v₀` is independent of `v₀` on evaluations! -/
lemma eval_update_solveWronskian_self {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (v₀ : Vertex 4) (f : Vertex 4 → K) (c : K) :
    eval (Function.update f v₀ c) (solveWronskian P v₀) = eval f (solveWronskian P v₀) := by
  have hMA_B := isMultiAffine_topFreeB hMA v₀
  have hMA_A := isMultiAffine_pderiv_top4V hMA v₀
  have hB1 := eval_update_of_degreeOf_le_one hMA_B f c
  have hB2 := eval_update_of_degreeOf_le_one hMA_B f (f v₀); rw [Function.update_eq_self] at hB2
  have hA1 := eval_update_of_degreeOf_le_one hMA_A f c
  have hA2 := eval_update_of_degreeOf_le_one hMA_A f (f v₀); rw [Function.update_eq_self] at hA2
  have hdB := eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero hMA_B) f c
  have hdA := eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero hMA_A) f c
  unfold solveWronskian; simp only [map_sub, map_mul, hdB, hdA]
  linear_combination eval f (pderiv v₀ (pderiv top4V P)) * (hB1 - hB2) -
    eval f (pderiv v₀ (topFreeB P)) * (hA1 - hA2)

/-- Fundamental Wronskian identity on `a top4V = 0`:
`∂_m(A) * P = ∂_m(P) * A + solveWronskian P (lagW3 m)`! -/
lemma eval_pderiv_lagW3_mul_P_eq {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m : Fin 4) {a : Vertex 4 → K} (htop : a top4V = 0) :
    eval a (pderiv (lagW3 m) (pderiv top4V P)) * eval a P =
      eval a (pderiv (lagW3 m) P) * eval a (pderiv top4V P) +
      eval a (solveWronskian P (lagW3 m)) := by
  have h1 : eval a (topFreeB P) = eval a P := by
    rw [eval_topFreeB, Function.update_eq_self_iff.mpr htop.symm]
  have h2 : eval a (pderiv (lagW3 m) (topFreeB P)) = eval a (pderiv (lagW3 m) P) := by
    have hMA_B : (topFreeB P).degreeOf (lagW3 m) ≤ 1 := isMultiAffine_topFreeB hMA (lagW3 m)
    have eB := eval_update_of_degreeOf_le_one hMA_B a 1
    have eP := eval_update_of_degreeOf_le_one (hMA (lagW3 m)) a 1
    have he1 : eval (Function.update a (lagW3 m) 1) (topFreeB P) =
        eval (Function.update a (lagW3 m) 1) P := by
      rw [eval_topFreeB, Function.update_eq_self_iff.mpr (by rw [Function.update_of_ne (lagW3_ne_top4V m).symm, htop])]
    have he0 : eval (Function.update a (lagW3 m) 0) (topFreeB P) =
        eval (Function.update a (lagW3 m) 0) P := by
      rw [eval_topFreeB, Function.update_eq_self_iff.mpr (by rw [Function.update_of_ne (lagW3_ne_top4V m).symm, htop])]
    rw [he1, he0] at eB; linear_combination eP - eB
  unfold solveWronskian
  simp only [map_sub, map_mul, h1, h2]; ring

/-- Polynomial equality `p.num * q.den = q.num * p.den` whenever `p.evalAt ε = q.evalAt ε` on a cofinite set! -/
lemma smoothRat_poly_eq_of_cofinite [Infinite K] {p q : SmoothRat K}
    (bad : Polynomial K) (hbad_ne : bad ≠ 0)
    (heq : ∀ ε : K, bad.eval ε ≠ 0 → p.den.eval ε ≠ 0 → q.den.eval ε ≠ 0 → p.evalAt ε = q.evalAt ε) :
    p.num * q.den = q.num * p.den := by
  classical
  have hdiff : p.num * q.den - q.num * p.den = 0 := by
    by_contra hne
    have hbd : bad * (p.den * q.den) ≠ 0 :=
      mul_ne_zero hbad_ne
        (mul_ne_zero (fun h0 ↦ p.hden0 (by rw [h0, Polynomial.eval_zero]))
                     (fun h0 ↦ q.hden0 (by rw [h0, Polynomial.eval_zero])))
    have hprod := mul_ne_zero hne hbd
    have hinf : Set.Infinite {ε : K | ((p.num * q.den - q.num * p.den) * (bad * (p.den * q.den))).eval ε ≠ 0} := by
      refine (Set.infinite_univ.sdiff ((p.num * q.den - q.num * p.den) * (bad * (p.den * q.den))).roots.toFinset.finite_toSet).mono ?_
      intro ε hε
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_coe,
        Multiset.mem_toFinset, Polynomial.mem_roots hprod, Polynomial.IsRoot.def] at hε ⊢
      exact hε
    obtain ⟨ε, hε⟩ := hinf.nonempty
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_sub] at hε
    have hb := left_ne_zero_of_mul (right_ne_zero_of_mul hε)
    have hpd := left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hε))
    have hqd := right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hε))
    have h1 := heq ε hb hpd hqd
    unfold SmoothRat.evalAt at h1
    exact left_ne_zero_of_mul hε (by field_simp [hpd, hqd] at h1; linear_combination h1)
  exact sub_eq_zero.mp hdiff

lemma smoothRat_coeff_eq_zero_of_poly_eq {p q : SmoothRat K} {k : ℕ}
    (hpoly : p.num * q.den = q.num * p.den)
    (hp : ∀ j < k, p.num.coeff j = 0) :
    ∀ j < k, q.num.coeff j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congrArg (fun r : Polynomial K ↦ r.coeff n) hpoly
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul] at hc
    have hlhs : ∑ x ∈ Finset.antidiagonal n, p.num.coeff x.1 * q.den.coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hle : x.1 ≤ n := by have := Finset.mem_antidiagonal.mp hx; omega
        rw [hp x.1 (lt_of_le_of_lt hle hj), zero_mul]
    rw [hlhs] at hc
    have hrhs : ∑ x ∈ Finset.antidiagonal n, q.num.coeff x.1 * p.den.coeff x.2 =
        q.num.coeff n * p.den.eval 0 := by
      rw [← Finset.add_sum_erase _ _ (show (n, 0) ∈ Finset.antidiagonal n by simp)]
      have hrest : ∑ x ∈ (Finset.antidiagonal n).erase (n, 0), q.num.coeff x.1 * p.den.coeff x.2 = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hmem := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
          have hne := (Finset.mem_erase.mp hx).1
          have hlt : x.1 < n := by
            by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          rw [ih x.1 hlt (lt_trans hlt hj), zero_mul]
      rw [hrest, add_zero, Polynomial.coeff_zero_eq_eval_zero]
    rw [hrhs] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_right p.hden0

lemma smoothRat_coeff_k_div_eq_of_poly_eq {p q : SmoothRat K} {k : ℕ}
    (hpoly : p.num * q.den = q.num * p.den)
    (hp : ∀ j < k, p.num.coeff j = 0) :
    p.num.coeff k / p.den.eval 0 = q.num.coeff k / q.den.eval 0 := by
  have hq := smoothRat_coeff_eq_zero_of_poly_eq hpoly hp
  have hc := congrArg (fun r : Polynomial K ↦ r.coeff k) hpoly
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul] at hc
  have hsum_k (r s : SmoothRat K) (hr : ∀ j < k, r.num.coeff j = 0) :
      ∑ x ∈ Finset.antidiagonal k, r.num.coeff x.1 * s.den.coeff x.2 = r.num.coeff k * s.den.eval 0 := by
    rw [← Finset.add_sum_erase _ _ (show (k, 0) ∈ Finset.antidiagonal k by simp)]
    have hrest : ∑ x ∈ (Finset.antidiagonal k).erase (k, 0), r.num.coeff x.1 * s.den.coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hmem := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hne := (Finset.mem_erase.mp hx).1
        have hlt : x.1 < k := by
          by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [hr x.1 hlt, zero_mul]
    rw [hrest, add_zero, Polynomial.coeff_zero_eq_eval_zero]
  rw [hsum_k p q hp, hsum_k q p hq] at hc
  field_simp [p.hden0, q.hden0]; linear_combination hc

/-- **Exact Root-Perturbation Solver (`solveRootSR_props`)**:
If `f' := Function.update f (lagW3 m) (add (div (neg α) β hβ0) (powX k d))` (`d ≠ 0`, `k > 0`)
and `W := evalMv f (solveWronskian P (lagW3 m))` has `∀ j < k, W.num.coeff j = 0`, then:
- `A' := evalMv f' (pderiv top4V P)` vanishes for `j < k` and `A'.num.coeff k / A'.den.eval 0 = d * β.val0 ≠ 0`!
- `B' := evalMv f' P` vanishes for `j < k` and `B'.num.coeff k / B'.den.eval 0 = d * dB.val0 + (W.num.coeff k / W.den.eval 0) / β.val0`! -/
lemma solveRootSR_props [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m : Fin 4) (f : Vertex 4 → SmoothRat K) (htop : f top4V = SmoothRat.const 0)
    (k : ℕ) (d : K) (hd : d ≠ 0)
    (hβ0 : (SmoothRat.evalMv f (pderiv (lagW3 m) (pderiv top4V P))).num.eval 0 ≠ 0)
    (hW_lt : ∀ j < k, (SmoothRat.evalMv f (solveWronskian P (lagW3 m))).num.coeff j = 0) :
    let A := pderiv top4V P
    let α := SmoothRat.evalMv (Function.update f (lagW3 m) (SmoothRat.const 0)) A
    let β := SmoothRat.evalMv f (pderiv (lagW3 m) A)
    let dB := SmoothRat.evalMv f (pderiv (lagW3 m) P)
    let W := SmoothRat.evalMv f (solveWronskian P (lagW3 m))
    let f' := Function.update f (lagW3 m) (SmoothRat.add (SmoothRat.div (SmoothRat.neg α) β hβ0) (SmoothRat.powX k d))
    let A' := SmoothRat.evalMv f' A
    let B' := SmoothRat.evalMv f' P
    (∀ j < k, A'.num.coeff j = 0) ∧
    (A'.num.coeff k / A'.den.eval 0 = d * β.val0) ∧
    (A'.num.coeff k ≠ 0) ∧
    (∀ j < k, B'.num.coeff j = 0) ∧
    (B'.num.coeff k / B'.den.eval 0 = d * dB.val0 + (W.num.coeff k / W.den.eval 0) / β.val0) := by
  intro A α β dB W f' A' B'
  have hβ_val0 : β.val0 ≠ 0 := div_ne_zero hβ0 β.hden0
  -- Bad polynomial avoiding all denominators of `f` and `β.num`:
  let bad : Polynomial K := (∏ v : Vertex 4, (f v).den) * β.num * α.den * β.den * dB.den * W.den
  have hbad_ne : bad ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ (f v).hden0 (by rw [h0, Polynomial.eval_zero])
    · exact fun h0 ↦ hβ0 (by rw [h0, Polynomial.eval_zero])
    · exact fun h0 ↦ α.hden0 (by rw [h0, Polynomial.eval_zero])
    · exact fun h0 ↦ β.hden0 (by rw [h0, Polynomial.eval_zero])
    · exact fun h0 ↦ dB.hden0 (by rw [h0, Polynomial.eval_zero])
    · exact fun h0 ↦ W.hden0 (by rw [h0, Polynomial.eval_zero])
  have hbad_unpack (ε : K) (hb : bad.eval ε ≠ 0) :
      (∀ v, (f v).den.eval ε ≠ 0) ∧ β.num.eval ε ≠ 0 ∧ α.den.eval ε ≠ 0 ∧ β.den.eval ε ≠ 0 ∧
      dB.den.eval ε ≠ 0 ∧ W.den.eval ε ≠ 0 := by
    simp only [bad, Polynomial.eval_mul, Polynomial.eval_prod] at hb
    refine ⟨fun v ↦ Finset.prod_ne_zero_iff.mp
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb))))) v (Finset.mem_univ v),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb)))),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb))),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb)),
      right_ne_zero_of_mul (left_ne_zero_of_mul hb),
      right_ne_zero_of_mul hb⟩
  have hf'_den (ε : K) (hb : bad.eval ε ≠ 0) (v : Vertex 4) : (f' v).den.eval ε ≠ 0 := by
    obtain ⟨hf_d, hβn, hαd, hβd, _, _⟩ := hbad_unpack ε hb
    by_cases hv : v = lagW3 m
    · subst hv; simp only [f', Function.update_self, SmoothRat.add, SmoothRat.div, SmoothRat.neg, SmoothRat.powX,
      Polynomial.eval_mul, mul_one]
      exact mul_ne_zero hαd hβn
    · rw [show f' v = f v from Function.update_of_ne hv _ _]; exact hf_d v
  have hf'_evalAt (ε : K) (hb : bad.eval ε ≠ 0) :
      (fun v ↦ (f' v).evalAt ε) =
        Function.update (fun v ↦ (f v).evalAt ε) (lagW3 m) (-α.evalAt ε / β.evalAt ε + d * ε ^ k) := by
    obtain ⟨hf_d, hβn, hαd, hβd, _, _⟩ := hbad_unpack ε hb
    funext v; by_cases hv : v = lagW3 m
    · subst hv; simp only [f', Function.update_self]
      have hdiv : (SmoothRat.div (SmoothRat.neg α) β hβ0).evalAt ε = -α.evalAt ε / β.evalAt ε := by
        rw [SmoothRat.evalAt_div (SmoothRat.neg α) β hβ0 ε hαd hβd hβn]
        unfold SmoothRat.neg SmoothRat.evalAt; simp [neg_div]
      have hd1 : (SmoothRat.div (SmoothRat.neg α) β hβ0).den.eval ε ≠ 0 := by
        simp only [SmoothRat.div, SmoothRat.neg, Polynomial.eval_mul]; exact mul_ne_zero hαd hβn
      have hd2 : (SmoothRat.powX k d).den.eval ε ≠ 0 := by simp [SmoothRat.powX]
      rw [← hdiv, ← SmoothRat.evalAt_powX k d ε]
      unfold SmoothRat.add SmoothRat.evalAt; simp only [Polynomial.eval_add, Polynomial.eval_mul]
      field_simp [hd1, hd2]
    · simp only [f', Function.update_of_ne hv]
  -- 1. `pA := mul (powX k d) β` matches `A'` cofinitely!
  let pA := SmoothRat.mul (SmoothRat.powX k d) β
  have hpA_lt : ∀ j < k, pA.num.coeff j = 0 := fun j hj ↦ by
    dsimp only [pA, SmoothRat.mul, SmoothRat.powX]
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
        ite_eq_right (not_le.mpr hj), mul_zero]
  have hpA_k : pA.num.coeff k / pA.den.eval 0 = d * β.val0 := by
    dsimp only [pA, SmoothRat.mul, SmoothRat.powX, SmoothRat.val0]
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
        ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
        Polynomial.eval_one, one_mul]
    ring
  have hpolyA : pA.num * A'.den = A'.num * pA.den := by
    refine smoothRat_poly_eq_of_cofinite bad hbad_ne fun ε hb _ _ ↦ ?_
    obtain ⟨hf_d, hβn, hαd, hβd, _, _⟩ := hbad_unpack ε hb
    have hA'_ev : A'.evalAt ε = eval (Function.update (fun v ↦ (f v).evalAt ε) (lagW3 m) (-α.evalAt ε / β.evalAt ε + d * ε ^ k)) A := by
      rw [SmoothRat.evalMv_evalAt f' A ε (hf'_den ε hb), hf'_evalAt ε hb]
    have hα_ev : α.evalAt ε = eval (Function.update (fun v ↦ (f v).evalAt ε) (lagW3 m) 0) A := by
      rw [SmoothRat.evalMv_evalAt _ A ε (fun v ↦ by
        by_cases hv : v = lagW3 m
        · subst hv; simp [SmoothRat.const]
        · rw [Function.update_of_ne hv]; exact hf_d v)]
      have hf_eq : (fun v ↦ (Function.update f (lagW3 m) (SmoothRat.const 0) v).evalAt ε) =
          Function.update (fun v ↦ (f v).evalAt ε) (lagW3 m) 0 := by
        funext v; by_cases hv : v = lagW3 m
        · subst hv; simp [SmoothRat.evalAt_const]
        · simp [hv]
      rw [hf_eq]
    have hβ_ev : β.evalAt ε = eval (fun v ↦ (f v).evalAt ε) (pderiv (lagW3 m) A) :=
      SmoothRat.evalMv_evalAt f _ ε hf_d
    have hβ_ne : β.evalAt ε ≠ 0 := div_ne_zero hβn hβd
    have hlin := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 m))
      (fun v ↦ (f v).evalAt ε) (-α.evalAt ε / β.evalAt ε + d * ε ^ k)
    rw [hA'_ev, hlin, ← hα_ev, ← hβ_ev]
    have hpA_ev : pA.evalAt ε = d * ε ^ k * β.evalAt ε := by
      unfold pA SmoothRat.mul SmoothRat.powX SmoothRat.evalAt; simp; ring
    rw [hpA_ev]; field_simp [hβ_ne]; ring
  have hA'_lt := smoothRat_coeff_eq_zero_of_poly_eq hpolyA hpA_lt
  have hA'_k : A'.num.coeff k / A'.den.eval 0 = d * β.val0 := by
    rw [← smoothRat_coeff_k_div_eq_of_poly_eq hpolyA hpA_lt, hpA_k]
  have hA'_kne : A'.num.coeff k ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at hA'_k; exact mul_ne_zero hd hβ_val0 hA'_k.symm
  -- 2. `pB := add (mul (powX k d) dB) (div W β hβ0)` matches `B'` cofinitely!
  let pB := SmoothRat.add (SmoothRat.mul (SmoothRat.powX k d) dB) (SmoothRat.div W β hβ0)
  have hWdiv_lt : ∀ j < k, (SmoothRat.div W β hβ0).num.coeff j = 0 := fun j hj ↦ by
    dsimp only [SmoothRat.div]; rw [Polynomial.coeff_mul]
    exact Finset.sum_eq_zero fun x hx ↦ by
      have hle : x.1 ≤ j := by have := Finset.mem_antidiagonal.mp hx; omega
      rw [hW_lt x.1 (lt_of_le_of_lt hle hj), zero_mul]
  have hpB_lt : ∀ j < k, pB.num.coeff j = 0 := fun j hj ↦ by
    dsimp only [pB, SmoothRat.add, SmoothRat.mul, SmoothRat.powX]
    rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
    have h1 : ∑ x ∈ Finset.antidiagonal j,
        (Polynomial.C d * Polynomial.X ^ k * dB.num).coeff x.1 * (SmoothRat.div W β hβ0).den.coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hle : x.1 ≤ j := by have := Finset.mem_antidiagonal.mp hx; omega
        rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
            ite_eq_right (not_le.mpr (lt_of_le_of_lt hle hj)), mul_zero, zero_mul]
    have h2 : ∑ x ∈ Finset.antidiagonal j,
        (SmoothRat.div W β hβ0).num.coeff x.1 * (1 * dB.den).coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hle : x.1 ≤ j := by have := Finset.mem_antidiagonal.mp hx; omega
        rw [hWdiv_lt x.1 (lt_of_le_of_lt hle hj), zero_mul]
    rw [h1, h2, add_zero]
  have hpB_k : pB.num.coeff k / pB.den.eval 0 = d * dB.val0 + (W.num.coeff k / W.den.eval 0) / β.val0 := by
    have hsum_k_poly (r s : Polynomial K) (hr : ∀ j < k, r.coeff j = 0) :
        (r * s).coeff k = r.coeff k * s.eval 0 := by
      rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ (show (k, 0) ∈ Finset.antidiagonal k by simp)]
      have hrest : ∑ x ∈ (Finset.antidiagonal k).erase (k, 0), r.coeff x.1 * s.coeff x.2 = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hmem := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
          have hne := (Finset.mem_erase.mp hx).1
          have hlt : x.1 < k := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          rw [hr x.1 hlt, zero_mul]
      rw [hrest, add_zero, Polynomial.coeff_zero_eq_eval_zero]
    have h1_lt : ∀ j < k, (SmoothRat.mul (SmoothRat.powX k d) dB).num.coeff j = 0 := fun j hj ↦ by
      dsimp only [SmoothRat.mul, SmoothRat.powX]
      rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
          ite_eq_right (not_le.mpr hj), mul_zero]
    have h1_k : (SmoothRat.mul (SmoothRat.powX k d) dB).num.coeff k = d * dB.num.eval 0 := by
      dsimp only [SmoothRat.mul, SmoothRat.powX]
      rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
          ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
    have h2_k : (SmoothRat.div W β hβ0).num.coeff k = W.num.coeff k * β.den.eval 0 := by
      dsimp only [SmoothRat.div]; exact hsum_k_poly W.num β.den hW_lt
    dsimp only [pB, SmoothRat.add]
    rw [Polynomial.coeff_add, hsum_k_poly _ _ h1_lt, hsum_k_poly _ _ hWdiv_lt, h1_k, h2_k]
    dsimp only [SmoothRat.mul, SmoothRat.powX, SmoothRat.div, SmoothRat.val0]
    simp only [Polynomial.eval_mul, one_mul]
    have hβn0 : β.num.eval 0 ≠ 0 := hβ0
    field_simp [dB.hden0, W.hden0, β.hden0, hβn0]
  have hpolyB : pB.num * B'.den = B'.num * pB.den := by
    refine smoothRat_poly_eq_of_cofinite bad hbad_ne fun ε hb _ _ ↦ ?_
    obtain ⟨hf_d, hβn, hαd, hβd, hdBd, hWd⟩ := hbad_unpack ε hb
    have hβ_ne : β.evalAt ε ≠ 0 := div_ne_zero hβn hβd
    have htop' : (fun v ↦ (f' v).evalAt ε) top4V = 0 := by
      dsimp only; rw [show f' top4V = f top4V from Function.update_of_ne (lagW3_ne_top4V m).symm _ _, htop]
      exact SmoothRat.evalAt_const 0 ε
    have hwr := eval_pderiv_lagW3_mul_P_eq hMA m (a := fun v ↦ (f' v).evalAt ε) htop'
    have hβ_eq : eval (fun v ↦ (f' v).evalAt ε) (pderiv (lagW3 m) A) = β.evalAt ε := by
      rw [hf'_evalAt ε hb, eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (isMultiAffine_pderiv_top4V hMA (lagW3 m))),
          ← SmoothRat.evalMv_evalAt f _ ε hf_d]
    have hdB_eq : eval (fun v ↦ (f' v).evalAt ε) (pderiv (lagW3 m) P) = dB.evalAt ε := by
      rw [hf'_evalAt ε hb, eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (hMA (lagW3 m))),
          ← SmoothRat.evalMv_evalAt f _ ε hf_d]
    have hW_eq : eval (fun v ↦ (f' v).evalAt ε) (solveWronskian P (lagW3 m)) = W.evalAt ε := by
      rw [hf'_evalAt ε hb, eval_update_solveWronskian_self hMA (lagW3 m), ← SmoothRat.evalMv_evalAt f _ ε hf_d]
    have hA'_eq : eval (fun v ↦ (f' v).evalAt ε) A = d * ε ^ k * β.evalAt ε := by
      have h1 := congrArg (Polynomial.eval ε) hpolyA
      simp only [Polynomial.eval_mul] at h1
      have hAd' : A'.den.eval ε ≠ 0 := by
        unfold A' SmoothRat.evalMv; simp only [Polynomial.eval_pow, Polynomial.eval_prod]
        exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf'_den ε hb v)
      have hpAd : pA.den.eval ε ≠ 0 := by simp [pA, SmoothRat.mul, SmoothRat.powX, hβd]
      rw [← SmoothRat.evalMv_evalAt f' A ε (hf'_den ε hb)]
      change A'.evalAt ε = _
      have heq : A'.evalAt ε = pA.evalAt ε := by
        unfold SmoothRat.evalAt; field_simp [hAd', hpAd]; linear_combination -h1
      rw [heq]; unfold pA SmoothRat.mul SmoothRat.powX SmoothRat.evalAt; simp; ring
    have hB'_eq : eval (fun v ↦ (f' v).evalAt ε) P = B'.evalAt ε :=
      (SmoothRat.evalMv_evalAt f' P ε (hf'_den ε hb)).symm
    rw [hβ_eq, hdB_eq, hW_eq, hA'_eq, hB'_eq] at hwr
    have hpB_ev : pB.evalAt ε = d * ε ^ k * dB.evalAt ε + W.evalAt ε / β.evalAt ε := by
      unfold pB SmoothRat.add SmoothRat.mul SmoothRat.powX SmoothRat.div SmoothRat.evalAt
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, one_mul]
      field_simp [hdBd, hWd, hβd, hβn]
    rw [hpB_ev]; field_simp [hβ_ne]; linear_combination -hwr
  have hB'_lt := smoothRat_coeff_eq_zero_of_poly_eq hpolyB hpB_lt
  have hB'_k : B'.num.coeff k / B'.den.eval 0 = d * dB.val0 + (W.num.coeff k / W.den.eval 0) / β.val0 := by
    rw [← smoothRat_coeff_k_div_eq_of_poly_eq hpolyB hpB_lt, hpB_k]
  exact ⟨hA'_lt, hA'_k, hA'_kne, hB'_lt, hB'_k⟩

/-- **Universal `lower_0` Finiteness Lemma (`lower0_B_lt_of_W_order`)**:
For ANY `f : Vertex 4 → SmoothRat K` (`f top4V = const 0`), slot `m : Fin 4`, and `m₀ ≤ k`:
if `β.num.eval 0 ≠ 0`, `∀ j < k, W.num.coeff j = 0`, and `∀ j < m₀, A.num.coeff j = 0`,
THEN `∀ j < m₀, B.num.coeff j = 0`!
(5-line proof from `β * B = dB * A + W`!) -/
lemma lower0_B_lt_of_W_order [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m : Fin 4) (f : Vertex 4 → SmoothRat K) (htop : f top4V = SmoothRat.const 0)
    {m₀ k : ℕ} (hle : m₀ ≤ k)
    (hβ0 : (SmoothRat.evalMv f (pderiv (lagW3 m) (pderiv top4V P))).num.eval 0 ≠ 0)
    (hW_lt : ∀ j < k, (SmoothRat.evalMv f (solveWronskian P (lagW3 m))).num.coeff j = 0)
    (hA_lt : ∀ j < m₀, (SmoothRat.evalMv f (pderiv top4V P)).num.coeff j = 0) :
    ∀ j < m₀, (SmoothRat.evalMv f P).num.coeff j = 0 := by
  let A := SmoothRat.evalMv f (pderiv top4V P)
  let B := SmoothRat.evalMv f P
  let β := SmoothRat.evalMv f (pderiv (lagW3 m) (pderiv top4V P))
  let dB := SmoothRat.evalMv f (pderiv (lagW3 m) P)
  let W := SmoothRat.evalMv f (solveWronskian P (lagW3 m))
  let lhs := SmoothRat.mul β B
  let rhs := SmoothRat.add (SmoothRat.mul dB A) W
  let bad : Polynomial K := ∏ v : Vertex 4, (f v).den
  have hbad_ne : bad ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ (f v).hden0 (by rw [h0, Polynomial.eval_zero])
  have hpoly : rhs.num * lhs.den = lhs.num * rhs.den := by
    refine smoothRat_poly_eq_of_cofinite bad hbad_ne fun ε hb _ _ ↦ ?_
    have hf_d : ∀ v, (f v).den.eval ε ≠ 0 := fun v ↦
      Finset.prod_ne_zero_iff.mp (by simpa [bad, Polynomial.eval_prod] using hb) v (Finset.mem_univ v)
    have htop' : (fun v ↦ (f v).evalAt ε) top4V = 0 := by
      dsimp only; rw [htop]; exact SmoothRat.evalAt_const 0 ε
    have hwr := eval_pderiv_lagW3_mul_P_eq hMA m (a := fun v ↦ (f v).evalAt ε) htop'
    have hA_d : A.den.eval ε ≠ 0 := by
      unfold A SmoothRat.evalMv; simp only [Polynomial.eval_pow, Polynomial.eval_prod]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf_d v)
    have hB_d : B.den.eval ε ≠ 0 := by
      unfold B SmoothRat.evalMv; simp only [Polynomial.eval_pow, Polynomial.eval_prod]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf_d v)
    have hβ_d : β.den.eval ε ≠ 0 := by
      unfold β SmoothRat.evalMv; simp only [Polynomial.eval_pow, Polynomial.eval_prod]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf_d v)
    have hdB_d : dB.den.eval ε ≠ 0 := by
      unfold dB SmoothRat.evalMv; simp only [Polynomial.eval_pow, Polynomial.eval_prod]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf_d v)
    have hW_d : W.den.eval ε ≠ 0 := by
      unfold W SmoothRat.evalMv; simp only [Polynomial.eval_pow, Polynomial.eval_prod]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf_d v)
    have hlhs_ev : lhs.evalAt ε = β.evalAt ε * B.evalAt ε := by
      unfold lhs SmoothRat.mul SmoothRat.evalAt; simp only [Polynomial.eval_mul]; field_simp [hβ_d, hB_d]
    have hrhs_ev : rhs.evalAt ε = dB.evalAt ε * A.evalAt ε + W.evalAt ε := by
      unfold rhs SmoothRat.add SmoothRat.mul SmoothRat.evalAt
      simp only [Polynomial.eval_add, Polynomial.eval_mul]; field_simp [hdB_d, hA_d, hW_d]
    rw [hlhs_ev, hrhs_ev, SmoothRat.evalMv_evalAt f _ ε hf_d, SmoothRat.evalMv_evalAt f _ ε hf_d,
        SmoothRat.evalMv_evalAt f _ ε hf_d, SmoothRat.evalMv_evalAt f _ ε hf_d, SmoothRat.evalMv_evalAt f _ ε hf_d]
    exact hwr.symm
  have hrhs_lt : ∀ j < m₀, rhs.num.coeff j = 0 := fun j hj ↦ by
    dsimp only [rhs, SmoothRat.add, SmoothRat.mul]
    rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
    have h1 : ∑ x ∈ Finset.antidiagonal j, (dB.num * A.num).coeff x.1 * W.den.coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hle1 : x.1 ≤ j := by have := Finset.mem_antidiagonal.mp hx; omega
        rw [Polynomial.coeff_mul]
        have hinner : ∑ y ∈ Finset.antidiagonal x.1, dB.num.coeff y.1 * A.num.coeff y.2 = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by
            have hle2 : y.2 ≤ x.1 := by have := Finset.mem_antidiagonal.mp hy; omega
            rw [hA_lt y.2 (lt_of_le_of_lt (hle2.trans hle1) hj), mul_zero]
        rw [hinner, zero_mul]
    have h2 : ∑ x ∈ Finset.antidiagonal j, W.num.coeff x.1 * (dB.den * A.den).coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hle1 : x.1 ≤ j := by have := Finset.mem_antidiagonal.mp hx; omega
        rw [hW_lt x.1 (lt_of_lt_of_le (lt_of_le_of_lt hle1 hj) hle), zero_mul]
    rw [h1, h2, add_zero]
  have hlhs_lt := smoothRat_coeff_eq_zero_of_poly_eq hpoly hrhs_lt
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    have hc := hlhs_lt n hj
    dsimp only [lhs, SmoothRat.mul] at hc
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ (show (0, n) ∈ Finset.antidiagonal n by simp)] at hc
    have hrest : ∑ x ∈ (Finset.antidiagonal n).erase (0, n), β.num.coeff x.1 * B.num.coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hmem := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hne := (Finset.mem_erase.mp hx).1
        have hlt : x.2 < n := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [ih x.2 hlt (lt_trans hlt hj), mul_zero]
    rw [hrest, add_zero, Polynomial.coeff_zero_eq_eval_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left hβ0

/-- Companion to `lower0_B_lt_of_W_order`: at order `k`, when `A`, `B`, `W` all vanish for `< k`,
`β.val0 * (B_k / B_den(0)) = dB.val0 * (A_k / A_den(0)) + (W_k / W_den(0))`! -/
lemma lower0_k_coeff_of_W_order [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m : Fin 4) (f : Vertex 4 → SmoothRat K) (htop : f top4V = SmoothRat.const 0)
    (k : ℕ)
    (hW_lt : ∀ j < k, (SmoothRat.evalMv f (solveWronskian P (lagW3 m))).num.coeff j = 0)
    (hA_lt : ∀ j < k, (SmoothRat.evalMv f (pderiv top4V P)).num.coeff j = 0)
    (hB_lt : ∀ j < k, (SmoothRat.evalMv f P).num.coeff j = 0) :
    let A := SmoothRat.evalMv f (pderiv top4V P)
    let B := SmoothRat.evalMv f P
    let β := SmoothRat.evalMv f (pderiv (lagW3 m) (pderiv top4V P))
    let dB := SmoothRat.evalMv f (pderiv (lagW3 m) P)
    let W := SmoothRat.evalMv f (solveWronskian P (lagW3 m))
    β.val0 * (B.num.coeff k / B.den.eval 0) =
      dB.val0 * (A.num.coeff k / A.den.eval 0) + (W.num.coeff k / W.den.eval 0) := by
  intro A B β dB W
  let lhs := SmoothRat.mul β B
  let rhs := SmoothRat.add (SmoothRat.mul dB A) W
  let bad : Polynomial K := ∏ v : Vertex 4, (f v).den
  have hbad_ne : bad ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ (f v).hden0 (by rw [h0, Polynomial.eval_zero])
  have hpoly : rhs.num * lhs.den = lhs.num * rhs.den := by
    refine smoothRat_poly_eq_of_cofinite bad hbad_ne fun ε hb _ _ ↦ ?_
    have hf_d : ∀ v, (f v).den.eval ε ≠ 0 := fun v ↦
      Finset.prod_ne_zero_iff.mp (by simpa [bad, Polynomial.eval_prod] using hb) v (Finset.mem_univ v)
    have htop' : (fun v ↦ (f v).evalAt ε) top4V = 0 := by
      dsimp only; rw [htop]; exact SmoothRat.evalAt_const 0 ε
    have hwr := eval_pderiv_lagW3_mul_P_eq hMA m (a := fun v ↦ (f v).evalAt ε) htop'
    have hA_d : A.den.eval ε ≠ 0 := by
      unfold A SmoothRat.evalMv; simp only [Polynomial.eval_pow, Polynomial.eval_prod]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf_d v)
    have hB_d : B.den.eval ε ≠ 0 := by
      unfold B SmoothRat.evalMv; simp only [Polynomial.eval_pow, Polynomial.eval_prod]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf_d v)
    have hβ_d : β.den.eval ε ≠ 0 := by
      unfold β SmoothRat.evalMv; simp only [Polynomial.eval_pow, Polynomial.eval_prod]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf_d v)
    have hdB_d : dB.den.eval ε ≠ 0 := by
      unfold dB SmoothRat.evalMv; simp only [Polynomial.eval_pow, Polynomial.eval_prod]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf_d v)
    have hW_d : W.den.eval ε ≠ 0 := by
      unfold W SmoothRat.evalMv; simp only [Polynomial.eval_pow, Polynomial.eval_prod]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hf_d v)
    have hlhs_ev : lhs.evalAt ε = β.evalAt ε * B.evalAt ε := by
      unfold lhs SmoothRat.mul SmoothRat.evalAt; simp only [Polynomial.eval_mul]; field_simp [hβ_d, hB_d]
    have hrhs_ev : rhs.evalAt ε = dB.evalAt ε * A.evalAt ε + W.evalAt ε := by
      unfold rhs SmoothRat.add SmoothRat.mul SmoothRat.evalAt
      simp only [Polynomial.eval_add, Polynomial.eval_mul]; field_simp [hdB_d, hA_d, hW_d]
    rw [hlhs_ev, hrhs_ev, SmoothRat.evalMv_evalAt f _ ε hf_d, SmoothRat.evalMv_evalAt f _ ε hf_d,
        SmoothRat.evalMv_evalAt f _ ε hf_d, SmoothRat.evalMv_evalAt f _ ε hf_d, SmoothRat.evalMv_evalAt f _ ε hf_d]
    exact hwr.symm
  have hsum_k (r s : Polynomial K) (hr : ∀ j < k, r.coeff j = 0) :
      (r * s).coeff k = r.coeff k * s.eval 0 := by
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ (show (k, 0) ∈ Finset.antidiagonal k by simp)]
    have hrest : ∑ x ∈ (Finset.antidiagonal k).erase (k, 0), r.coeff x.1 * s.coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hmem := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hne := (Finset.mem_erase.mp hx).1
        have hlt : x.1 < k := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [hr x.1 hlt, zero_mul]
    rw [hrest, add_zero, Polynomial.coeff_zero_eq_eval_zero]
  have hsum_k' (r s : Polynomial K) (hs : ∀ j < k, s.coeff j = 0) :
      (r * s).coeff k = r.eval 0 * s.coeff k := by
    rw [mul_comm, hsum_k s r hs, mul_comm]
  have hrhs_lt : ∀ j < k, rhs.num.coeff j = 0 := fun j hj ↦ by
    dsimp only [rhs, SmoothRat.add, SmoothRat.mul]
    rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
    have h1 : ∑ x ∈ Finset.antidiagonal j, (dB.num * A.num).coeff x.1 * W.den.coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hle1 : x.1 ≤ j := by have := Finset.mem_antidiagonal.mp hx; omega
        rw [Polynomial.coeff_mul]
        have hinner : ∑ y ∈ Finset.antidiagonal x.1, dB.num.coeff y.1 * A.num.coeff y.2 = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by
            have hle2 : y.2 ≤ x.1 := by have := Finset.mem_antidiagonal.mp hy; omega
            rw [hA_lt y.2 (lt_of_le_of_lt (hle2.trans hle1) hj), mul_zero]
        rw [hinner, zero_mul]
    have h2 : ∑ x ∈ Finset.antidiagonal j, W.num.coeff x.1 * (dB.den * A.den).coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hle1 : x.1 ≤ j := by have := Finset.mem_antidiagonal.mp hx; omega
        rw [hW_lt x.1 (lt_of_le_of_lt hle1 hj), zero_mul]
    rw [h1, h2, add_zero]
  have hdiv := smoothRat_coeff_k_div_eq_of_poly_eq hpoly hrhs_lt
  have hprod_lt : ∀ j < k, (dB.num * A.num).coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_mul]
    exact Finset.sum_eq_zero fun x hx ↦ by
      have hle : x.2 ≤ j := by have := Finset.mem_antidiagonal.mp hx; omega
      rw [hA_lt x.2 (lt_of_le_of_lt hle hj), mul_zero]
  have hlhs_eq : lhs.num.coeff k / lhs.den.eval 0 = β.val0 * (B.num.coeff k / B.den.eval 0) := by
    dsimp only [lhs, SmoothRat.mul, SmoothRat.val0]
    rw [hsum_k' β.num B.num hB_lt, Polynomial.eval_mul]
    have hβd := β.hden0; have hBd := B.hden0; field_simp [hβd, hBd]
  have hrhs_eq : rhs.num.coeff k / rhs.den.eval 0 =
      dB.val0 * (A.num.coeff k / A.den.eval 0) + W.num.coeff k / W.den.eval 0 := by
    dsimp only [rhs, SmoothRat.add, SmoothRat.mul, SmoothRat.val0]
    rw [Polynomial.coeff_add, hsum_k (dB.num * A.num) W.den hprod_lt,
        hsum_k W.num (dB.den * A.den) hW_lt, hsum_k' dB.num A.num hA_lt]
    simp only [Polynomial.eval_mul]
    have hdBd := dB.hden0; have hAd := A.hden0; have hWd := W.hden0
    field_simp [hdBd, hAd, hWd]
  rw [← hlhs_eq, ← hrhs_eq, hdiv]

/-- **Independence of `evalMv` under an `ε^k`-perturbation of a single variable `v₀` (`evalMv_update_powX_coeffs`)**:
If `f₂ := Function.update f₁ v₀ (add (f₁ v₀) (powX k Δ))` and `Q.degreeOf v₀ ≤ 1`:
1. `evalMv f₂ Q` and `evalMv f₁ Q` have IDENTICAL `coeff j / den.eval 0` for all `j < k` (in particular,
   if `evalMv f₁ Q` vanishes for `< m₀` with `m₀ ≤ k`, so does `evalMv f₂ Q`!)!
2. At `j = k` (if both vanish for `< k`):
   `(evalMv f₂ Q).num.coeff k / (evalMv f₂ Q).den.eval 0 = (evalMv f₁ Q).num.coeff k / (evalMv f₁ Q).den.eval 0 + Δ * eval (val0 ∘ f₁) (pderiv v₀ Q)`! -/
lemma evalMv_update_powX_props [Infinite K] {Q : MvPolynomial (Vertex 4) K} {v₀ : Vertex 4}
    (hMA : Q.degreeOf v₀ ≤ 1) (f₁ : Vertex 4 → SmoothRat K) (k : ℕ) (Δ : K) :
    let f₂ := Function.update f₁ v₀ (SmoothRat.add (f₁ v₀) (SmoothRat.powX k Δ))
    let Q₁ := SmoothRat.evalMv f₁ Q
    let Q₂ := SmoothRat.evalMv f₂ Q
    let dQ := SmoothRat.evalMv f₁ (pderiv v₀ Q)
    (∀ m₀ ≤ k, (∀ j < m₀, Q₁.num.coeff j = 0) →
      (∀ j < m₀, Q₂.num.coeff j = 0) ∧
      (m₀ < k → Q₂.num.coeff m₀ / Q₂.den.eval 0 = Q₁.num.coeff m₀ / Q₁.den.eval 0)) ∧
    ((∀ j < k, Q₁.num.coeff j = 0) →
      Q₂.num.coeff k / Q₂.den.eval 0 = Q₁.num.coeff k / Q₁.den.eval 0 + Δ * dQ.val0) := by
  intro f₂ Q₁ Q₂ dQ
  let rhs := SmoothRat.add Q₁ (SmoothRat.mul (SmoothRat.powX k Δ) dQ)
  let bad : Polynomial K := (∏ v : Vertex 4, (f₁ v).den) * Q₁.den * dQ.den
  have hbad_ne : bad ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun v _ h0 ↦ (f₁ v).hden0 (by rw [h0, Polynomial.eval_zero])
    · exact fun h0 ↦ Q₁.hden0 (by rw [h0, Polynomial.eval_zero])
    · exact fun h0 ↦ dQ.hden0 (by rw [h0, Polynomial.eval_zero])
  have hpoly : rhs.num * Q₂.den = Q₂.num * rhs.den := by
    refine smoothRat_poly_eq_of_cofinite bad hbad_ne fun ε hb _ _ ↦ ?_
    simp only [bad, Polynomial.eval_mul, Polynomial.eval_prod] at hb
    have hf₁_d : ∀ v, (f₁ v).den.eval ε ≠ 0 := fun v ↦
      Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hb)) v (Finset.mem_univ v)
    have hQ₁_d : Q₁.den.eval ε ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hb)
    have hdQ_d : dQ.den.eval ε ≠ 0 := right_ne_zero_of_mul hb
    have hf₂_d : ∀ v, (f₂ v).den.eval ε ≠ 0 := fun v ↦ by
      by_cases hv : v = v₀
      · subst hv; simp [f₂, SmoothRat.add, SmoothRat.powX, hf₁_d v]
      · rw [show f₂ v = f₁ v from Function.update_of_ne hv _ _]; exact hf₁_d v
    have hf₂_ev : (fun v ↦ (f₂ v).evalAt ε) =
        Function.update (fun v ↦ (f₁ v).evalAt ε) v₀ ((f₁ v₀).evalAt ε + Δ * ε ^ k) := by
      funext v; by_cases hv : v = v₀
      · subst hv; simp only [f₂, Function.update_self, SmoothRat.add, SmoothRat.powX, SmoothRat.evalAt,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, mul_one]
        field_simp [hf₁_d v]
      · simp only [f₂, Function.update_of_ne hv]
    have hQ₂_ev : Q₂.evalAt ε = eval (Function.update (fun v ↦ (f₁ v).evalAt ε) v₀ ((f₁ v₀).evalAt ε + Δ * ε ^ k)) Q := by
      rw [SmoothRat.evalMv_evalAt f₂ Q ε hf₂_d, hf₂_ev]
    have hlin1 := eval_update_of_degreeOf_le_one hMA (fun v ↦ (f₁ v).evalAt ε) ((f₁ v₀).evalAt ε + Δ * ε ^ k)
    have hlin2 := eval_update_of_degreeOf_le_one hMA (fun v ↦ (f₁ v).evalAt ε) ((f₁ v₀).evalAt ε)
    rw [Function.update_eq_self] at hlin2
    have hrhs_ev : rhs.evalAt ε = Q₁.evalAt ε + Δ * ε ^ k * dQ.evalAt ε := by
      unfold rhs SmoothRat.add SmoothRat.mul SmoothRat.powX SmoothRat.evalAt
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, one_mul]
      field_simp [hQ₁_d, hdQ_d]
    rw [hrhs_ev, hQ₂_ev, SmoothRat.evalMv_evalAt f₁ Q ε hf₁_d, SmoothRat.evalMv_evalAt f₁ _ ε hf₁_d]
    linear_combination -(hlin1 - hlin2)
  have hpow_lt : ∀ j < k, (SmoothRat.mul (SmoothRat.powX k Δ) dQ).num.coeff j = 0 := fun j hj ↦ by
    dsimp only [SmoothRat.mul, SmoothRat.powX]
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
        ite_eq_right (not_le.mpr hj), mul_zero]
  have hsum_m (m : ℕ) (r s : Polynomial K) (hr : ∀ j < m, r.coeff j = 0) :
      (r * s).coeff m = r.coeff m * s.eval 0 := by
    rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ (show (m, 0) ∈ Finset.antidiagonal m by simp)]
    have hrest : ∑ x ∈ (Finset.antidiagonal m).erase (m, 0), r.coeff x.1 * s.coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hmem := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hne := (Finset.mem_erase.mp hx).1
        have hlt : x.1 < m := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [hr x.1 hlt, zero_mul]
    rw [hrest, add_zero, Polynomial.coeff_zero_eq_eval_zero]
  have hrhs_lt_of {m₀ : ℕ} (hle : m₀ ≤ k) (hQ1 : ∀ j < m₀, Q₁.num.coeff j = 0) :
      ∀ j < m₀, rhs.num.coeff j = 0 := fun j hj ↦ by
    dsimp only [rhs, SmoothRat.add]
    rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
    have h1 : ∑ x ∈ Finset.antidiagonal j, Q₁.num.coeff x.1 * (SmoothRat.mul (SmoothRat.powX k Δ) dQ).den.coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hle1 : x.1 ≤ j := by have := Finset.mem_antidiagonal.mp hx; omega
        rw [hQ1 x.1 (lt_of_le_of_lt hle1 hj), zero_mul]
    have h2 : ∑ x ∈ Finset.antidiagonal j, (SmoothRat.mul (SmoothRat.powX k Δ) dQ).num.coeff x.1 * Q₁.den.coeff x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hle1 : x.1 ≤ j := by have := Finset.mem_antidiagonal.mp hx; omega
        rw [hpow_lt x.1 (lt_of_lt_of_le (lt_of_le_of_lt hle1 hj) hle), zero_mul]
    rw [h1, h2, add_zero]
  constructor
  · intro m₀ hle hQ1
    have hrhs_lt := hrhs_lt_of hle hQ1
    refine ⟨smoothRat_coeff_eq_zero_of_poly_eq hpoly hrhs_lt, fun hlt ↦ ?_⟩
    rw [← smoothRat_coeff_k_div_eq_of_poly_eq hpoly hrhs_lt]
    dsimp only [rhs, SmoothRat.add]
    rw [Polynomial.coeff_add, hsum_m m₀ Q₁.num _ hQ1,
        hsum_m m₀ _ Q₁.den (fun j hj ↦ hpow_lt j (lt_trans hj hlt)),
        hpow_lt m₀ hlt, zero_mul, add_zero]
    simp only [SmoothRat.mul, SmoothRat.powX, Polynomial.eval_mul, one_mul]
    field_simp [Q₁.hden0, dQ.hden0]
  · intro hQ1
    have hrhs_lt := hrhs_lt_of le_rfl hQ1
    rw [← smoothRat_coeff_k_div_eq_of_poly_eq hpoly hrhs_lt]
    dsimp only [rhs, SmoothRat.add]
    rw [Polynomial.coeff_add, hsum_m k Q₁.num _ hQ1, hsum_m k _ Q₁.den hpow_lt]
    have hpk : (SmoothRat.mul (SmoothRat.powX k Δ) dQ).num.coeff k = Δ * dQ.num.eval 0 := by
      dsimp only [SmoothRat.mul, SmoothRat.powX]
      rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
          ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
    rw [hpk]
    dsimp only [SmoothRat.mul, SmoothRat.powX, SmoothRat.val0]
    simp only [Polynomial.eval_mul, one_mul]
    field_simp [Q₁.hden0, dQ.hden0]

/-! ## Section 2: Minimal Trailing Degree `k ≥ 1` of Linear Curves in `Polynomial (MvPolynomial τ K)` -/

/-- Evaluate a `MvPolynomial σ K` on linear curves `a v + ε * b v` inside `Polynomial (MvPolynomial τ K)`! -/
noncomputable def evalLinPoly {σ τ : Type*} (a b : σ → MvPolynomial τ K) (Q : MvPolynomial σ K) :
    Polynomial (MvPolynomial τ K) :=
  MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (fun v ↦ Polynomial.C (a v) + Polynomial.C (b v) * Polynomial.X) Q

/-- Specializing `evalLinPoly a b Q` at `g : τ → K` matches `evalMv (fun v ↦ lin (eval g (a v)) (eval g (b v))) Q`! -/
lemma map_eval_evalLinPoly {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (a b : σ → MvPolynomial τ K) (Q : MvPolynomial σ K) (g : τ → K) :
    (evalLinPoly a b Q).map (MvPolynomial.eval g) =
      (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval g (a v)) (eval g (b v))) Q).num := by
  have hden_prod : (∏ v : σ, (SmoothRat.lin (eval g (a v)) (eval g (b v))).den) = 1 := by
    simp [SmoothRat.lin]
  have hnumF (v : σ) :
      (SmoothRat.lin (eval g (a v)) (eval g (b v))).num *
        ∏ u ∈ Finset.univ.erase v, (SmoothRat.lin (eval g (a u)) (eval g (b u))).den =
      Polynomial.C (eval g (a v)) + Polynomial.C (eval g (b v)) * Polynomial.X := by
    simp [SmoothRat.lin]
  unfold evalLinPoly SmoothRat.evalMv
  simp only [hden_prod, one_pow, mul_one, hnumF]
  rw [MvPolynomial.eval₂_eq', Polynomial.map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
    Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, RingHom.comp_apply, eval_C]
  congr 1
  symm
  exact Finset.prod_subset (Finset.subset_univ s.support) fun v _ hv ↦ by
    simp [Finsupp.notMem_support_iff.mp hv]

/-- Existence of exact minimal trailing degree `k ≥ 1` and nonzero leading coefficient polynomial `C_k`
for `evalLinPoly a b Q` whenever `Q` vanishes at `ε = 0` and does NOT vanish at `ε = 1`! -/
lemma exists_min_trailing_order {σ τ : Type*}
    (a b : σ → MvPolynomial τ K) (Q : MvPolynomial σ K)
    (h0 : (evalLinPoly a b Q).coeff 0 = 0)
    (h1 : (evalLinPoly a b Q).eval 1 ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧
      (∀ j < k, (evalLinPoly a b Q).coeff j = 0) ∧
      (evalLinPoly a b Q).coeff k ≠ 0 := by
  set p := evalLinPoly a b Q
  have hp_ne : p ≠ 0 := fun h ↦ h1 (by rw [h, Polynomial.eval_zero])
  let k := p.natTrailingDegree
  have hk_ne : p.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp_ne
  have hk_pos : 1 ≤ k := by
    by_contra hlt; have hk0 : k = 0 := by omega
    rw [hk0] at hk_ne; exact hk_ne h0
  exact ⟨k, hk_pos, fun j hj ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj, hk_ne⟩

end WronskianSmoothRat

section FourFaceK0

/-! ## Section 3: Master 4-Face Decoupled `SmoothRat` Engine at `k_up = 0` -/

variable {K : Type*} [fieldK : Field K]

/-- Two-point Wronskian vanishing lemma: if `P(u₁) * A(u₂) = P(u₂) * A(u₁)` for `u₁ ≠ u₂` along `lagW3 m`
(with `f top4V = 0`), then `eval f (solveWronskian P (lagW3 m)) = 0`! -/
lemma eval_solveWronskian_eq_zero_of_two_points {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (m : Fin 4) {f : Vertex 4 → K} (htop : f top4V = 0)
    {u₁ u₂ : K} (hne : u₁ ≠ u₂)
    (heq : eval (Function.update f (lagW3 m) u₁) P * eval (Function.update f (lagW3 m) u₂) (pderiv top4V P) =
           eval (Function.update f (lagW3 m) u₂) P * eval (Function.update f (lagW3 m) u₁) (pderiv top4V P)) :
    eval f (solveWronskian P (lagW3 m)) = 0 := by
  have hP1 := eval_update_of_degreeOf_le_one (hMA (lagW3 m)) f u₁
  have hP2 := eval_update_of_degreeOf_le_one (hMA (lagW3 m)) f u₂
  have hA1 := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 m)) f u₁
  have hA2 := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 m)) f u₂
  have htop0 : Function.update f (lagW3 m) 0 top4V = 0 := by
    rw [Function.update_of_ne (lagW3_ne_top4V m).symm, htop]
  have hwr := eval_pderiv_lagW3_mul_P_eq hMA m (a := Function.update f (lagW3 m) 0) htop0
  have hdA0 : eval (Function.update f (lagW3 m) 0) (pderiv (lagW3 m) (pderiv top4V P)) =
      eval f (pderiv (lagW3 m) (pderiv top4V P)) :=
    eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (isMultiAffine_pderiv_top4V hMA (lagW3 m))) f 0
  have hdP0 : eval (Function.update f (lagW3 m) 0) (pderiv (lagW3 m) P) = eval f (pderiv (lagW3 m) P) :=
    eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (hMA (lagW3 m))) f 0
  have hW0 : eval (Function.update f (lagW3 m) 0) (solveWronskian P (lagW3 m)) =
      eval f (solveWronskian P (lagW3 m)) :=
    eval_update_solveWronskian_self hMA (lagW3 m) f 0
  rw [hdA0, hdP0, hW0] at hwr
  rw [hP1, hP2, hA1, hA2] at heq
  have hmul : (u₂ - u₁) * eval f (solveWronskian P (lagW3 m)) = 0 := by
    linear_combination heq - (u₂ - u₁) * hwr
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)

private lemma weight_insertNth_true_eq' (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) k true v) = Cube.weight v + 1 := by
  revert k v; decide

private lemma mv_eq_of_eval_eq' [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {p q : MvPolynomial σ K} (h : ∀ a : σ → K, eval a p = eval a q) : p = q := by
  by_contra hne
  obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [map_sub] at ha; exact ha (sub_eq_zero.mpr (h a))

private lemma pderiv_eq_zero_of_degreeOf_zero {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ K} {i : σ} (h : f.degreeOf i = 0) : pderiv i f = 0 :=
  pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; omega)

private lemma degreeOf_zero_of_pderiv_zero [CharZero K] {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ K} {i : σ} (h : pderiv i f = 0) : f.degreeOf i = 0 := by
  by_contra hne
  have hmem : i ∈ f.vars := mem_vars_iff_degreeOf_ne_zero.mpr hne
  rw [mem_vars_iff_mem_support] at hmem
  obtain ⟨d, hd, hdi⟩ := hmem
  have hdi_pos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdi)
  let d' : σ →₀ ℕ := d - Finsupp.single i 1
  have h1 : (pderiv i f).coeff d' = 0 := by rw [h]; simp
  rw [coeff_pderiv] at h1
  have hadd : d' + Finsupp.single i 1 = d := by
    ext j; by_cases hj : j = i
    · subst hj; simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [d', hj]
  rw [hadd] at h1
  have hcast : ((d' i + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d' i)
  have hcast' : (d' i : K) + 1 ≠ 0 := by simpa using hcast
  exact (mem_support_iff.mp hd) ((mul_eq_zero.mp h1).resolve_right hcast')

private lemma degreeOf_pderiv_le {σ : Type*} [DecidableEq σ] (Q : MvPolynomial σ K) (u v : σ) :
    (pderiv u Q).degreeOf v ≤ Q.degreeOf v := by
  rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hd
  have hm : d + Finsupp.single u 1 ∈ Q.support := mem_support_iff.mpr (left_ne_zero_of_mul hd)
  have hle := monomial_le_degreeOf v hm
  simp only [Finsupp.add_apply] at hle; omega

private lemma lagW1_lagW1Idx {v : Vertex 4} (hv : Cube.weight v = 1) : lagW1 (lagW1Idx v) = v := by
  revert v hv; decide

private lemma degreeOf_solveWronskian_top4V' {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (w : Vertex 4) : (solveWronskian P w).degreeOf top4V = 0 := by
  have hA0 : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_zero (hMA top4V)
  have hB0 : (topFreeB P).degreeOf top4V = 0 := by
    unfold topFreeB
    let sub0 : Vertex 4 → MvPolynomial (Vertex 4) K := Function.update X top4V (C 0)
    have hstep : ∀ S : MvPolynomial (Vertex 4) K, (aeval sub0 S).degreeOf top4V = 0 := by
      intro S; induction S using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        rw [map_add]; have := degreeOf_add_le top4V (aeval sub0 p) (aeval sub0 q); omega
      | mul_X p v hp =>
        rw [map_mul, aeval_X]
        by_cases hv : v = top4V
        · subst hv; simp [sub0]
        · rw [show sub0 v = X v by simp [sub0, hv]]
          have := degreeOf_mul_le top4V (aeval sub0 p) (X v)
          rw [degreeOf_X, ite_eq_right (Ne.symm hv)] at this; omega
    exact hstep P
  have hdA0 : (pderiv w (pderiv top4V P)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ w top4V).trans (le_of_eq hA0))
  have hdB0 : (pderiv w (topFreeB P)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ w top4V).trans (le_of_eq hB0))
  unfold solveWronskian
  exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le
    ((degreeOf_mul_le _ _ _).trans (by rw [hB0, hdA0]))
    ((degreeOf_mul_le _ _ _).trans (by rw [hdB0, hA0]))))

private lemma eval_topProfile_pderiv_lagW3_topA {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ : K) (y : Fin 4 → K) (m : Fin 4) :
    eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) (pderiv top4V P)) =
      eval y (pderiv m (topA P x₀ x₁ x₂)) := by
  have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ m) y 1
  have g1 := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 m))
    (topProfile x₀ x₁ x₂ y 0) 1
  have htp (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
      Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
    funext v; by_cases hv : v = lagW3 m
    · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
    · rw [Function.update_of_ne hv]; unfold topProfile
      split_ifs with h0' h1' h2' h3'
      · rfl
      · rfl
      · rfl
      · have hne : lagW3Idx v ≠ m := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
        simp [hne]
      · rfl
  simp only [eval_topA, htp] at h1
  linear_combination h1 - g1

private lemma evalMv_num_eval0_of_den1 {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → SmoothRat K) (Q : MvPolynomial σ K) (hden : (SmoothRat.evalMv f Q).den = 1) :
    (SmoothRat.evalMv f Q).num.eval 0 = eval (fun v ↦ (f v).val0) Q := by
  have h1 := SmoothRat.evalMv_val0 f Q
  change (SmoothRat.evalMv f Q).num.eval 0 / (SmoothRat.evalMv f Q).den.eval 0 = _ at h1
  rwa [hden, Polynomial.eval_one, div_one] at h1

private lemma smoothRat_ext {a b : SmoothRat K} (hn : a.num = b.num) (hd : a.den = b.den) : a = b := by
  cases a; cases b; simp_all

/-! ### Exact 5-cube coordinate extractors for `k_up = 0` -/

def w1Idx5 (w : Cube.InitialVertex 4) : Fin 5 :=
  if w.1 0 then 0 else if w.1 1 then 1 else if w.1 2 then 2 else if w.1 3 then 3 else 4

def e0Idx5 (w : Cube.InitialVertex 4) : Fin 4 :=
  if w.1 1 then 0 else if w.1 2 then 1 else if w.1 3 then 2 else 3

def u0Idx5 (w : Cube.InitialVertex 4) : Fin 4 :=
  if !w.1 1 then 0 else if !w.1 2 then 1 else if !w.1 3 then 2 else 3

def embLowK0 (r : Fin 4) : Fin 16 → Fin 24 := fun i ↦
  if i.1 = 0 then 0
  else if i.1 = 1 then 1
  else if i.1 = 2 then 2
  else if h1 : i.1 < 7 then ⟨3 + (r.succ.succAbove ⟨i.1 - 3, by omega⟩).1, by omega⟩
  else if h2 : i.1 < 10 then
    -- `lagW2 0, 1, 2` have bit `0 = false`, so they map to `de` (indices `12..17`)!
    ⟨12 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) r.succ false (lagW2 ⟨i.1 - 7, by omega⟩)))).1, by omega⟩
  else if h3 : i.1 < 13 then
    -- `lagW2 3, 4, 5` have bit `0 = true`, so they map to `e0/de0` (indices `8..11`)!
    ⟨8 + (e0Idx5 ⟨Fin.insertNth (α := fun _ ↦ Bool) r.succ false (lagW2 ⟨i.1 - 7, by omega⟩), by
      rw [weight_insertNth_false_eq]
      have hw2 : Cube.weight (lagW2 ⟨i.1 - 7, by omega⟩) = 2 := by
        generalize (⟨i.1 - 7, by omega⟩ : Fin 6) = s; revert s; decide
      omega⟩).1, by omega⟩
  else
    ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) r.succ false (lagW3 ⟨i.1 - 12, by omega⟩)))).1, by omega⟩

lemma embLowK0_injective (r : Fin 4) : Function.Injective (embLowK0 r) := by
  revert r; decide

lemma embLowK0_zero (r : Fin 4) : embLowK0 r 0 = 0 := by revert r; decide
lemma embLowK0_one (r : Fin 4) : embLowK0 r 1 = 1 := by revert r; decide
lemma embLowK0_two (r : Fin 4) : embLowK0 r 2 = 2 := by revert r; decide

lemma embLowK0_1_in_8_12 (t : Fin 16) (h : 8 ≤ (embLowK0 1 t).1 ∧ (embLowK0 1 t).1 < 12) :
    t = 10 ∨ t = 11 ∨ t = 12 := by revert t h; decide

lemma embLowK0_1_not_8_12 (s : Fin 16) (h : s ≠ 10 ∧ s ≠ 11 ∧ s ≠ 12 ∧ s ≠ 2) :
    ¬ (8 ≤ (embLowK0 1 s).1 ∧ (embLowK0 1 s).1 < 12) := by revert s h; decide

lemma w1Idx5_insertNth_true_zero (v : Vertex 4) (hv : Cube.weight v = 0) :
    w1Idx5 ⟨Fin.insertNth (α := fun _ ↦ Bool) 0 true v, by rw [weight_insertNth_true_eq']; omega⟩ = 0 := by
  revert v hv; decide

lemma e0Idx5_insertNth_true_zero (v : Vertex 4) (hv : Cube.weight v = 1) :
    e0Idx5 ⟨Fin.insertNth (α := fun _ ↦ Bool) 0 true v, by rw [weight_insertNth_true_eq']; omega⟩ = lagW1Idx v := by
  revert v hv; decide

lemma u0Idx5_insertNth_false_zero (v : Vertex 4) (hv : Cube.weight v = 3) :
    u0Idx5 ⟨Fin.insertNth (α := fun _ ↦ Bool) 0 false v, by rw [weight_insertNth_false_eq]; omega⟩ = lagW3Idx v := by
  revert v hv; decide

lemma insertNth_false_succ_eq_u0_iff (r : Fin 4) (v : Vertex 4)
    (hv : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r.succ false v) < 4) :
    (Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r.succ false v) = 3 ∧
      Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0 = false) ↔ v = lagW3 0 := by
  revert r v hv; decide

lemma u0Idx5_insertNth_false_succ_lagW3_0 (r : Fin 4) :
    u0Idx5 ⟨Fin.insertNth (α := fun _ ↦ Bool) r.succ false (lagW3 0), by revert r; decide⟩ = r := by
  revert r; decide

lemma insertNth_true_succ_ne_u0_self (r : Fin 4) (v : Vertex 4)
    (hv : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r.succ true v) < 4) :
    ¬ (Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r.succ true v) = 3 ∧
       Fin.insertNth (α := fun _ ↦ Bool) r.succ true v 0 = false ∧
       u0Idx5 ⟨Fin.insertNth (α := fun _ ↦ Bool) r.succ true v, hv⟩ = r) := by
  revert r v hv; decide

lemma missCoord_insertNth_true_eq (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
    missCoord (Fin.insertNth (α := fun _ ↦ Bool) k true v) = k.succAbove (lagW3Idx v) := by
  revert k v hv; decide

/-- The 3 edges of `w : Fin 6 → K` (on `{1, 2, 3, 4}`) appearing on `lower_{r.succ}` (`r : Fin 4`)
in slots `1, 2, 3`, with slot `0` set to `y0`! -/
def wSliceK0 (w : Fin 6 → K) (r : Fin 4) (y0 : K) : Fin 4 → K :=
  fun m ↦ if m = 0 then y0 else
    w (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) r.succ false (lagW3 m))))

/-- Base 4-cube `SmoothRat` assignment for `lower_{r.succ}` (`r : Fin 4`), with `lagW3 0` set to `const 0`
(so `α_r`, `β_r`, `dB_r`, `W_r` can be computed directly from it!). -/
noncomputable def baseLowerSRK0 (x₀ x₁ x₂ : K) (dv : Fin 5 → K) (e0 de0 : Fin 4 → K)
    (de w : Fin 6 → K) (r : Fin 4) : Vertex 4 → SmoothRat K :=
  fun v ↦
    if hv : Cube.weight (Fin.insertNth r.succ false v) < 4 then
      let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth r.succ false v, hv⟩
      if Cube.weight w5.1 = 0 then SmoothRat.const x₀
      else if Cube.weight w5.1 = 1 then SmoothRat.lin x₁ (dv (w1Idx5 w5))
      else if Cube.weight w5.1 = 2 then
        if w5.1 0 then SmoothRat.lin (e0 (e0Idx5 w5)) (de0 (e0Idx5 w5))
        else SmoothRat.lin x₂ (de (lagW2Idx (Fin.removeNth 0 w5.1)))
      else -- weight = 3
        if w5.1 0 then SmoothRat.const (w (lagW2Idx (Fin.removeNth 0 w5.1)))
        else SmoothRat.const 0
    else SmoothRat.const 0

lemma baseLowerSRK0_top4V (x₀ x₁ x₂ : K) (dv : Fin 5 → K) (e0 de0 : Fin 4 → K)
    (de w : Fin 6 → K) (r : Fin 4) :
    baseLowerSRK0 x₀ x₁ x₂ dv e0 de0 de w r top4V = SmoothRat.const 0 := by
  unfold baseLowerSRK0
  have hwt : ¬ Cube.weight (Fin.insertNth r.succ false top4V) < 4 := by revert r; decide
  rw [dite_eq_right hwt]

lemma baseLowerSRK0_val0_stage1 (x₀ x₁ x₂ : K) (dv : Fin 5 → K) (de0 : Fin 4 → K)
    (de w : Fin 6 → K) (r : Fin 4) :
    (fun v ↦ (baseLowerSRK0 x₀ x₁ x₂ dv (fun _ ↦ x₂) de0 de w r v).val0) =
      topProfile x₀ x₁ x₂ (wSliceK0 w r 0) 0 := by
  funext v
  unfold baseLowerSRK0 topProfile wSliceK0
  by_cases hv : Cube.weight (Fin.insertNth r.succ false v) < 4
  · rw [dite_eq_left hv]
    have hwt_eq : Cube.weight (Fin.insertNth r.succ false v) = Cube.weight v := weight_insertNth_false_eq r.succ v
    dsimp only; rw [hwt_eq]
    by_cases h0 : Cube.weight v = 0
    · simp [h0, SmoothRat.val0_const]
    · by_cases h1 : Cube.weight v = 1
      · simp [h1, SmoothRat.val0_lin]
      · by_cases h2 : Cube.weight v = 2
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
          split_ifs <;> simp [SmoothRat.val0_lin]
        · have hle := Cube.CountingCompletion.weight_le v
          have h3 : Cube.weight v = 3 := by omega
          simp only [h3, ↓reduceIte]
          have hlag : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3).symm
          by_cases hm0 : lagW3Idx v = 0
          · have hv0 : v = lagW3 0 := by rw [hlag, hm0]
            have hbit : Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0 = false := by
              rw [hv0]; clear hv hwt_eq h0 h1 h2 hle h3 hlag hm0 hv0 v; revert r; decide
            simp [hbit, hm0, SmoothRat.val0_const]
          · have hbit : Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0 = true := by
              rw [hlag]; generalize lagW3Idx v = m at hm0 ⊢
              clear hv hwt_eq h0 h1 h2 hle h3 hlag v; revert r m hm0; decide
            simp [hbit, hm0, SmoothRat.val0_const, ← hlag]
  · rw [dite_eq_right hv, SmoothRat.val0_const]
    have hwt4 : Cube.weight v = 4 := by
      have h1 := weight_insertNth_false_eq r.succ v
      have h2 := Cube.CountingCompletion.weight_le v; omega
    simp [hwt4]

lemma baseLowerSRK0_val0_lagW3_0 (x₀ x₁ x₂ : K) (dv : Fin 5 → K) (e0 de0 : Fin 4 → K)
    (de w : Fin 6 → K) (r : Fin 4) :
    (baseLowerSRK0 x₀ x₁ x₂ dv e0 de0 de w r (lagW3 0)) = SmoothRat.const 0 := by
  unfold baseLowerSRK0
  have hv : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r.succ false (lagW3 0)) < 4 := by revert r; decide
  have hwt : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r.succ false (lagW3 0)) = 3 := by revert r; decide
  have hbit : Fin.insertNth (α := fun _ ↦ Bool) r.succ false (lagW3 0) 0 = false := by revert r; decide
  simp [hwt, hbit]

/-- Index map `syncW : Fin 6 → Fin 6` sending the `w`-edges of `lower_2` (`r = 1`) to match `lower_1` (`r = 0`)
while fixing all 3 `w`-edges of `lower_1` (`r = 0`)! -/
def syncW : Fin 6 → Fin 6 := fun s ↦
  if s = lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) 2 false (lagW3 2))) then
    lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) 1 false (lagW3 2)))
  else if s = lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) 2 false (lagW3 3))) then
    lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) 1 false (lagW3 3)))
  else s

include fieldK in
lemma wSliceK0_syncW_zero (w : Fin 6 → K) (y0 : K) :
    wSliceK0 (w ∘ syncW) 0 y0 = wSliceK0 w 0 y0 := by
  funext m; unfold wSliceK0
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, Function.comp_apply]
    congr 1; revert m hm; decide

include fieldK in
lemma wSliceK0_syncW_one (w : Fin 6 → K) (y0 : K) :
    wSliceK0 (w ∘ syncW) 1 y0 = wSliceK0 w 0 y0 := by
  funext m; unfold wSliceK0
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte, Function.comp_apply]
    congr 1; revert m hm; decide

lemma wSliceK0_m1_eq (w : Fin 6 → K) :
    (wSliceK0 w 0 0 1 = wSliceK0 w 0 0 1) ∧
    (wSliceK0 w 1 0 1 = wSliceK0 w 0 0 1) ∧
    (wSliceK0 w 2 0 1 = wSliceK0 w 0 0 2) ∧
    (wSliceK0 w 3 0 1 = wSliceK0 w 0 0 3) := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> (unfold wSliceK0; simp; congr 1)

/-- Helper: if `p * q` has `degreeOf i = 0` in `MvPolynomial σ K` (`[CharZero K]`), `p ≠ 0`, and `p.degreeOf i = 0`,
then `q.degreeOf i = 0`! (5-line proof via `pderiv i`!) -/
lemma degreeOf_eq_zero_of_mul_eq_zero_right [CharZero K] {σ : Type*} [DecidableEq σ]
    {p q : MvPolynomial σ K} {i : σ} (hp : p ≠ 0) (hp0 : p.degreeOf i = 0)
    (hmul : (p * q).degreeOf i = 0) : q.degreeOf i = 0 := by
  have hdp : pderiv i p = 0 := pderiv_eq_zero_of_degreeOf_zero hp0
  have hdpq : pderiv i (p * q) = 0 := pderiv_eq_zero_of_degreeOf_zero hmul
  have hleib : pderiv i (p * q) = p * pderiv i q + q * pderiv i p := by
    simp [smul_eq_mul]
  rw [hdp, mul_zero, add_zero] at hleib
  have h0 : p * pderiv i q = 0 := hleib.symm.trans hdpq
  exact degreeOf_zero_of_pderiv_zero ((mul_eq_zero.mp h0).resolve_left hp)

/-- Helper: if `a * S^2 + b * S + c = 0` for all `S : K` outside a finite set, then `a = 0 ∧ b = 0`! -/
lemma eq_zero_of_quad_cofinite [Infinite K] {a b c : K} (bad : Finset K)
    (h : ∀ S : K, S ∉ bad → a * S ^ 2 + b * S + c = 0) : a = 0 ∧ b = 0 := by
  let p : Polynomial K := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hp0 : p = 0 := by
    by_contra hne
    have hinf : Set.Infinite {S : K | S ∉ bad ∧ p.eval S ≠ 0} := by
      classical
      refine (Set.infinite_univ.sdiff (bad ∪ p.roots.toFinset).finite_toSet).mono ?_
      intro S hS
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union,
        Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, not_or] at hS
      exact hS
    obtain ⟨S, hSb, hSp⟩ := hinf.nonempty
    apply hSp
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact h S hSb
  constructor
  · have h2 := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp0
    simp [p] at h2; exact h2
  · have h1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) hp0
    simp [p] at h1; exact h1

/-- Helper: if `A = B * C` (`B ≠ 0`) and `A`, `B` are both invariant under updating coordinate `i : Fin n`,
then `C` is ALSO invariant under updating coordinate `i`! (10-line proof without `pderiv` or `degreeOf`!) -/
lemma eval_update_eq_of_mul_eq [Infinite K] {n : ℕ} {A B C : MvPolynomial (Fin n) K} (i : Fin n)
    (hB : B ≠ 0) (heq : A = B * C)
    (hA_inv : ∀ (g : Fin n → K) (c : K), eval (Function.update g i c) A = eval g A)
    (hB_inv : ∀ (g : Fin n → K) (c : K), eval (Function.update g i c) B = eval g B) :
    ∀ (g : Fin n → K) (c : K), eval (Function.update g i c) C = eval g C := by
  let emb : Fin n → Fin (n + 1) := fun j ↦ ⟨j.1, by omega⟩
  have hemb : Function.Injective emb := fun a b h' ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h')
  let pDiff : MvPolynomial (Fin (n + 1)) K :=
    aeval (fun j : Fin n ↦ if j = i then X ⟨n, by omega⟩ else X (emb j)) C - rename emb C
  have hprod : rename emb B * pDiff = 0 := by
    apply mv_eq_of_eval_eq'; intro G
    rw [map_zero, map_mul, map_sub, eval_rename, eval_rename, eval_aeval_eq]
    set g : Fin n → K := G ∘ emb
    set c : K := G ⟨n, by omega⟩
    have harg : (fun j : Fin n ↦ eval G (if j = i then X ⟨n, by omega⟩ else X (emb j))) =
        Function.update g i c := by
      funext j; by_cases hj : j = i
      · subst hj; simp [c]
      · simp [hj, g]
    rw [harg]
    have hmul_eq : eval g B * eval (Function.update g i c) C = eval g B * eval g C := by
      calc eval g B * eval (Function.update g i c) C
          = eval (Function.update g i c) B * eval (Function.update g i c) C := by rw [hB_inv g c]
        _ = eval (Function.update g i c) (B * C) := (map_mul _ _ _).symm
        _ = eval (Function.update g i c) A := by rw [heq]
        _ = eval g A := hA_inv g c
        _ = eval g (B * C) := by rw [heq]
        _ = eval g B * eval g C := map_mul _ _ _
    linear_combination hmul_eq
  have hB' : rename emb B ≠ 0 := fun h0 ↦ hB (MvPolynomial.rename_injective emb hemb (by simpa using h0))
  have hpDiff0 : pDiff = 0 := (mul_eq_zero.mp hprod).resolve_left hB'
  intro g c
  let G : Fin (n + 1) → K := fun j ↦ if h : j.1 < n then g ⟨j.1, h⟩ else c
  have hev := congrArg (eval G) hpDiff0
  rw [map_zero, map_sub, eval_rename, eval_aeval_eq] at hev
  have hGemb : G ∘ emb = g := funext fun j ↦ by simp [G, emb, j.isLt]
  have harg : (fun j : Fin n ↦ eval G (if j = i then X ⟨n, by omega⟩ else X (emb j))) =
      Function.update g i c := by
    funext j; by_cases hj : j = i
    · subst hj; simp [G]
    · simp [hj, G, emb, j.isLt]
  rw [harg, hGemb] at hev
  exact sub_eq_zero.mp hev

/-- Helper: `topA P x₁ x₂ x₃` cannot vanish for ALL `(y₁, y₂, y₃)` at a fixed `y₀`, when `diagTaylor1Vec x₃ (topA P x₁ x₂ x₃) 0 ≠ 0`! -/
lemma exists_topA_ne_zero_fixed_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hL : layerPoly P = 0)
    {x₁ x₂ x₃ c₀ : K} (hd0 : diagTaylor1Vec c₀ (topA P x₁ x₂ x₃) 0 ≠ 0) (y₀ : K) :
    ∃ y₁ y₂ y₃ : K, eval ![y₀, y₁, y₂, y₃] (topA P x₁ x₂ x₃) ≠ 0 := by
  by_contra hall; push Not at hall
  -- `topA(y₀, y₁, y₂, y₃) = 0` for all `y₁, y₂, y₃` → `topA` has `eval (y₀, c, c, c) = 0` AND `eval (c, c, c, c) = 0`!
  -- By multiaffinity in `y₀`: `eval (c, c, c, c) = (c - y₀) * diagTaylor1Vec c topA 0 + eval (y₀, c, c, c)`!
  -- Therefore `(c - y₀) * diagTaylor1Vec c topA 0 = 0` for ALL `c : K`!
  -- Wait: for `c ≠ y₀` that forces `diagTaylor1Vec c topA 0 = 0`, contradicting `hd0` as a polynomial in `c`!
  have hzero (c : K) (hc : c ≠ y₀) : diagTaylor1Vec c (topA P x₁ x₂ x₃) 0 = 0 := by
    have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₁ x₂ x₃ 0) (fun _ : Fin 4 ↦ c) c
    have h2 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₁ x₂ x₃ 0) (fun _ : Fin 4 ↦ c) y₀
    rw [Function.update_eq_self] at h1
    have hd := eval_diag_topA_eq_zero hMA hL x₁ x₂ x₃ c
    have hy0 : eval (Function.update (fun _ : Fin 4 ↦ c) 0 y₀) (topA P x₁ x₂ x₃) = 0 := by
      have harg : Function.update (fun _ : Fin 4 ↦ c) 0 y₀ = ![y₀, c, c, c] := by
        funext m; fin_cases m <;> simp
      rw [harg]; exact hall c c c
    rw [hd] at h1; rw [hy0] at h2
    have hmul : (c - y₀) * diagTaylor1Vec c (topA P x₁ x₂ x₃) 0 = 0 := by
      unfold diagTaylor1Vec; linear_combination h2 - h1
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc)
  -- `diagPoly4 (pderiv 0 (topA P x₁ x₂ x₃))` vanishes on all `c ≠ y₀`, hence vanishes identically, contradicting `hd0`!
  let dp : Polynomial K := aeval (fun _ : Fin 4 ↦ Polynomial.X) (pderiv 0 (topA P x₁ x₂ x₃))
  have hdp_ev (c : K) : dp.eval c = diagTaylor1Vec c (topA P x₁ x₂ x₃) 0 := by
    change (Polynomial.evalRingHom c) (eval₂ Polynomial.C (fun _ : Fin 4 ↦ Polynomial.X) (pderiv 0 (topA P x₁ x₂ x₃))) = _
    rw [MvPolynomial.eval₂_comp_left]; unfold diagTaylor1Vec MvPolynomial.eval
    congr 1
    · ext x; simp
    · funext _; simp
  have hdp_zero : dp = 0 := by
    by_contra hne
    have hinf : Set.Infinite {c : K | (dp * (Polynomial.X - Polynomial.C y₀)).eval c ≠ 0} := by
      classical
      have hprod : dp * (Polynomial.X - Polynomial.C y₀) ≠ 0 :=
        mul_ne_zero hne (Polynomial.X_sub_C_ne_zero y₀)
      refine (Set.infinite_univ.sdiff (dp * (Polynomial.X - Polynomial.C y₀)).roots.toFinset.finite_toSet).mono ?_
      intro c hc
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_coe,
        Multiset.mem_toFinset, Polynomial.mem_roots hprod, Polynomial.IsRoot.def] at hc ⊢
      exact hc
    obtain ⟨c, hc⟩ := hinf.nonempty
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, hdp_ev] at hc
    exact left_ne_zero_of_mul hc (hzero c (sub_ne_zero.mp (right_ne_zero_of_mul hc)))
  exact hd0 (by rw [← hdp_ev c₀, hdp_zero, Polynomial.eval_zero])

/-! ### Top-level K0 polynomial definitions (semireducible for fast elaboration) -/

noncomputable def aLK0 (isStage2 : Bool) : Vertex 4 → MvPolynomial (Fin 16) K := fun v ↦
  if Cube.weight v = 0 then X 0
  else if Cube.weight v = 1 then X 1
  else if Cube.weight v = 2 then
    if (lagW2Idx v).1 < 3 then X 2
    else (if isStage2 then X ⟨7 + (lagW2Idx v).1, by omega⟩ else X 2)
  else if Cube.weight v = 3 then
    if lagW3Idx v = 0 then 0 else X ⟨12 + (lagW3Idx v).1, by omega⟩
  else 0

noncomputable def bLK0 (isStage2 : Bool) : Vertex 4 → MvPolynomial (Fin 16) K := fun v ↦
  if Cube.weight v = 1 then (if isStage2 then X ⟨3 + (lagW1Idx v).1, by omega⟩ else 0)
  else if Cube.weight v = 2 then
    if (lagW2Idx v).1 < 3 then X ⟨7 + (lagW2Idx v).1, by omega⟩
    else (if isStage2 then 0 else X ⟨7 + (lagW2Idx v).1, by omega⟩)
  else 0

def gX₀K0 (g : Fin 24 → K) := g 0
def gX₁K0 (g : Fin 24 → K) := g 1
def gX₂K0 (g : Fin 24 → K) := g 2
def gDvK0 (isStage2 : Bool) (g : Fin 24 → K) : Fin 5 → K := fun i ↦ if isStage2 then g ⟨3 + i.1, by omega⟩ else 0
def gE0K0 (isStage2 : Bool) (g : Fin 24 → K) : Fin 4 → K := fun j ↦ if isStage2 then g ⟨8 + j.1, by omega⟩ else g 2
def gDe0K0 (isStage2 : Bool) (g : Fin 24 → K) : Fin 4 → K := fun j ↦ if isStage2 then 0 else g ⟨8 + j.1, by omega⟩
def gDeK0 (g : Fin 24 → K) : Fin 6 → K := fun s ↦ g ⟨12 + s.1, by omega⟩
def gWK0 (g : Fin 24 → K) : Fin 6 → K := fun s ↦ g ⟨18 + s.1, by omega⟩

noncomputable def βPolyK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r : Fin 4) : MvPolynomial (Fin 24) K :=
  aeval (fun v ↦ rename (embLowK0 r) (aLK0 isStage2 v)) (pderiv (lagW3 0) (pderiv top4V P))

noncomputable def αPolyK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r : Fin 4) : MvPolynomial (Fin 24) K :=
  aeval (fun v ↦ if v = lagW3 0 then 0 else rename (embLowK0 r) (aLK0 isStage2 v)) (pderiv top4V P)

noncomputable def DβK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  ∏ r : Fin 4, βPolyK0 P isStage2 r

noncomputable def tNumK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r : Fin 4) : MvPolynomial (Fin 24) K :=
  -αPolyK0 P isStage2 r * ∏ s ∈ Finset.univ.erase r, βPolyK0 P isStage2 s

noncomputable def β0Low0PolyK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  clearEvalMv (fun v ↦
    if Cube.weight v = 0 then X 0 * DβK0 P isStage2
    else if Cube.weight v = 1 then X 1 * DβK0 P isStage2
    else if Cube.weight v = 2 then X 2 * DβK0 P isStage2
    else if Cube.weight v = 3 then tNumK0 P isStage2 (lagW3Idx v)
    else 0) (DβK0 P isStage2) (pderiv (lagW3 0) (pderiv top4V P))

noncomputable def A0Low0PolyRawK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  clearEvalMv (fun v ↦
    if Cube.weight v = 0 then X 0 * DβK0 P isStage2
    else if Cube.weight v = 1 then X 1 * DβK0 P isStage2
    else if Cube.weight v = 2 then X 2 * DβK0 P isStage2
    else if Cube.weight v = 3 then tNumK0 P isStage2 (lagW3Idx v)
    else 0) (DβK0 P isStage2) (pderiv top4V P)

noncomputable def upSubBaseK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4)
    (y : Fin 4 → K) : Vertex 4 → MvPolynomial (Fin 24) K := fun v ↦
  if hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then
    let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth r_kill.succ true v, hv⟩
    if Cube.weight w5.1 = 0 then X 0 * DβK0 P isStage2
    else if Cube.weight w5.1 = 1 then X 1 * DβK0 P isStage2
    else if Cube.weight w5.1 = 2 then
      if w5.1 0 then (if isStage2 then X ⟨8 + (e0Idx5 w5).1, by omega⟩ * DβK0 P isStage2 else X 2 * DβK0 P isStage2)
      else X 2 * DβK0 P isStage2
    else
      if w5.1 0 then X ⟨18 + (lagW2Idx (Fin.removeNth 0 w5.1)).1, by omega⟩ * DβK0 P isStage2
      else tNumK0 P isStage2 (u0Idx5 w5)
  else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then C (y (lagW3Idx v)) * DβK0 P isStage2
  else 0

noncomputable def upPolyAK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4)
    (y : Fin 4 → K) : MvPolynomial (Fin 24) K :=
  clearEvalMv (upSubBaseK0 P isStage2 r_kill y) (DβK0 P isStage2) (pderiv top4V P)

noncomputable def up0Sub28K0 (isStage2 : Bool) : Vertex 4 → MvPolynomial (Fin 28) K := fun v ↦
  if Cube.weight v = 0 then X 1
  else if Cube.weight v = 1 then (if isStage2 then X ⟨8 + (lagW1Idx v).1, by omega⟩ else X 2)
  else if Cube.weight v = 2 then X ⟨18 + (lagW2Idx v).1, by omega⟩
  else if Cube.weight v = 3 then X ⟨24 + (lagW3Idx v).1, by omega⟩
  else 0

noncomputable def WkillPolyK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4) :
    MvPolynomial (Fin 28) K :=
  aeval (up0Sub28K0 isStage2) (solveWronskian P (lagW3 r_kill))

noncomputable def sub16Low0K0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (i : Fin 16) :
    MvPolynomial (Fin 24) K :=
  if i.1 = 0 then X 0 * DβK0 P isStage2
  else if i.1 = 1 then X 1 * DβK0 P isStage2
  else if i.1 = 2 then X 2 * DβK0 P isStage2
  else if h1 : i.1 < 7 then (if isStage2 then X ⟨3 + (i.1 - 3 + 1), by omega⟩ * DβK0 P isStage2 else 0)
  else if h2 : i.1 < 10 then X ⟨12 + (i.1 - 7), by omega⟩ * DβK0 P isStage2
  else if h3 : i.1 < 13 then (if isStage2 then X 2 * DβK0 P isStage2 else X ⟨12 + (i.1 - 7), by omega⟩ * DβK0 P isStage2)
  else tNumK0 P isStage2 ⟨i.1 - 12, by omega⟩

noncomputable def Wlow0PolyK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool)
    (Ck : MvPolynomial (Fin 16) K) : MvPolynomial (Fin 24) K :=
  clearEvalMv (sub16Low0K0 P isStage2) (DβK0 P isStage2) Ck

noncomputable def dB0Low0PolyK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  clearEvalMv (fun v ↦
    if Cube.weight v = 0 then X 0 * DβK0 P isStage2
    else if Cube.weight v = 1 then X 1 * DβK0 P isStage2
    else if Cube.weight v = 2 then X 2 * DβK0 P isStage2
    else if Cube.weight v = 3 then tNumK0 P isStage2 (lagW3Idx v)
    else 0) (DβK0 P isStage2) (pderiv (lagW3 0) P)

noncomputable def dB1BasePolyK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  aeval (fun v ↦ rename (embLowK0 1) (aLK0 isStage2 v)) (pderiv (lagW3 0) P)

noncomputable def β0Low0sK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  DβK0 P isStage2 ^ (pderiv (lagW3 0) P).totalDegree * β0Low0PolyK0 P isStage2

noncomputable def dB0Low0sK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  DβK0 P isStage2 ^ (pderiv (lagW3 0) (pderiv top4V P)).totalDegree * dB0Low0PolyK0 P isStage2

noncomputable def DallK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  DβK0 P isStage2 * β0Low0sK0 P isStage2

noncomputable def z0StarNumK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  -dB0Low0sK0 P isStage2 * DβK0 P isStage2

noncomputable def b1NumK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  -dB1BasePolyK0 P isStage2 * (∏ s ∈ Finset.univ.erase (1 : Fin 4), βPolyK0 P isStage2 s) * β0Low0sK0 P isStage2

noncomputable def y3StarNumK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (q4 : K) : MvPolynomial (Fin 24) K :=
  C q4 * DallK0 P isStage2

noncomputable def upSubB2K0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4)
    (y0 y1 y2 y3 : MvPolynomial (Fin 24) K) : Vertex 4 → MvPolynomial (Fin 24) K := fun v ↦
  if _hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then
    upSubBaseK0 P isStage2 r_kill (fun _ ↦ 0) v * β0Low0sK0 P isStage2
  else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
    match lagW3Idx v with
    | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3
  else 0

noncomputable def v1PolyK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4) (q4 : K) :
    MvPolynomial (Fin 24) K :=
  clearEvalMv (upSubB2K0 P isStage2 r_kill (z0StarNumK0 P isStage2) 0 (b1NumK0 P isStage2) (y3StarNumK0 P isStage2 q4))
    (DallK0 P isStage2) (pderiv (lagW3 1) (pderiv top4V P))

noncomputable def v12PolyK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4) (q4 : K) :
    MvPolynomial (Fin 24) K :=
  clearEvalMv (upSubB2K0 P isStage2 r_kill (z0StarNumK0 P isStage2) 0 0 (y3StarNumK0 P isStage2 q4))
    (DallK0 P isStage2) (pderiv (lagW3 1) (pderiv (lagW3 2) (pderiv top4V P)))

noncomputable def u1PolyK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4) (q4 : K) :
    MvPolynomial (Fin 24) K :=
  clearEvalMv (upSubB2K0 P isStage2 r_kill 0 0 (b1NumK0 P isStage2) (y3StarNumK0 P isStage2 q4))
    (DallK0 P isStage2) (pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv top4V P)))

noncomputable def v12sK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4) (q4 : K) :
    MvPolynomial (Fin 24) K :=
  DallK0 P isStage2 ^ (pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv top4V P))).totalDegree *
    v12PolyK0 P isStage2 r_kill q4

noncomputable def u1sK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4) (q4 : K) :
    MvPolynomial (Fin 24) K :=
  DallK0 P isStage2 ^ (pderiv (lagW3 1) (pderiv (lagW3 2) (pderiv top4V P))).totalDegree *
    u1PolyK0 P isStage2 r_kill q4

noncomputable def badEPolyK0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4)
    (Ck : MvPolynomial (Fin 16) K) (q4 : K) : MvPolynomial (Fin 24) K :=
  DβK0 P isStage2 ^ (2 * (pderiv (lagW3 0) (pderiv top4V P)).totalDegree) *
    Wlow0PolyK0 P isStage2 Ck * (βPolyK0 P isStage2 1) ^ 2 * u1sK0 P isStage2 r_kill q4 -
  DβK0 P isStage2 ^ Ck.totalDegree * rename (embLowK0 1) Ck *
    β0Low0PolyK0 P isStage2 ^ 2 * v12sK0 P isStage2 r_kill q4

open Classical in
noncomputable def QBranch2K0 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4)
    (Ck : MvPolynomial (Fin 16) K) (q4 : K) : MvPolynomial (Fin 24) K :=
  if A0Low0PolyRawK0 P isStage2 = 0 ∧ Wlow0PolyK0 P isStage2 Ck ≠ 0 then
    if v1PolyK0 P isStage2 r_kill q4 ≠ 0 then v1PolyK0 P isStage2 r_kill q4
    else badEPolyK0 P isStage2 r_kill Ck q4
  else 1

def gdK0 (q : Fin 5 → K) : Fin 24 → K := fun i ↦
  if i.1 = 0 then q 0 else if i.1 = 1 then q 1 else if i.1 = 2 then q 2
  else if i.1 < 8 then 0 else if i.1 < 12 then q 2 else if i.1 < 18 then 0 else q 3

lemma k0_trailing_order [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hOm0 : OmegaZeroOnPin P Finset.univ 0)
    (isStage2 : Bool)
    (hStage : if isStage2 then OmegaZeroOnPin P F_w1 0 else ¬ OmegaZeroOnPin P F_w1 0) :
    ∃ k : ℕ, 0 < k ∧
      (∀ j < k, (evalLinPoly (aLK0 isStage2) (bLK0 isStage2) (solveWronskian P (lagW3 0))).coeff j = 0) ∧
      (evalLinPoly (aLK0 isStage2) (bLK0 isStage2) (solveWronskian P (lagW3 0))).coeff k ≠ 0 := by
  classical
  have hMA := h.multiAffine
  set W₀ := solveWronskian P (lagW3 0)
  let aL := aLK0 (K := K) isStage2
  let bL := bLK0 (K := K) isStage2
  have hL0 : (evalLinPoly aL bL W₀).coeff 0 = 0 := by
    apply mv_eq_of_eval_eq'; intro g; rw [show eval g 0 = 0 from map_zero _]
    have hmap := congrArg (fun p : Polynomial K ↦ p.coeff 0) (map_eval_evalLinPoly aL bL W₀ g)
    rw [Polynomial.coeff_map] at hmap; conv_rhs at hmap => rw [Polynomial.coeff_zero_eq_eval_zero]
    have hden1 : (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval g (aL v)) (eval g (bL v))) W₀).den = 1 := by
      simp [SmoothRat.evalMv, SmoothRat.lin]
    have hval0 : (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval g (aL v)) (eval g (bL v))) W₀).num.eval 0 =
        eval (fun v ↦ eval g (aL v)) W₀ := by
      have h1 := SmoothRat.evalMv_val0 (fun v ↦ SmoothRat.lin (eval g (aL v)) (eval g (bL v))) W₀
      change (SmoothRat.evalMv _ _).num.eval 0 / (SmoothRat.evalMv _ _).den.eval 0 = _ at h1
      rw [hden1, Polynomial.eval_one, div_one] at h1
      simpa [SmoothRat.val0_lin] using h1
    rw [hmap, hval0]
    cases isStage2
    · -- Stage 1: `eval g (aL v)` is on `pinProfile Finset.univ (g 1) (g 2)`!
      have hpf : (fun v ↦ eval g (aL v)) = pinProfile Finset.univ (g 1) (g 2) (fun v ↦ eval g (aL v)) := by
        funext v; unfold pinProfile; dsimp only [aL, aLK0]
        have hcase : (Cube.weight v = 1 ∧ ∃ j : Fin 4, v10OfVertex v = some (.inl j)) ∨
            (Cube.weight v = 2 ∧ ∃ s : Fin 6, v10OfVertex v = some (.inr s)) ∨
            (Cube.weight v ≠ 1 ∧ Cube.weight v ≠ 2 ∧ v10OfVertex v = none) := by revert v; decide
        rcases hcase with ⟨hw1, j, hj⟩ | ⟨hw2, s, hs⟩ | ⟨_, _, hnone⟩
        · simp [hj, hw1]
        · simp [hs, hw2]
        · simp [hnone]
      rw [hpf]; exact hOm0 (g 1) (g 2) _
    · -- Stage 2: `eval g (aL v)` is on `pinProfile F_w1 (g 1) 0`!
      have hpf : (fun v ↦ eval g (aL v)) = pinProfile F_w1 (g 1) 0 (fun v ↦ eval g (aL v)) := by
        funext v; rw [pinProfile_F_w1_eq]; by_cases hw1 : Cube.weight v = 1
        · simp [aL, aLK0, hw1]
        · simp [hw1]
      rw [hpf]; exact hStage (g 1) 0 _
  have hL1 : (evalLinPoly aL bL W₀).eval 1 ≠ 0 := by
    -- Pick a witness `a₀ : Vertex 4 → K` where `eval a₀ W₀ ≠ 0` (with `w1 = x₁` in Stage 1, arbitrary in Stage 2):
    have hex : ∃ a₀ : Vertex 4 → K, (isStage2 = false → ∀ v, Cube.weight v = 1 → a₀ v = a₀ (lagW1 0)) ∧
        eval a₀ W₀ ≠ 0 := by
      cases isStage2
      · unfold OmegaZeroOnPin at hStage; push Not at hStage
        obtain ⟨x₁, x₂, a₀, ha₀⟩ := hStage
        refine ⟨pinProfile F_w1 x₁ x₂ a₀, fun _ v hv ↦ ?_, ha₀⟩
        have h1 : Cube.weight (lagW1 0) = 1 := by decide
        rw [pinProfile_F_w1_eq, ite_eq_left hv, pinProfile_F_w1_eq, ite_eq_left h1]
      · obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr
          (solveWronskian_ne_zero h.irreducible h.fullSupport hMA (lagW3_ne_top4V 0))
        exact ⟨a₀, (fun h0 ↦ by cases h0), ha₀⟩
    obtain ⟨a₀, ha₀_w1, ha₀_ne⟩ := hex
    let g : Fin 16 → K := fun i ↦
      if i.1 = 0 then a₀ (fun _ ↦ false)
      else if i.1 = 1 then (if isStage2 then 0 else a₀ (lagW1 0))
      else if i.1 = 2 then 0
      else if h1 : i.1 < 7 then a₀ (lagW1 ⟨i.1 - 3, by omega⟩)
      else if h2 : i.1 < 13 then a₀ (lagW2 ⟨i.1 - 7, by omega⟩)
      else a₀ (lagW3 ⟨i.1 - 12, by omega⟩)
    intro h0
    have hev := congrArg (eval g) h0
    rw [map_zero, ← Polynomial.eval_map_apply, map_one, map_eval_evalLinPoly] at hev
    have hden1 : (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval g (aL v)) (eval g (bL v))) W₀).den = 1 := by
      simp [SmoothRat.evalMv, SmoothRat.lin]
    have hval1 : (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval g (aL v)) (eval g (bL v))) W₀).num.eval 1 =
        eval (fun v ↦ eval g (aL v) + eval g (bL v)) W₀ := by
      have h1 := SmoothRat.evalMv_evalAt (fun v ↦ SmoothRat.lin (eval g (aL v)) (eval g (bL v))) W₀ 1
        (fun _ ↦ by simp [SmoothRat.lin])
      change (SmoothRat.evalMv _ _).num.eval 1 / (SmoothRat.evalMv _ _).den.eval 1 = _ at h1
      rw [hden1, Polynomial.eval_one, div_one] at h1
      simpa [SmoothRat.evalAt_lin] using h1
    rw [hval1] at hev
    have harg : (fun v ↦ eval g (aL v) + eval g (bL v)) =
        Function.update (Function.update a₀ (lagW3 0) 0) top4V 0 := by
      funext v; by_cases hv0 : Cube.weight v = 0
      · have hbot : v = fun _ ↦ false := by revert v hv0; decide
        subst hbot
        rw [Function.update_of_ne (by decide : (fun _ : Fin 4 ↦ false) ≠ top4V),
          Function.update_of_ne (by decide : (fun _ : Fin 4 ↦ false) ≠ lagW3 0)]
        have hw0 : Cube.weight (fun _ : Fin 4 ↦ false) = 0 := by decide
        simp [aL, aLK0, bL, bLK0, hw0, g]
      · by_cases hv1 : Cube.weight v = 1
        · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv1; omega
          have hneL : v ≠ lagW3 0 := fun hL' ↦ by rw [hL'] at hv1; revert hv1; decide
          rw [Function.update_of_ne hneT, Function.update_of_ne hneL]
          cases isStage2
          · simp [aL, aLK0, bL, bLK0, hv1, g, ha₀_w1 rfl v hv1]
          · simp only [aL, aLK0, bL, bLK0, hv1, ↓reduceIte, eval_X]
            have hlt : 3 + (lagW1Idx v).1 < 7 := by omega
            have hne012 : 3 + (lagW1Idx v).1 ≠ 0 ∧ 3 + (lagW1Idx v).1 ≠ 1 ∧ 3 + (lagW1Idx v).1 ≠ 2 := by omega
            have hfin : (⟨3 + (lagW1Idx v).1 - 3, by omega⟩ : Fin 4) = lagW1Idx v := Fin.ext (by dsimp; omega)
            simp [g, hne012.2.1, hne012.2.2, hlt, lagW1_lagW1Idx hv1]
        · by_cases hv2 : Cube.weight v = 2
          · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv2; omega
            have hneL : v ≠ lagW3 0 := fun hL' ↦ by rw [hL'] at hv2; revert hv2; decide
            rw [Function.update_of_ne hneT, Function.update_of_ne hneL]
            have hidx_eq : lagW2 ⟨7 + (lagW2Idx v).1 - 7, by omega⟩ = v := by
              have : (⟨7 + (lagW2Idx v).1 - 7, by omega⟩ : Fin 6) = lagW2Idx v := Fin.ext (by dsimp; omega)
              rw [this]; exact lagW2_lagW2Idx hv2
            have hlt : 7 + (lagW2Idx v).1 < 13 := by omega
            have hge : ¬ 7 + (lagW2Idx v).1 < 7 := by omega
            have hne : 7 + (lagW2Idx v).1 ≠ 0 ∧ 7 + (lagW2Idx v).1 ≠ 1 ∧ 7 + (lagW2Idx v).1 ≠ 2 := by omega
            by_cases hs : (lagW2Idx v).1 < 3
            · simp only [aL, aLK0, bL, bLK0, hv2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hs, ↓reduceIte, eval_X, show g 2 = 0 from rfl, zero_add]
              dsimp only [g]; split_ifs <;> first | rw [hidx_eq] | omega
            · cases isStage2
              · simp only [aL, aLK0, bL, bLK0, hv2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hs, ↓reduceIte, Bool.false_eq_true, eval_X, show g 2 = 0 from rfl, zero_add]
                dsimp only [g]; split_ifs <;> first | rw [hidx_eq] | omega
              · simp only [aL, aLK0, bL, bLK0, hv2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hs, ↓reduceIte, eval_X, map_zero, add_zero]
                dsimp only [g]; split_ifs <;> first | rw [hidx_eq] | omega
          · by_cases hv3 : Cube.weight v = 3
            · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv3; omega
              rw [Function.update_of_ne hneT]
              by_cases hm0 : lagW3Idx v = 0
              · have hv_eq : v = lagW3 0 := by rw [← lagW3_lagW3Idx hv3, hm0]
                subst hv_eq; simp [aL, aLK0, bL, bLK0, hv3, hm0]
              · have hneL : v ≠ lagW3 0 := fun hL' ↦ hm0 (by rw [hL', lagW3Idx_lagW3])
                rw [Function.update_of_ne hneL]
                simp only [aL, aLK0, bL, bLK0, hv3, hm0, ↓reduceIte]
                have hge : ¬ 12 + (lagW3Idx v).1 < 13 := by have : (lagW3Idx v).1 ≥ 1 := Nat.pos_of_ne_zero (fun h0' ↦ hm0 (Fin.ext h0')); omega
                have hge7 : ¬ 12 + (lagW3Idx v).1 < 7 := by omega
                have hne : 12 + (lagW3Idx v).1 ≠ 0 ∧ 12 + (lagW3Idx v).1 ≠ 1 ∧ 12 + (lagW3Idx v).1 ≠ 2 := by omega
                have hfin : (⟨12 + (lagW3Idx v).1 - 12, by omega⟩ : Fin 4) = lagW3Idx v := Fin.ext (by dsimp; omega)
                simp [g, hne.2.1, hne.2.2, hge7, hge, lagW3_lagW3Idx hv3]
            · have hle := Cube.CountingCompletion.weight_le v
              have h4 : Cube.weight v = 4 := by omega
              have hT : v = top4V := (weight_eq_four_iff v).mp h4
              subst hT; simp [aL, aLK0, bL, bLK0, hv0, hv1, hv2, hv3]
    rw [harg, eval_update_of_degreeOf_zero' (degreeOf_solveWronskian_top4V' hMA (lagW3 0)),
        eval_update_solveWronskian_self hMA (lagW3 0)] at hev
    exact ha₀_ne hev
  obtain ⟨k, hk_pos, hCk_lt, hCk_ne⟩ := exists_min_trailing_order aL bL W₀ hL0 hL1
  set Ck : MvPolynomial (Fin 16) K := (evalLinPoly aL bL W₀).coeff k
  exact ⟨k, hk_pos, hCk_lt, hCk_ne⟩

lemma k0_base_eq_lin (isStage2 : Bool) (g : Fin 24 → K) (r : Fin 4) (v : Vertex 4) :
    baseLowerSRK0 (gX₀K0 g) (gX₁K0 g) (gX₂K0 g) (gDvK0 isStage2 g) (gE0K0 isStage2 g)
      (gDe0K0 isStage2 g) (gDeK0 g) (gWK0 g) r v =
      SmoothRat.lin (eval (g ∘ embLowK0 r) (aLK0 isStage2 v)) (eval (g ∘ embLowK0 r) (bLK0 isStage2 v)) := by
  let aL := aLK0 (K := K) isStage2
  let bL := bLK0 (K := K) isStage2
  let embLow := embLowK0
  let gX₀ := gX₀K0 (K := K); let gX₁ := gX₁K0 (K := K); let gX₂ := gX₂K0 (K := K)
  let gDv := gDvK0 (K := K) isStage2; let gE0 := gE0K0 (K := K) isStage2; let gDe0 := gDe0K0 (K := K) isStage2
  let gDe := gDeK0 (K := K); let gW := gWK0 (K := K)
  have hconst_eq (c : K) : SmoothRat.const c = SmoothRat.lin c 0 := by
    unfold SmoothRat.const SmoothRat.lin; simp
  unfold baseLowerSRK0
  by_cases hv : Cube.weight (Fin.insertNth r.succ false v) < 4
  · rw [dite_eq_left hv]
    have hwt : Cube.weight (Fin.insertNth r.succ false v) = Cube.weight v := weight_insertNth_false_eq r.succ v
    by_cases h0 : Cube.weight v = 0
    · simp only [hwt, h0, ↓reduceIte, aLK0, bLK0, eval_X, Function.comp_apply, embLowK0_zero, gX₀K0]
      exact hconst_eq _
    · by_cases h1 : Cube.weight v = 1
      · have hw1_id : w1Idx5 ⟨Fin.insertNth r.succ false v, hv⟩ = r.succ.succAbove (lagW1Idx v) := by
          revert r v hv h1; decide
        simp only [hwt, h1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, aLK0, bLK0, hw1_id, gX₁K0, gDvK0]
        cases isStage2
        · simp [embLowK0_one]
        · simp only [↓reduceIte, eval_X, Function.comp_apply, embLowK0_one]
          congr 1; simp only [embLowK0]
          have hlt : 3 + (lagW1Idx v).1 < 7 := by omega
          have hne : 3 + (lagW1Idx v).1 ≠ 0 ∧ 3 + (lagW1Idx v).1 ≠ 1 ∧ 3 + (lagW1Idx v).1 ≠ 2 := by omega
          simp only [hne.1, hne.2.1, hne.2.2, hlt, ↓reduceIte, ↓reduceDIte]
          have hfin : (⟨3 + (lagW1Idx v).1 - 3, by omega⟩ : Fin 4) = lagW1Idx v := Fin.ext (by dsimp; omega)
          congr 1; apply Fin.ext; dsimp only; rw [hfin]
      · by_cases h2 : Cube.weight v = 2
        · have hbit_iff : (Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0 = false) ↔ (lagW2Idx v).1 < 3 := by
            clear hv hwt h0 h1; revert r v h2; decide
          by_cases hs : (lagW2Idx v).1 < 3
          · have hbit : Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0 = false := hbit_iff.mpr hs
            have hne : 7 + (lagW2Idx v).1 ≠ 0 ∧ 7 + (lagW2Idx v).1 ≠ 1 ∧ 7 + (lagW2Idx v).1 ≠ 2 ∧
                ¬ 7 + (lagW2Idx v).1 < 7 ∧ 7 + (lagW2Idx v).1 < 10 := by omega
            have hrem_id : lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) r.succ false v)) =
                lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) r.succ false (lagW2 ⟨7 + (lagW2Idx v).1 - 7, by omega⟩))) := by
              have hfin : (⟨7 + (lagW2Idx v).1 - 7, by omega⟩ : Fin 6) = lagW2Idx v := Fin.ext (by dsimp; omega)
              rw [hfin, lagW2_lagW2Idx h2]
            simp only [hwt, h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hbit, hs, ↓reduceIte, Bool.false_eq_true, aLK0, bLK0, gX₂K0, gDeK0, eval_X, Function.comp_apply, embLowK0_two]
            congr 1; simp only [embLowK0, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2, ↓reduceIte, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; rw [hrem_id]
          · have hbit : Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0 = true := by
              cases h : Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0
              · exact absurd (hbit_iff.mp h) hs
              · rfl
            have hne : 7 + (lagW2Idx v).1 ≠ 0 ∧ 7 + (lagW2Idx v).1 ≠ 1 ∧ 7 + (lagW2Idx v).1 ≠ 2 ∧
                ¬ 7 + (lagW2Idx v).1 < 7 ∧ ¬ 7 + (lagW2Idx v).1 < 10 ∧ 7 + (lagW2Idx v).1 < 13 := by omega
            have he0_id : e0Idx5 ⟨Fin.insertNth (α := fun _ ↦ Bool) r.succ false v, hv⟩ =
                e0Idx5 ⟨Fin.insertNth (α := fun _ ↦ Bool) r.succ false (lagW2 ⟨7 + (lagW2Idx v).1 - 7, by omega⟩), by
                  rw [weight_insertNth_false_eq]
                  have hw2 : Cube.weight (lagW2 ⟨7 + (lagW2Idx v).1 - 7, by omega⟩) = 2 := by
                    generalize (⟨7 + (lagW2Idx v).1 - 7, by omega⟩ : Fin 6) = s; revert s; decide
                  omega⟩ := by
              have hfin : (⟨7 + (lagW2Idx v).1 - 7, by omega⟩ : Fin 6) = lagW2Idx v := Fin.ext (by dsimp; omega)
              have hlag_eq : lagW2 ⟨7 + (lagW2Idx v).1 - 7, by omega⟩ = v := by rw [hfin, lagW2_lagW2Idx h2]
              congr 1; exact Subtype.ext (by dsimp only; rw [hlag_eq])
            simp only [hwt, h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hbit, hs, ↓reduceIte, aLK0, bLK0, gE0K0, gDe0K0]
            cases isStage2
            · simp [embLowK0, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, he0_id]
            · simp [embLowK0, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, he0_id]
        · have hle := Cube.CountingCompletion.weight_le v
          have h3 : Cube.weight v = 3 := by omega
          have hbit_iff : (Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0 = true) ↔ lagW3Idx v ≠ 0 := by
            clear hv hwt h0 h1 h2 hle; revert r v h3; decide
          by_cases hm0 : lagW3Idx v = 0
          · have hbit : Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0 = false := by
              cases h : Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0
              · rfl
              · exact absurd hm0 (hbit_iff.mp h)
            simp only [hwt, h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, hbit, hm0, ↓reduceIte, Bool.false_eq_true, aLK0, bLK0, map_zero]
            exact hconst_eq 0
          · have hbit : Fin.insertNth (α := fun _ ↦ Bool) r.succ false v 0 = true := hbit_iff.mpr hm0
            have hne : 12 + (lagW3Idx v).1 ≠ 0 ∧ 12 + (lagW3Idx v).1 ≠ 1 ∧ 12 + (lagW3Idx v).1 ≠ 2 ∧
                ¬ 12 + (lagW3Idx v).1 < 7 ∧ ¬ 12 + (lagW3Idx v).1 < 10 ∧ ¬ 12 + (lagW3Idx v).1 < 13 := by
              have : (lagW3Idx v).1 ≥ 1 := Nat.pos_of_ne_zero fun h0' ↦ hm0 (Fin.ext h0'); omega
            have hrem_id : lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) r.succ false v)) =
                lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) r.succ false (lagW3 ⟨12 + (lagW3Idx v).1 - 12, by omega⟩))) := by
              have hfin : (⟨12 + (lagW3Idx v).1 - 12, by omega⟩ : Fin 4) = lagW3Idx v := Fin.ext (by dsimp; omega)
              rw [hfin, lagW3_lagW3Idx h3]
            simp only [hwt, h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, hbit, hm0, ↓reduceIte, aLK0, bLK0, map_zero, gWK0, eval_X, Function.comp_apply]
            rw [hconst_eq]; congr 1
            simp only [embLowK0, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, ↓reduceIte, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; rw [hrem_id]
  · rw [dite_eq_right hv]
    have hwt4 : Cube.weight v = 4 := by
      have h1 := weight_insertNth_false_eq r.succ v
      have h2 := Cube.CountingCompletion.weight_le v; omega
    simp only [aLK0, bLK0, hwt4, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte, map_zero]
    exact hconst_eq 0

lemma k0_βPoly_ev (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (g : Fin 24 → K) (r : Fin 4) :
    eval g (βPolyK0 P isStage2 r) =
      (SmoothRat.evalMv (baseLowerSRK0 (gX₀K0 g) (gX₁K0 g) (gX₂K0 g) (gDvK0 isStage2 g)
        (gE0K0 isStage2 g) (gDe0K0 isStage2 g) (gDeK0 g) (gWK0 g) r)
        (pderiv (lagW3 0) (pderiv top4V P))).num.eval 0 := by
  set A := pderiv top4V P
  let aL := aLK0 (K := K) isStage2; let bL := bLK0 (K := K) isStage2; let embLow := embLowK0
  let gX₀ := gX₀K0 (K := K); let gX₁ := gX₁K0 (K := K); let gX₂ := gX₂K0 (K := K)
  let gDv := gDvK0 (K := K) isStage2; let gE0 := gE0K0 (K := K) isStage2; let gDe0 := gDe0K0 (K := K) isStage2
  let gDe := gDeK0 (K := K); let gW := gWK0 (K := K)
  let βPoly := βPolyK0 P isStage2
  have hbase_eq_lin := k0_base_eq_lin (K := K) isStage2
  have hden1 : (SmoothRat.evalMv (baseLowerSRK0 (gX₀ g) (gX₁ g) (gX₂ g) (gDv g) (gE0 g) (gDe0 g) (gDe g) (gW g) r)
      (pderiv (lagW3 0) A)).den = 1 := by
    have hfun : baseLowerSRK0 (gX₀ g) (gX₁ g) (gX₂ g) (gDv g) (gE0 g) (gDe0 g) (gDe g) (gW g) r =
        fun v ↦ SmoothRat.lin (eval (g ∘ embLow r) (aL v)) (eval (g ∘ embLow r) (bL v)) :=
      funext (hbase_eq_lin g r)
    rw [hfun]; simp [SmoothRat.evalMv, SmoothRat.lin]
  have hv0 := evalMv_num_eval0_of_den1 (baseLowerSRK0 (gX₀ g) (gX₁ g) (gX₂ g) (gDv g) (gE0 g) (gDe0 g) (gDe g) (gW g) r)
    (pderiv (lagW3 0) A) hden1
  rw [hv0]; dsimp only [βPoly, βPolyK0]; rw [eval_aeval_eq]
  congr 2; funext v; rw [hbase_eq_lin g r v, SmoothRat.val0_lin, eval_rename]


lemma k0_βPoly_ne [CharZero K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hdiag0 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0 ≠ 0)
    (isStage2 : Bool) (r : Fin 4) : βPolyK0 P isStage2 r ≠ 0 := by
  set A := pderiv top4V P
  let aL := aLK0 (K := K) isStage2; let bL := bLK0 (K := K) isStage2; let embLow := embLowK0
  let gX₀ := gX₀K0 (K := K); let gX₁ := gX₁K0 (K := K); let gX₂ := gX₂K0 (K := K)
  let gDv := gDvK0 (K := K) isStage2; let gE0 := gE0K0 (K := K) isStage2; let gDe0 := gDe0K0 (K := K) isStage2
  let gDe := gDeK0 (K := K); let gW := gWK0 (K := K)
  let βPoly := βPolyK0 P isStage2
  have hbase_eq_lin := k0_base_eq_lin (K := K) isStage2
  have hβPoly_ev := k0_βPoly_ev P isStage2
  obtain ⟨x₀, x₁, x₂, x₃, hd0⟩ := hdiag0
  let g : Fin 24 → K := fun i ↦
    if i.1 = 0 then x₀ else if i.1 = 1 then x₁ else if i.1 = 2 then x₂
    else if i.1 < 8 then 0 else if i.1 < 12 then x₂ else if i.1 < 18 then 0 else x₃
  intro h0; have hev := congrArg (eval g) h0; rw [map_zero, hβPoly_ev] at hev
  have hden1 : (SmoothRat.evalMv (baseLowerSRK0 (gX₀ g) (gX₁ g) (gX₂ g) (gDv g) (gE0 g) (gDe0 g) (gDe g) (gW g) r)
      (pderiv (lagW3 0) A)).den = 1 := by
    rw [show baseLowerSRK0 (gX₀ g) (gX₁ g) (gX₂ g) (gDv g) (gE0 g) (gDe0 g) (gDe g) (gW g) r =
        fun v ↦ SmoothRat.lin (eval (g ∘ embLow r) (aL v)) (eval (g ∘ embLow r) (bL v)) from funext (hbase_eq_lin g r)]
    simp [SmoothRat.evalMv, SmoothRat.lin]
  have hv0 := evalMv_num_eval0_of_den1 (baseLowerSRK0 (gX₀ g) (gX₁ g) (gX₂ g) (gDv g) (gE0 g) (gDe0 g) (gDe g) (gW g) r)
    (pderiv (lagW3 0) A) hden1
  rw [hv0] at hev
  have hgE0 : gE0 g = fun _ ↦ x₂ := funext fun j ↦ by
    dsimp only [gE0, gE0K0, g]; cases isStage2 <;> simp [show 8 + j.1 ≠ 0 ∧ 8 + j.1 ≠ 1 ∧ 8 + j.1 ≠ 2 ∧ ¬ 8 + j.1 < 8 ∧ 8 + j.1 < 12 by omega]
  have hgW : gW g = fun _ ↦ x₃ := funext fun s ↦ by
    dsimp only [gW, gWK0, g]; simp [show 18 + s.1 ≠ 0 ∧ 18 + s.1 ≠ 1 ∧ 18 + s.1 ≠ 2 ∧ ¬ 18 + s.1 < 8 ∧ ¬ 18 + s.1 < 12 ∧ ¬ 18 + s.1 < 18 by omega]
  rw [show gX₀ g = x₀ from rfl, show gX₁ g = x₁ from rfl, show gX₂ g = x₂ from rfl, hgE0, hgW] at hev
  rw [baseLowerSRK0_val0_stage1] at hev
  have hdiag_eq : eval (topProfile x₀ x₁ x₂ (wSliceK0 (fun _ ↦ x₃) r 0) 0) (pderiv (lagW3 0) A) =
      diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0 := by
    have hupd : topProfile x₀ x₁ x₂ (wSliceK0 (fun _ ↦ x₃) r 0) 0 =
        Function.update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (lagW3 0) 0 := by
      funext v; by_cases hv : v = lagW3 0
      · subst hv; simp [topProfile, wSliceK0, show Cube.weight (lagW3 0) = 3 by decide, lagW3Idx_lagW3]
      · rw [Function.update_of_ne hv]; unfold topProfile
        split_ifs with h0' h1' h2' h3'
        · rfl
        · rfl
        · rfl
        · have hne0 : lagW3Idx v ≠ 0 := fun h0'' ↦ hv (by rw [← lagW3_lagW3Idx h3', h0''])
          simp [wSliceK0, hne0]
        · rfl
    rw [hupd, eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (isMultiAffine_pderiv_top4V hMA (lagW3 0)))]
    exact eval_topProfile_pderiv_lagW3_topA hMA x₀ x₁ x₂ (fun _ ↦ x₃) 0
  rw [hdiag_eq] at hev; exact hd0 hev


lemma k0_αPoly_ev (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (g : Fin 24 → K) (r : Fin 4) :
    eval g (αPolyK0 P isStage2 r) =
      (SmoothRat.evalMv (Function.update (baseLowerSRK0 (gX₀K0 g) (gX₁K0 g) (gX₂K0 g) (gDvK0 isStage2 g)
        (gE0K0 isStage2 g) (gDe0K0 isStage2 g) (gDeK0 g) (gWK0 g) r)
        (lagW3 0) (SmoothRat.const 0)) (pderiv top4V P)).val0 := by
  set A := pderiv top4V P
  let aL := aLK0 (K := K) isStage2; let bL := bLK0 (K := K) isStage2; let embLow := embLowK0
  let gX₀ := gX₀K0 (K := K); let gX₁ := gX₁K0 (K := K); let gX₂ := gX₂K0 (K := K)
  let gDv := gDvK0 (K := K) isStage2; let gE0 := gE0K0 (K := K) isStage2; let gDe0 := gDe0K0 (K := K) isStage2
  let gDe := gDeK0 (K := K); let gW := gWK0 (K := K)
  let αPoly := αPolyK0 P isStage2
  have hbase_eq_lin := k0_base_eq_lin (K := K) isStage2
  rw [SmoothRat.evalMv_val0]; dsimp only [αPoly, αPolyK0]; rw [eval_aeval_eq]
  congr 2; funext v; by_cases hv : v = lagW3 0
  · subst hv; simp [SmoothRat.val0_const]
  · simp only [hv, ↓reduceIte, Function.update_of_ne hv, hbase_eq_lin g r v, SmoothRat.val0_lin, eval_rename]


lemma k0_β0Low0_ev (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (g : Fin 24 → K)
    (hβ : ∀ r, eval g (βPolyK0 P isStage2 r) ≠ 0) :
    eval g (β0Low0PolyK0 P isStage2) =
      (eval g (DβK0 P isStage2)) ^ (pderiv (lagW3 0) (pderiv top4V P)).totalDegree *
      eval (topProfile (g 0) (g 1) (g 2) (fun r ↦ -eval g (αPolyK0 P isStage2 r) / eval g (βPolyK0 P isStage2 r)) 0)
        (pderiv (lagW3 0) (pderiv top4V P)) := by
  set A := pderiv top4V P
  let βPoly := βPolyK0 P isStage2; let αPoly := αPolyK0 P isStage2
  let Dβ := DβK0 P isStage2; let tNum := tNumK0 P isStage2; let β0Low0Poly := β0Low0PolyK0 P isStage2
  have hDβ : eval g Dβ ≠ 0 := by
    dsimp only [Dβ, DβK0]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ r
  dsimp only [β0Low0Poly, β0Low0PolyK0]; rw [clearEvalMv_eval _ _ _ _ hDβ]; congr 1
  have harg : (fun v ↦ eval g (if Cube.weight v = 0 then X 0 * Dβ else if Cube.weight v = 1 then X 1 * Dβ
      else if Cube.weight v = 2 then X 2 * Dβ else if Cube.weight v = 3 then tNum (lagW3Idx v) else 0) / eval g Dβ) =
      topProfile (g 0) (g 1) (g 2) (fun r ↦ -eval g (αPoly r) / eval g (βPoly r)) 0 := by
    funext v; unfold topProfile
    split_ifs with h0 h1 h2 h3
    · simp only [map_mul, eval_X]; field_simp [hDβ]
    · simp only [map_mul, eval_X]; field_simp [hDβ]
    · simp only [map_mul, eval_X]; field_simp [hDβ]
    · set r := lagW3Idx v
      dsimp only [tNum, tNumK0, Dβ, DβK0, αPoly, βPoly]; simp only [map_mul, map_neg, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK0 P isStage2 s)) (Finset.mem_univ r)]
      have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK0 P isStage2 s)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ s
      field_simp [hβ r, hpr]
    · simp
  rw [harg]


lemma k0_β0Low0_ne [CharZero K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hL : layerPoly P = 0)
    (hdiag0 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0 ≠ 0)
    (isStage2 : Bool) : β0Low0PolyK0 P isStage2 ≠ 0 := by
  set A := pderiv top4V P
  let aL := aLK0 (K := K) isStage2; let bL := bLK0 (K := K) isStage2; let embLow := embLowK0
  let gX₀ := gX₀K0 (K := K); let gX₁ := gX₁K0 (K := K); let gX₂ := gX₂K0 (K := K)
  let gDv := gDvK0 (K := K) isStage2; let gE0 := gE0K0 (K := K) isStage2; let gDe0 := gDe0K0 (K := K) isStage2
  let gDe := gDeK0 (K := K); let gW := gWK0 (K := K)
  let βPoly := βPolyK0 P isStage2; let αPoly := αPolyK0 P isStage2
  let Dβ := DβK0 P isStage2; let β0Low0Poly := β0Low0PolyK0 P isStage2
  have hbase_eq_lin := k0_base_eq_lin (K := K) isStage2
  have hβPoly_ev := k0_βPoly_ev P isStage2
  have hαPoly_ev := k0_αPoly_ev P isStage2
  have hβ0Low0_ev := k0_β0Low0_ev P isStage2
  obtain ⟨x₀, x₁, x₂, x₃, hd0⟩ := hdiag0
  let g : Fin 24 → K := fun i ↦
    if i.1 = 0 then x₀ else if i.1 = 1 then x₁ else if i.1 = 2 then x₂
    else if i.1 < 8 then 0 else if i.1 < 12 then x₂ else if i.1 < 18 then 0 else x₃
  have hβ_g (r : Fin 4) : eval g (βPoly r) = diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0 := by
    rw [hβPoly_ev]
    have hden1 : (SmoothRat.evalMv (baseLowerSRK0 (gX₀ g) (gX₁ g) (gX₂ g) (gDv g) (gE0 g) (gDe0 g) (gDe g) (gW g) r)
        (pderiv (lagW3 0) A)).den = 1 := by
      rw [show baseLowerSRK0 (gX₀ g) (gX₁ g) (gX₂ g) (gDv g) (gE0 g) (gDe0 g) (gDe g) (gW g) r =
          fun v ↦ SmoothRat.lin (eval (g ∘ embLow r) (aL v)) (eval (g ∘ embLow r) (bL v)) from funext (hbase_eq_lin g r)]
      simp [SmoothRat.evalMv, SmoothRat.lin]
    have hv0 := evalMv_num_eval0_of_den1 (baseLowerSRK0 (gX₀ g) (gX₁ g) (gX₂ g) (gDv g) (gE0 g) (gDe0 g) (gDe g) (gW g) r)
      (pderiv (lagW3 0) A) hden1
    rw [hv0]
    have hgE0 : gE0 g = fun _ ↦ x₂ := funext fun j ↦ by
      dsimp only [gE0, gE0K0, g]; cases isStage2 <;> simp [show 8 + j.1 ≠ 0 ∧ 8 + j.1 ≠ 1 ∧ 8 + j.1 ≠ 2 ∧ ¬ 8 + j.1 < 8 ∧ 8 + j.1 < 12 by omega]
    have hgW : gW g = fun _ ↦ x₃ := funext fun s ↦ by
      dsimp only [gW, gWK0, g]; simp [show 18 + s.1 ≠ 0 ∧ 18 + s.1 ≠ 1 ∧ 18 + s.1 ≠ 2 ∧ ¬ 18 + s.1 < 8 ∧ ¬ 18 + s.1 < 12 ∧ ¬ 18 + s.1 < 18 by omega]
    rw [show gX₀ g = x₀ from rfl, show gX₁ g = x₁ from rfl, show gX₂ g = x₂ from rfl, hgE0, hgW,
        baseLowerSRK0_val0_stage1]
    have hupd : topProfile x₀ x₁ x₂ (wSliceK0 (fun _ ↦ x₃) r 0) 0 =
        Function.update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (lagW3 0) 0 := by
      funext v; by_cases hv : v = lagW3 0
      · subst hv; simp [topProfile, wSliceK0, show Cube.weight (lagW3 0) = 3 by decide, lagW3Idx_lagW3]
      · rw [Function.update_of_ne hv]; unfold topProfile
        split_ifs with h0' h1' h2' h3'
        · rfl
        · rfl
        · rfl
        · have hne0 : lagW3Idx v ≠ 0 := fun h0'' ↦ hv (by rw [← lagW3_lagW3Idx h3', h0''])
          simp [wSliceK0, hne0]
        · rfl
    rw [hupd, eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (isMultiAffine_pderiv_top4V hMA (lagW3 0)))]
    exact eval_topProfile_pderiv_lagW3_topA hMA x₀ x₁ x₂ (fun _ ↦ x₃) 0
  -- At `g`, `-eval g (αPoly r) / eval g (βPoly r) = x₃` (since `topA(x₃, x₃, x₃, x₃) = 0`)!
  have ht_g (r : Fin 4) : -eval g (αPoly r) / eval g (βPoly r) = x₃ := by
    rw [hαPoly_ev, hβ_g r]
    have hgE0 : gE0 g = fun _ ↦ x₂ := funext fun j ↦ by
      dsimp only [gE0, gE0K0, g]; cases isStage2 <;> simp [show 8 + j.1 ≠ 0 ∧ 8 + j.1 ≠ 1 ∧ 8 + j.1 ≠ 2 ∧ ¬ 8 + j.1 < 8 ∧ 8 + j.1 < 12 by omega]
    have hgW : gW g = fun _ ↦ x₃ := funext fun s ↦ by
      dsimp only [gW, gWK0, g]; simp [show 18 + s.1 ≠ 0 ∧ 18 + s.1 ≠ 1 ∧ 18 + s.1 ≠ 2 ∧ ¬ 18 + s.1 < 8 ∧ ¬ 18 + s.1 < 12 ∧ ¬ 18 + s.1 < 18 by omega]
    rw [SmoothRat.evalMv_val0]
    have harg : (fun v ↦ (Function.update (baseLowerSRK0 (gX₀ g) (gX₁ g) (gX₂ g) (gDv g) (gE0 g) (gDe0 g) (gDe g) (gW g) r)
        (lagW3 0) (SmoothRat.const 0) v).val0) =
        Function.update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (lagW3 0) 0 := by
      funext v; by_cases hv : v = lagW3 0
      · subst hv; simp [SmoothRat.val0_const]
      · rw [Function.update_of_ne hv, Function.update_of_ne hv]
        rw [show gX₀ g = x₀ from rfl, show gX₁ g = x₁ from rfl, show gX₂ g = x₂ from rfl, hgE0, hgW]
        have := congrFun (baseLowerSRK0_val0_stage1 x₀ x₁ x₂ (gDv g) (gDe0 g) (gDe g) (fun _ ↦ x₃) r) v
        rw [this]; unfold topProfile
        split_ifs with h0' h1' h2' h3'
        · rfl
        · rfl
        · rfl
        · have hne0 : lagW3Idx v ≠ 0 := fun h0'' ↦ hv (by rw [← lagW3_lagW3Idx h3', h0''])
          simp [wSliceK0, hne0]
        · rfl
    rw [harg]
    have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ 0) (fun _ ↦ x₃) x₃
    rw [Function.update_eq_self, eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂ x₃] at h1
    have htp0 : topProfile x₀ x₁ x₂ (Function.update (fun _ : Fin 4 ↦ x₃) 0 0) 0 =
        Function.update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (lagW3 0) 0 := by
      funext v; by_cases hv : v = lagW3 0
      · subst hv; simp [topProfile, show Cube.weight (lagW3 0) = 3 by decide, lagW3Idx_lagW3]
      · rw [Function.update_of_ne hv]; unfold topProfile
        split_ifs with h0' h1' h2' h3'
        · rfl
        · rfl
        · rfl
        · have hne0 : lagW3Idx v ≠ 0 := fun h0'' ↦ hv (by rw [← lagW3_lagW3Idx h3', h0''])
          simp [hne0]
        · rfl
    rw [eval_topA, htp0] at h1
    field_simp [hd0]; unfold diagTaylor1Vec; linear_combination h1
  intro h0; have hev := congrArg (eval g) h0
  rw [map_zero, hβ0Low0_ev g (fun r ↦ by rw [hβ_g r]; exact hd0)] at hev
  have hDβ_ne : eval g Dβ ≠ 0 := by
    dsimp only [Dβ, DβK0]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ by rw [hβ_g r]; exact hd0
  have hev2 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hDβ_ne)
  dsimp only [αPoly, βPoly] at ht_g; simp only [ht_g, show g 0 = x₀ from rfl, show g 1 = x₁ from rfl, show g 2 = x₂ from rfl] at hev2
  -- `eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv (lagW3 0) A) = diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0 ≠ 0`!
  rw [eval_topProfile_pderiv_lagW3_topA hMA x₀ x₁ x₂ (fun _ ↦ x₃) 0] at hev2
  exact hd0 hev2

lemma k0_exists_diag_q [CharZero K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hdiag0 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0 ≠ 0) :
    ∃ q : Fin 5 → K,
      diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 0 ≠ 0 ∧
      diagTaylor1Vec (q 4) (topA P (q 1) (q 2) (q 3)) 0 ≠ 0 := by
  set A := pderiv top4V P
  obtain ⟨x₀, x₁, x₂, x₃, hd0⟩ := hdiag0
  let sub4 : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then X 3
    else 0
  let d1P : MvPolynomial (Fin 4) K := aeval sub4 (pderiv (lagW3 0) A)
  have hd1P_ev (q' : Fin 4 → K) : eval q' d1P = diagTaylor1Vec (q' 3) (topA P (q' 0) (q' 1) (q' 2)) 0 := by
    dsimp only [d1P]; rw [eval_aeval_eq]
    have harg : (fun v ↦ eval q' (sub4 v)) = topProfile (q' 0) (q' 1) (q' 2) (fun _ ↦ q' 3) 0 := by
      funext v; unfold sub4 topProfile; split_ifs <;> simp
    rw [harg]
    exact eval_topProfile_pderiv_lagW3_topA hMA (q' 0) (q' 1) (q' 2) (fun _ ↦ q' 3) 0
  have hd1P_ne : d1P ≠ 0 := fun h0 ↦ hd0 (by
    have := congrArg (eval ![x₀, x₁, x₂, x₃]) h0; rw [map_zero, hd1P_ev] at this; exact this)
  let eA : Fin 4 → Fin 5 := fun i ↦ ⟨i.1, by omega⟩
  let eB : Fin 4 → Fin 5 := fun i ↦ ⟨i.1 + 1, by omega⟩
  have heA : Function.Injective eA := fun a b h' ↦ Fin.ext (by simpa [eA] using congrArg Fin.val h')
  have heB : Function.Injective eB := fun a b h' ↦ Fin.ext (by simpa [eB] using congrArg Fin.val h')
  obtain ⟨q, hq⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (fun h0 ↦ hd1P_ne (MvPolynomial.rename_injective eA heA (by simpa using h0)))
                 (fun h0 ↦ hd1P_ne (MvPolynomial.rename_injective eB heB (by simpa using h0))))
  rw [map_mul, eval_rename, eval_rename, hd1P_ev, hd1P_ev] at hq
  exact ⟨q, left_ne_zero_of_mul hq, right_ne_zero_of_mul hq⟩


lemma k0_gd_props [CharZero K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hL : layerPoly P = 0) (isStage2 : Bool) (q : Fin 5 → K)
    (hqA : diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 0 ≠ 0) :
    (∀ r : Fin 4, eval (gdK0 q) (βPolyK0 P isStage2 r) = diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 0) ∧
    (∀ r : Fin 4, -eval (gdK0 q) (αPolyK0 P isStage2 r) / eval (gdK0 q) (βPolyK0 P isStage2 r) = q 3) ∧
    eval (gdK0 q) (DβK0 P isStage2) ≠ 0 ∧
    eval (gdK0 q) (β0Low0PolyK0 P isStage2) ≠ 0 := by
  set A := pderiv top4V P
  let aL := aLK0 (K := K) isStage2; let bL := bLK0 (K := K) isStage2; let embLow := embLowK0
  let gX₀ := gX₀K0 (K := K); let gX₁ := gX₁K0 (K := K); let gX₂ := gX₂K0 (K := K)
  let gDv := gDvK0 (K := K) isStage2; let gE0 := gE0K0 (K := K) isStage2; let gDe0 := gDe0K0 (K := K) isStage2
  let gDe := gDeK0 (K := K); let gW := gWK0 (K := K)
  let βPoly := βPolyK0 P isStage2; let αPoly := αPolyK0 P isStage2
  let Dβ := DβK0 P isStage2; let β0Low0Poly := β0Low0PolyK0 P isStage2
  let gd := gdK0 q
  have hbase_eq_lin := k0_base_eq_lin (K := K) isStage2
  have hβPoly_ev := k0_βPoly_ev P isStage2
  have hαPoly_ev := k0_αPoly_ev P isStage2
  have hβ0Low0_ev := k0_β0Low0_ev P isStage2
  have hβ_gd (r : Fin 4) : eval gd (βPoly r) = diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 0 := by
    rw [hβPoly_ev]
    have hden1 : (SmoothRat.evalMv (baseLowerSRK0 (gX₀ gd) (gX₁ gd) (gX₂ gd) (gDv gd) (gE0 gd) (gDe0 gd) (gDe gd) (gW gd) r)
        (pderiv (lagW3 0) A)).den = 1 := by
      rw [show baseLowerSRK0 (gX₀ gd) (gX₁ gd) (gX₂ gd) (gDv gd) (gE0 gd) (gDe0 gd) (gDe gd) (gW gd) r =
          fun v ↦ SmoothRat.lin (eval (gd ∘ embLow r) (aL v)) (eval (gd ∘ embLow r) (bL v)) from funext (hbase_eq_lin gd r)]
      simp [SmoothRat.evalMv, SmoothRat.lin]
    have hv0 := evalMv_num_eval0_of_den1 (baseLowerSRK0 (gX₀ gd) (gX₁ gd) (gX₂ gd) (gDv gd) (gE0 gd) (gDe0 gd) (gDe gd) (gW gd) r)
      (pderiv (lagW3 0) A) hden1
    rw [hv0]
    have hgE0 : gE0 gd = fun _ ↦ q 2 := funext fun j ↦ by
      dsimp only [gE0, gE0K0, gd, gdK0]; cases isStage2 <;> simp [show 8 + j.1 ≠ 0 ∧ 8 + j.1 ≠ 1 ∧ 8 + j.1 ≠ 2 ∧ ¬ 8 + j.1 < 8 ∧ 8 + j.1 < 12 by omega]
    have hgW : gW gd = fun _ ↦ q 3 := funext fun s ↦ by
      dsimp only [gW, gWK0, gd, gdK0]; simp [show 18 + s.1 ≠ 0 ∧ 18 + s.1 ≠ 1 ∧ 18 + s.1 ≠ 2 ∧ ¬ 18 + s.1 < 8 ∧ ¬ 18 + s.1 < 12 ∧ ¬ 18 + s.1 < 18 by omega]
    rw [show gX₀ gd = q 0 from rfl, show gX₁ gd = q 1 from rfl, show gX₂ gd = q 2 from rfl, hgE0, hgW,
        baseLowerSRK0_val0_stage1]
    have hupd : topProfile (q 0) (q 1) (q 2) (wSliceK0 (fun _ ↦ q 3) r 0) 0 =
        Function.update (topProfile (q 0) (q 1) (q 2) (fun _ ↦ q 3) 0) (lagW3 0) 0 := by
      funext v; by_cases hv : v = lagW3 0
      · subst hv; simp [topProfile, wSliceK0, show Cube.weight (lagW3 0) = 3 by decide, lagW3Idx_lagW3]
      · rw [Function.update_of_ne hv]; unfold topProfile
        split_ifs with h0' h1' h2' h3'
        · rfl
        · rfl
        · rfl
        · have hne0 : lagW3Idx v ≠ 0 := fun h0'' ↦ hv (by rw [← lagW3_lagW3Idx h3', h0''])
          simp [wSliceK0, hne0]
        · rfl
    rw [hupd, eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (isMultiAffine_pderiv_top4V hMA (lagW3 0)))]
    exact eval_topProfile_pderiv_lagW3_topA hMA (q 0) (q 1) (q 2) (fun _ ↦ q 3) 0
  have ht_gd (r : Fin 4) : -eval gd (αPoly r) / eval gd (βPoly r) = q 3 := by
    rw [hαPoly_ev, hβ_gd r, SmoothRat.evalMv_val0]
    have hgE0 : gE0 gd = fun _ ↦ q 2 := funext fun j ↦ by
      dsimp only [gE0, gE0K0, gd, gdK0]; cases isStage2 <;> simp [show 8 + j.1 ≠ 0 ∧ 8 + j.1 ≠ 1 ∧ 8 + j.1 ≠ 2 ∧ ¬ 8 + j.1 < 8 ∧ 8 + j.1 < 12 by omega]
    have hgW : gW gd = fun _ ↦ q 3 := funext fun s ↦ by
      dsimp only [gW, gWK0, gd, gdK0]; simp [show 18 + s.1 ≠ 0 ∧ 18 + s.1 ≠ 1 ∧ 18 + s.1 ≠ 2 ∧ ¬ 18 + s.1 < 8 ∧ ¬ 18 + s.1 < 12 ∧ ¬ 18 + s.1 < 18 by omega]
    have harg : (fun v ↦ (Function.update (baseLowerSRK0 (gX₀ gd) (gX₁ gd) (gX₂ gd) (gDv gd) (gE0 gd) (gDe0 gd) (gDe gd) (gW gd) r)
        (lagW3 0) (SmoothRat.const 0) v).val0) =
        Function.update (topProfile (q 0) (q 1) (q 2) (fun _ ↦ q 3) 0) (lagW3 0) 0 := by
      funext v; by_cases hv : v = lagW3 0
      · subst hv; simp [SmoothRat.val0_const]
      · rw [Function.update_of_ne hv, Function.update_of_ne hv]
        rw [show gX₀ gd = q 0 from rfl, show gX₁ gd = q 1 from rfl, show gX₂ gd = q 2 from rfl, hgE0, hgW]
        have := congrFun (baseLowerSRK0_val0_stage1 (q 0) (q 1) (q 2) (gDv gd) (gDe0 gd) (gDe gd) (fun _ ↦ q 3) r) v
        rw [this]; unfold topProfile
        split_ifs with h0' h1' h2' h3'
        · rfl
        · rfl
        · rfl
        · have hne0 : lagW3Idx v ≠ 0 := fun h0'' ↦ hv (by rw [← lagW3_lagW3Idx h3', h0''])
          simp [wSliceK0, hne0]
        · rfl
    rw [harg]
    have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA (q 0) (q 1) (q 2) 0) (fun _ ↦ q 3) (q 3)
    rw [Function.update_eq_self, eval_diag_topA_eq_zero hMA hL (q 0) (q 1) (q 2) (q 3)] at h1
    have htp0 : topProfile (q 0) (q 1) (q 2) (Function.update (fun _ : Fin 4 ↦ q 3) 0 0) 0 =
        Function.update (topProfile (q 0) (q 1) (q 2) (fun _ ↦ q 3) 0) (lagW3 0) 0 := by
      funext v; by_cases hv : v = lagW3 0
      · subst hv; simp [topProfile, show Cube.weight (lagW3 0) = 3 by decide, lagW3Idx_lagW3]
      · rw [Function.update_of_ne hv]; unfold topProfile
        split_ifs with h0' h1' h2' h3'
        · rfl
        · rfl
        · rfl
        · have hne0 : lagW3Idx v ≠ 0 := fun h0'' ↦ hv (by rw [← lagW3_lagW3Idx h3', h0''])
          simp [hne0]
        · rfl
    rw [eval_topA, htp0] at h1
    field_simp [hqA]; unfold diagTaylor1Vec; linear_combination h1
  have hDβ_gd : eval gd Dβ ≠ 0 := by
    dsimp only [Dβ, DβK0]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ by rw [hβ_gd r]; exact hqA
  have hβ0Low0_gd : eval gd β0Low0Poly ≠ 0 := by
    rw [hβ0Low0_ev gd (fun r ↦ by rw [hβ_gd r]; exact hqA)]
    refine mul_ne_zero (pow_ne_zero _ hDβ_gd) ?_
    dsimp only [αPoly, βPoly] at ht_gd; simp only [ht_gd, show gd 0 = q 0 from rfl, show gd 1 = q 1 from rfl, show gd 2 = q 2 from rfl]
    rw [eval_topProfile_pderiv_lagW3_topA hMA (q 0) (q 1) (q 2) (fun _ ↦ q 3) 0]
    exact hqA
  exact ⟨hβ_gd, ht_gd, hDβ_gd, hβ0Low0_gd⟩

lemma k0_exists_detUp [CharZero K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hL : layerPoly P = 0) (isStage2 : Bool) (r_kill : Fin 4) (q : Fin 5 → K)
    (hqA : diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 0 ≠ 0)
    (hqB : diagTaylor1Vec (q 4) (topA P (q 1) (q 2) (q 3)) 0 ≠ 0) :
    ∃ u v : Fin 3 → K,
      upPolyAK0 P isStage2 r_kill ![0, u 0, u 1, u 2] * upPolyAK0 P isStage2 r_kill ![1, v 0, v 1, v 2] -
      upPolyAK0 P isStage2 r_kill ![0, v 0, v 1, v 2] * upPolyAK0 P isStage2 r_kill ![1, u 0, u 1, u 2] ≠ 0 := by
  set A := pderiv top4V P
  let βPoly := βPolyK0 P isStage2; let αPoly := αPolyK0 P isStage2
  let Dβ := DβK0 P isStage2; let tNum := tNumK0 P isStage2
  let upSubBase := upSubBaseK0 P isStage2 r_kill; let upPolyA := upPolyAK0 P isStage2 r_kill
  let gd := gdK0 q
  obtain ⟨hβ_gd, ht_gd, hDβ_gd, _⟩ := k0_gd_props hMA hL isStage2 q hqA
  have hup_gd (y : Fin 4 → K) : eval gd (upPolyA y) = (eval gd Dβ) ^ A.totalDegree * eval y (topA P (q 1) (q 2) (q 3)) := by
    dsimp only [upPolyA, upPolyAK0]; rw [clearEvalMv_eval _ _ _ _ hDβ_gd, eval_topA]; congr 1
    have harg : (fun v ↦ eval gd (upSubBase y v) / eval gd Dβ) = topProfile (q 1) (q 2) (q 3) y 0 := by
      have hDβ_gd' : eval gd (DβK0 P isStage2) ≠ 0 := hDβ_gd
      funext v; dsimp only [Dβ]; unfold upSubBase upSubBaseK0 topProfile
      have hwt_t : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v) = Cube.weight v + 1 :=
        weight_insertNth_true_eq' r_kill.succ v
      by_cases h0' : Cube.weight v = 0
      · have hlt : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v) < 4 := by omega
        rw [dite_eq_left hlt, ite_eq_left h0']; dsimp only; rw [hwt_t, h0']
        simp only [zero_add, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, map_mul, eval_X, show gd 1 = q 1 from rfl]
        field_simp [hDβ_gd']
      · by_cases h1' : Cube.weight v = 1
        · have hlt : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v) < 4 := by omega
          rw [dite_eq_left hlt, ite_eq_right h0', ite_eq_left h1']; dsimp only; rw [hwt_t, h1']
          simp only [show 1 + 1 ≠ 0 by omega, show 1 + 1 ≠ 1 by omega, ↓reduceIte]
          split_ifs with hb hs
          · simp only [map_mul, eval_X]
            have he0_g : gd ⟨8 + (e0Idx5 ⟨Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v, hlt⟩).1, by omega⟩ = q 2 := by
              dsimp only [gd, gdK0]; split_ifs <;> first | rfl | omega
            rw [he0_g]; field_simp [hDβ_gd']
          · simp only [map_mul, eval_X, show gd 2 = q 2 from rfl]; field_simp [hDβ_gd']
          · simp only [map_mul, eval_X, show gd 2 = q 2 from rfl]; field_simp [hDβ_gd']
        · by_cases h2' : Cube.weight v = 2
          · have hlt : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v) < 4 := by omega
            rw [dite_eq_left hlt, ite_eq_right h0', ite_eq_right h1', ite_eq_left h2']; dsimp only; rw [hwt_t, h2']
            simp only [show 2 + 1 ≠ 0 by omega, show 2 + 1 ≠ 1 by omega, show 2 + 1 ≠ 2 by omega, ↓reduceIte]
            split_ifs with hb
            · simp only [map_mul, eval_X]
              have hw_g : gd ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v))).1, by omega⟩ = q 3 := by
                dsimp only [gd, gdK0]; split_ifs <;> first | rfl | omega
              rw [hw_g]; field_simp [hDβ_gd']
            · set r' := u0Idx5 ⟨Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v, hlt⟩
              have htr : eval gd (tNumK0 P isStage2 r') / eval gd (DβK0 P isStage2) = q 3 := by
                dsimp only [tNumK0, DβK0]; simp only [map_mul, map_neg, map_prod]
                rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval gd (βPoly s)) (Finset.mem_univ r')]
                have hpr : (∏ s ∈ Finset.univ.erase r', eval gd (βPoly s)) ≠ 0 :=
                  Finset.prod_ne_zero_iff.mpr fun s _ ↦ by rw [hβ_gd s]; exact hqA
                have hdiv : -eval gd (αPoly r') * (∏ s ∈ Finset.univ.erase r', eval gd (βPoly s)) /
                    (eval gd (βPoly r') * ∏ s ∈ Finset.univ.erase r', eval gd (βPoly s)) =
                    -eval gd (αPoly r') / eval gd (βPoly r') := by
                  field_simp [show eval gd (βPoly r') ≠ 0 by rw [hβ_gd r']; exact hqA, hpr]
                rw [hdiv, ht_gd r']
              exact htr
          · by_cases h3' : Cube.weight v = 3
            · have h4' : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v) = 4 := by omega
              have hlt : ¬ Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v) < 4 := by omega
              rw [dite_eq_right hlt, ite_eq_left h4', ite_eq_right h0', ite_eq_right h1', ite_eq_right h2', ite_eq_left h3']
              simp only [map_mul, eval_C]; field_simp [hDβ_gd']
            · have hle := Cube.CountingCompletion.weight_le v
              have h4v : Cube.weight v = 4 := by omega
              have hlt : ¬ Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v) < 4 := by omega
              have hne4 : Cube.weight (Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v) ≠ 4 := by omega
              simp [hlt, hne4, h0', h1', h2', h3']
    rw [harg]
  -- By `exists_topA_ne_zero_fixed_y0`, `topA P (q 1) (q 2) (q 3)` at `y₀ = 0` and `y₀ = 1` are linearly independent in `(y₁, y₂, y₃)`!
  obtain ⟨u₁, u₂, u₃, hu⟩ := exists_topA_ne_zero_fixed_y0 hMA hL hqB 0
  let u : Fin 3 → K := ![u₁, u₂, u₃]
  have hu_ne : eval ![0, u 0, u 1, u 2] (topA P (q 1) (q 2) (q 3)) ≠ 0 := hu
  -- Set `y₀_bad := -eval ![0, u 0, u 1, u 2] topA / (eval ![1, u 0, u 1, u 2] topA - eval ![0, u 0, u 1, u 2] topA)` (or 0 if denom = 0)!
  set a0u := eval ![0, u 0, u 1, u 2] (topA P (q 1) (q 2) (q 3))
  set a1u := eval ![1, u 0, u 1, u 2] (topA P (q 1) (q 2) (q 3))
  -- Pick `v : Fin 3 → K` where `a0u * a1v - a0v * a1u ≠ 0`:
  have hex_v : ∃ v : Fin 3 → K,
      a0u * eval ![1, v 0, v 1, v 2] (topA P (q 1) (q 2) (q 3)) -
      eval ![0, v 0, v 1, v 2] (topA P (q 1) (q 2) (q 3)) * a1u ≠ 0 := by
    by_cases hdiff : a1u - a0u = 0
    · -- `a1u = a0u ≠ 0`! Then `a0u * a1v - a0v * a1u = a0u * (a1v - a0v) = a0u * pderiv 0 topA(v)`!
      have ha1eq : a1u = a0u := sub_eq_zero.mp hdiff
      refine ⟨fun _ ↦ q 4, ?_⟩
      have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA (q 1) (q 2) (q 3) 0) (fun _ : Fin 4 ↦ q 4) 1
      have harg1 : Function.update (fun _ : Fin 4 ↦ q 4) 0 1 = ![1, q 4, q 4, q 4] := funext fun m ↦ by fin_cases m <;> simp
      have harg0 : Function.update (fun _ : Fin 4 ↦ q 4) 0 0 = ![0, q 4, q 4, q 4] := funext fun m ↦ by fin_cases m <;> simp
      rw [harg1, harg0] at h1
      rw [ha1eq]
      have hfact : a0u * eval ![1, q 4, q 4, q 4] (topA P (q 1) (q 2) (q 3)) -
          eval ![0, q 4, q 4, q 4] (topA P (q 1) (q 2) (q 3)) * a0u =
          a0u * diagTaylor1Vec (q 4) (topA P (q 1) (q 2) (q 3)) 0 := by
        unfold diagTaylor1Vec; linear_combination a0u * h1
      rw [hfact]; exact mul_ne_zero hu_ne hqB
    · -- `a1u ≠ a0u`: pick `y₀* := -a0u / (a1u - a0u)` and apply `exists_topA_ne_zero_fixed_y0`!
      obtain ⟨v₁, v₂, v₃, hv⟩ := exists_topA_ne_zero_fixed_y0 hMA hL hqB (-a0u / (a1u - a0u))
      refine ⟨![v₁, v₂, v₃], fun h0 ↦ hv ?_⟩
      have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA (q 1) (q 2) (q 3) 0) ![0, v₁, v₂, v₃] 1
      have h2 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA (q 1) (q 2) (q 3) 0) ![0, v₁, v₂, v₃] (-a0u / (a1u - a0u))
      have hu1 : Function.update ![0, v₁, v₂, v₃] 0 1 = ![1, v₁, v₂, v₃] := funext fun m ↦ by fin_cases m <;> simp
      have hu0 : Function.update ![0, v₁, v₂, v₃] 0 0 = ![0, v₁, v₂, v₃] := funext fun m ↦ by fin_cases m <;> simp
      have huY : Function.update ![0, v₁, v₂, v₃] 0 (-a0u / (a1u - a0u)) = ![-a0u / (a1u - a0u), v₁, v₂, v₃] :=
        funext fun m ↦ by fin_cases m <;> simp
      rw [hu1, hu0] at h1; rw [huY, hu0] at h2
      have heq_v : eval ![-a0u / (a1u - a0u), v₁, v₂, v₃] (topA P (q 1) (q 2) (q 3)) =
          -(a0u * eval ![1, v₁, v₂, v₃] (topA P (q 1) (q 2) (q 3)) -
            eval ![0, v₁, v₂, v₃] (topA P (q 1) (q 2) (q 3)) * a1u) / (a1u - a0u) := by
        rw [h2]; field_simp [hdiff]; linear_combination a0u * h1
      rw [heq_v, show (a0u * eval ![1, v₁, v₂, v₃] (topA P (q 1) (q 2) (q 3)) -
          eval ![0, v₁, v₂, v₃] (topA P (q 1) (q 2) (q 3)) * a1u) = 0 from h0, neg_zero, zero_div]
  obtain ⟨v, hv_ne⟩ := hex_v
  refine ⟨u, v, fun h0 ↦ ?_⟩
  have hev := congrArg (eval gd) h0
  rw [map_zero, map_sub, map_mul, map_mul, hup_gd, hup_gd, hup_gd, hup_gd] at hev
  have hmul : ((eval gd Dβ) ^ A.totalDegree) ^ 2 *
      (a0u * eval ![1, v 0, v 1, v 2] (topA P (q 1) (q 2) (q 3)) -
       eval ![0, v 0, v 1, v 2] (topA P (q 1) (q 2) (q 3)) * a1u) = 0 := by
    dsimp only [a0u, a1u]; linear_combination hev
  exact hv_ne ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (pow_ne_zero _ hDβ_gd)))


lemma k0_Wkill_ne [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (isStage2 : Bool) (r_kill : Fin 4)
    (hWk_ne_hyp : if isStage2 then True else ¬ OmegaZeroOnPin P F_w1 r_kill) :
    WkillPolyK0 P isStage2 r_kill ≠ 0 := by
  have hMA := h.multiAffine
  set Wk := solveWronskian P (lagW3 r_kill)
  let up0Sub28 := up0Sub28K0 (K := K) isStage2
  let WkillPoly := WkillPolyK0 P isStage2 r_kill
  -- Extract a witness `a_w : Vertex 4 → K` where `eval a_w Wk ≠ 0` (on `F_w1` in Stage 1, arbitrary in Stage 2):
  have hex_w : ∃ a_w : Vertex 4 → K, (isStage2 = false → ∀ v, Cube.weight v = 1 → a_w v = a_w (lagW1 0)) ∧
      eval a_w Wk ≠ 0 := by
    cases isStage2
    · unfold OmegaZeroOnPin at hWk_ne_hyp; push Not at hWk_ne_hyp
      obtain ⟨x₁, x₂, a_w, ha_w⟩ := hWk_ne_hyp
      refine ⟨pinProfile F_w1 x₁ x₂ a_w, fun _ v hv ↦ ?_, ha_w⟩
      have h1 : Cube.weight (lagW1 0) = 1 := by decide
      rw [pinProfile_F_w1_eq, ite_eq_left hv, pinProfile_F_w1_eq, ite_eq_left h1]
    · obtain ⟨a_w, ha_w⟩ := CubeType.exists_eval_ne_zero_iff.mpr
        (solveWronskian_ne_zero h.irreducible h.fullSupport hMA (lagW3_ne_top4V r_kill))
      exact ⟨a_w, (fun h0 ↦ by cases h0), ha_w⟩
  obtain ⟨a_w, ha_w1, ha_wne⟩ := hex_w
  let g28 : Fin 28 → K := fun i ↦
    if i.1 = 1 then a_w (fun _ ↦ false)
    else if i.1 = 2 then a_w (lagW1 0)
    else if h1 : 8 ≤ i.1 ∧ i.1 < 12 then a_w (lagW1 ⟨i.1 - 8, by omega⟩)
    else if h2 : 18 ≤ i.1 ∧ i.1 < 24 then a_w (lagW2 ⟨i.1 - 18, by omega⟩)
    else if h3 : 24 ≤ i.1 then a_w (lagW3 ⟨i.1 - 24, by omega⟩)
    else 0
  intro h0; have hev := congrArg (eval g28) h0
  rw [map_zero] at hev; dsimp only [WkillPoly, WkillPolyK0] at hev; rw [eval_aeval_eq] at hev
  have harg : (fun v ↦ eval g28 (up0Sub28 v)) = Function.update a_w top4V 0 := by
    funext v; by_cases hv0 : Cube.weight v = 0
    · have hbot : v = fun _ ↦ false := by revert v hv0; decide
      subst hbot
      rw [Function.update_of_ne (by decide : (fun _ : Fin 4 ↦ false) ≠ top4V)]
      simp [up0Sub28, up0Sub28K0, weight_bot4V_eq, show g28 1 = a_w (fun _ ↦ false) from rfl]
    · by_cases hv1 : Cube.weight v = 1
      · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv1; omega
        rw [Function.update_of_ne hneT]; cases isStage2
        · simp [up0Sub28, up0Sub28K0, hv1, show g28 2 = a_w (lagW1 0) from rfl, ha_w1 rfl v hv1]
        · simp only [up0Sub28, up0Sub28K0, hv1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, eval_X]
          dsimp only [g28]; split_ifs <;> try omega
          have hfin : (⟨8 + (lagW1Idx v).1 - 8, by omega⟩ : Fin 4) = lagW1Idx v := Fin.ext (by dsimp; omega)
          rw [hfin, lagW1_lagW1Idx hv1]
      · by_cases hv2 : Cube.weight v = 2
        · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv2; omega
          rw [Function.update_of_ne hneT]
          simp only [up0Sub28, up0Sub28K0, hv2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, eval_X]
          dsimp only [g28]; split_ifs <;> try omega
          have hfin : (⟨18 + (lagW2Idx v).1 - 18, by omega⟩ : Fin 6) = lagW2Idx v := Fin.ext (by dsimp; omega)
          rw [hfin, lagW2_lagW2Idx hv2]
        · by_cases hv3 : Cube.weight v = 3
          · have hneT : v ≠ top4V := fun hT ↦ by rw [hT, weight_top4V_eq] at hv3; omega
            rw [Function.update_of_ne hneT]
            simp only [up0Sub28, up0Sub28K0, hv3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, eval_X]
            dsimp only [g28]; split_ifs <;> try omega
            have hfin : (⟨24 + (lagW3Idx v).1 - 24, by omega⟩ : Fin 4) = lagW3Idx v := Fin.ext (by dsimp; omega)
            rw [hfin, lagW3_lagW3Idx hv3]
          · have hle := Cube.CountingCompletion.weight_le v
            have h4v : Cube.weight v = 4 := by omega
            have hT : v = top4V := (weight_eq_four_iff v).mp h4v
            subst hT; simp [up0Sub28, up0Sub28K0, hv0, hv1, hv2, hv3]
  rw [harg, eval_update_of_degreeOf_zero' (degreeOf_solveWronskian_top4V' hMA (lagW3 r_kill))] at hev
  exact ha_wne hev


lemma k0_upSubB2_ev (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4)
    (g : Fin 24 → K) (hβ : ∀ r, eval g (βPolyK0 P isStage2 r) ≠ 0)
    (hβ0l : eval g (β0Low0PolyK0 P isStage2) ≠ 0)
    (y0 y1 y2 y3 : MvPolynomial (Fin 24) K) (Q : MvPolynomial (Vertex 4) K) :
    eval g (clearEvalMv (upSubB2K0 P isStage2 r_kill y0 y1 y2 y3) (DallK0 P isStage2) Q) =
      (eval g (DallK0 P isStage2)) ^ Q.totalDegree * eval (fun v ↦
        if _hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then
          eval g (upSubBaseK0 P isStage2 r_kill (fun _ ↦ 0) v) / eval g (DβK0 P isStage2)
        else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
          match lagW3Idx v with
          | 0 => eval g y0 / eval g (DallK0 P isStage2)
          | 1 => eval g y1 / eval g (DallK0 P isStage2)
          | 2 => eval g y2 / eval g (DallK0 P isStage2)
          | 3 => eval g y3 / eval g (DallK0 P isStage2)
        else 0) Q := by
  let βPoly := βPolyK0 P isStage2; let Dβ := DβK0 P isStage2
  let β0Low0Poly := β0Low0PolyK0 P isStage2; let β0Low0_s := β0Low0sK0 P isStage2
  let Dall := DallK0 P isStage2; let upSubBase := upSubBaseK0 P isStage2 r_kill
  let upSubB2 := upSubB2K0 P isStage2 r_kill
  have hDβ : eval g Dβ ≠ 0 := by dsimp only [Dβ, DβK0]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ r
  have hDall : eval g Dall ≠ 0 := by
    dsimp only [Dall, DallK0, β0Low0_s, β0Low0sK0]; rw [map_mul, map_mul, map_pow]
    exact mul_ne_zero hDβ (mul_ne_zero (pow_ne_zero _ hDβ) hβ0l)
  rw [clearEvalMv_eval _ _ _ _ hDall]; congr 1
  refine congrArg (fun f ↦ eval f Q) (funext fun v ↦ ?_)
  dsimp only [upSubB2, Dall]; unfold upSubB2K0
  split_ifs with hv h4
  · simp only [map_mul, DallK0]
    have hDβ' : eval g (DβK0 P isStage2) ≠ 0 := hDβ
    have hβs : eval g (β0Low0sK0 P isStage2) ≠ 0 := by
      dsimp only [β0Low0sK0]; rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ hDβ') hβ0l
    field_simp [hDβ', hβs]
  · cases lagW3Idx v using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases with
          | zero => rfl
          | succ i => exact i.elim0
  · simp

def gE0x2K0 (g' : Fin 24 → K) : Fin 24 → K :=
  fun i ↦ if 8 ≤ i.1 ∧ i.1 < 12 then g' 2 else g' i

noncomputable def subE0K0 : Fin 24 → MvPolynomial (Fin 24) K :=
  fun i ↦ if 8 ≤ i.1 ∧ i.1 < 12 then X 2 else X i

def gSyncK0 (g' : Fin 24 → K) : Fin 24 → K :=
  fun i ↦ if h : 18 ≤ i.1 then g' ⟨18 + (syncW ⟨i.1 - 18, by omega⟩).1, by omega⟩ else g' i

noncomputable def subSyncK0 : Fin 24 → MvPolynomial (Fin 24) K :=
  fun i ↦
    if 8 ≤ i.1 ∧ i.1 < 12 then X 2
    else if h : 18 ≤ i.1 then X ⟨18 + (syncW ⟨i.1 - 18, by omega⟩).1, by omega⟩
    else X i

lemma haeval_e0K0 (p : MvPolynomial (Fin 24) K) (g' : Fin 24 → K) :
    eval g' (aeval (subE0K0 (K := K)) p) = eval (gE0x2K0 g') p := by
  rw [eval_aeval_eq]; congr 2; funext i; dsimp only [subE0K0, gE0x2K0]; split_ifs <;> simp

lemma haeval_syncK0 (p : MvPolynomial (Fin 24) K) (g' : Fin 24 → K) :
    eval g' (aeval (subSyncK0 (K := K)) p) = eval (gSyncK0 (gE0x2K0 g')) p := by
  rw [eval_aeval_eq]; congr 2; funext i; dsimp only [subSyncK0, gSyncK0, gE0x2K0]
  split_ifs <;> simp_all <;> omega

lemma hgd_e0K0 (q : Fin 5 → K) : gE0x2K0 (gdK0 q) = gdK0 q := funext fun i ↦ by
  dsimp only [gE0x2K0, gdK0]; split_ifs with h1 <;> first | rfl | omega

lemma hgd_syncK0 (q : Fin 5 → K) : gSyncK0 (gE0x2K0 (gdK0 q)) = gdK0 q := funext fun i ↦ by
  rw [hgd_e0K0]; dsimp only [gSyncK0, gdK0]; split_ifs with h1 <;> first | rfl | omega

include fieldK in
lemma hgs_e0K0 (g' : Fin 24 → K) : gE0x2K0 (gSyncK0 (gE0x2K0 g')) = gSyncK0 (gE0x2K0 g') :=
  funext fun i ↦ by dsimp only [gE0x2K0, gSyncK0]; split_ifs <;> first | rfl | omega

include fieldK in
lemma gWK0_gSyncK0 (g' : Fin 24 → K) : gWK0 (gSyncK0 g') = gWK0 g' ∘ syncW := funext fun s ↦ by
  dsimp only [Function.comp_apply, gWK0, gSyncK0]
  rw [dite_eq_left (by omega : 18 ≤ 18 + s.1)]
  congr 1; apply Fin.ext; exact congrArg (fun x : Fin 6 ↦ 18 + (syncW x).1) (Fin.ext (by dsimp; omega))

lemma k0_no_pert_base (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r_kill : Fin 4) (q4 : K)
    (g₁ g₂ : Fin 24 → K)
    (h012 : g₁ 0 = g₂ 0 ∧ g₁ 1 = g₂ 1 ∧ g₁ 2 = g₂ 2)
    (he0 : isStage2 = true → ∀ j : Fin 4, g₁ ⟨8 + j.1, by omega⟩ = g₂ ⟨8 + j.1, by omega⟩)
    (hw : ∀ s : Fin 6, g₁ ⟨18 + s.1, by omega⟩ = g₂ ⟨18 + s.1, by omega⟩) :
    (∀ r, eval g₁ (βPolyK0 P isStage2 r) = eval g₂ (βPolyK0 P isStage2 r)) ∧
    (∀ r, eval g₁ (αPolyK0 P isStage2 r) = eval g₂ (αPolyK0 P isStage2 r)) ∧
    eval g₁ (DβK0 P isStage2) = eval g₂ (DβK0 P isStage2) ∧
    (∀ r, eval g₁ (tNumK0 P isStage2 r) = eval g₂ (tNumK0 P isStage2 r)) ∧
    eval g₁ (β0Low0PolyK0 P isStage2) = eval g₂ (β0Low0PolyK0 P isStage2) ∧
    eval g₁ (dB0Low0PolyK0 P isStage2) = eval g₂ (dB0Low0PolyK0 P isStage2) ∧
    eval g₁ (dB1BasePolyK0 P isStage2) = eval g₂ (dB1BasePolyK0 P isStage2) ∧
    eval g₁ (u1sK0 P isStage2 r_kill q4) = eval g₂ (u1sK0 P isStage2 r_kill q4) ∧
    eval g₁ (v12sK0 P isStage2 r_kill q4) = eval g₂ (v12sK0 P isStage2 r_kill q4) := by
  have haL_eq (r : Fin 4) (v : Vertex 4) :
      eval (g₁ ∘ embLowK0 r) (aLK0 (K := K) isStage2 v) = eval (g₂ ∘ embLowK0 r) (aLK0 (K := K) isStage2 v) := by
    dsimp only [aLK0]; by_cases h0' : Cube.weight v = 0
    · simp only [h0', ↓reduceIte, eval_X, Function.comp_apply, embLowK0_zero]; exact h012.1
    · by_cases h1' : Cube.weight v = 1
      · simp only [h1', show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, eval_X, Function.comp_apply, embLowK0_one]; exact h012.2.1
      · by_cases h2' : Cube.weight v = 2
        · by_cases hs : (lagW2Idx v).1 < 3
          · simp only [h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hs, ↓reduceIte, eval_X, Function.comp_apply, embLowK0_two]; exact h012.2.2
          · cases hst : isStage2
            · simp only [h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hs, ↓reduceIte, Bool.false_eq_true, eval_X, Function.comp_apply, embLowK0_two]; exact h012.2.2
            · simp only [h2', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hs, ↓reduceIte, eval_X, Function.comp_apply, embLowK0]
              have hcond : 7 + (lagW2Idx v).1 ≠ 0 ∧ 7 + (lagW2Idx v).1 ≠ 1 ∧ 7 + (lagW2Idx v).1 ≠ 2 ∧
                  ¬ 7 + (lagW2Idx v).1 < 7 ∧ ¬ 7 + (lagW2Idx v).1 < 10 ∧ 7 + (lagW2Idx v).1 < 13 := by omega
              simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2, ↓reduceIte, ↓reduceDIte]
              exact he0 hst _
        · by_cases h3' : Cube.weight v = 3
          · by_cases hm0 : lagW3Idx v = 0
            · simp only [h3', show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, hm0, ↓reduceIte]; rfl
            · simp only [h3', show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, hm0, ↓reduceIte, eval_X, Function.comp_apply, embLowK0]
              have hcond : 12 + (lagW3Idx v).1 ≠ 0 ∧ 12 + (lagW3Idx v).1 ≠ 1 ∧ 12 + (lagW3Idx v).1 ≠ 2 ∧
                  ¬ 12 + (lagW3Idx v).1 < 7 ∧ ¬ 12 + (lagW3Idx v).1 < 10 ∧ ¬ 12 + (lagW3Idx v).1 < 13 := by
                have : (lagW3Idx v).1 ≥ 1 := Nat.pos_of_ne_zero fun h' ↦ hm0 (Fin.ext h'); omega
              simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2, ↓reduceIte, ↓reduceDIte]
              exact hw _
          · simp only [h0', h1', h2', h3', ↓reduceIte]; rfl
  have hβ_eq (r : Fin 4) : eval g₁ (βPolyK0 P isStage2 r) = eval g₂ (βPolyK0 P isStage2 r) := by
    dsimp only [βPolyK0]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext v; rw [eval_rename, eval_rename]; exact haL_eq r v
  have hα_eq (r : Fin 4) : eval g₁ (αPolyK0 P isStage2 r) = eval g₂ (αPolyK0 P isStage2 r) := by
    dsimp only [αPolyK0]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext v; split_ifs
    · rfl
    · rw [eval_rename, eval_rename]; exact haL_eq r v
  have hDβ_eq : eval g₁ (DβK0 P isStage2) = eval g₂ (DβK0 P isStage2) := by
    dsimp only [DβK0]; rw [map_prod, map_prod]; exact Finset.prod_congr rfl fun r _ ↦ hβ_eq r
  have ht_eq (r : Fin 4) : eval g₁ (tNumK0 P isStage2 r) = eval g₂ (tNumK0 P isStage2 r) := by
    dsimp only [tNumK0]; simp only [map_mul, map_neg, map_prod, hα_eq r]
    congr 1; exact Finset.prod_congr rfl fun s _ ↦ hβ_eq s
  have hclear_eq (Q : MvPolynomial (Vertex 4) K) (s : Vertex 4 → MvPolynomial (Fin 24) K)
      (hs : ∀ v, eval g₁ (s v) = eval g₂ (s v)) (D : MvPolynomial (Fin 24) K) (hD : eval g₁ D = eval g₂ D) :
      eval g₁ (clearEvalMv s D Q) = eval g₂ (clearEvalMv s D Q) := by
    unfold clearEvalMv; rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [map_mul, map_pow, eval_C, hD]; congr 1
    rw [map_prod, map_prod]; exact Finset.prod_congr rfl fun v _ ↦ by simp [hs v]
  have hβ0_eq : eval g₁ (β0Low0PolyK0 P isStage2) = eval g₂ (β0Low0PolyK0 P isStage2) := by
    dsimp only [β0Low0PolyK0]
    exact hclear_eq _ _ (fun v ↦ by split_ifs <;> simp [h012, hDβ_eq, ht_eq]) _ hDβ_eq
  have hdB0_eq : eval g₁ (dB0Low0PolyK0 P isStage2) = eval g₂ (dB0Low0PolyK0 P isStage2) := by
    dsimp only [dB0Low0PolyK0]
    exact hclear_eq _ _ (fun v ↦ by split_ifs <;> simp [h012, hDβ_eq, ht_eq]) _ hDβ_eq
  have hdB1_eq : eval g₁ (dB1BasePolyK0 P isStage2) = eval g₂ (dB1BasePolyK0 P isStage2) := by
    dsimp only [dB1BasePolyK0]; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext v; rw [eval_rename, eval_rename]; exact haL_eq 1 v
  have hDall_eq : eval g₁ (DallK0 P isStage2) = eval g₂ (DallK0 P isStage2) := by
    dsimp only [DallK0, β0Low0sK0]; simp only [map_mul, map_pow, hDβ_eq, hβ0_eq]
  have hupB_eq (v : Vertex 4) : eval g₁ (upSubBaseK0 P isStage2 r_kill (fun _ ↦ 0) v) =
      eval g₂ (upSubBaseK0 P isStage2 r_kill (fun _ ↦ 0) v) := by
    unfold upSubBaseK0
    by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
    · rw [dite_eq_left hv]; dsimp only
      split_ifs with h0' h1' h2' hb hst
      · simp [h012.1, hDβ_eq]
      · simp [h012.2.1, hDβ_eq]
      · simp [he0 hst, hDβ_eq]
      · simp [h012.2.2, hDβ_eq]
      · simp [h012.2.2, hDβ_eq]
      · simp [hw, hDβ_eq]
      · exact ht_eq _
    · rw [dite_eq_right hv]; split_ifs <;> simp
  have hb1_eq : eval g₁ (b1NumK0 P isStage2) = eval g₂ (b1NumK0 P isStage2) := by
    dsimp only [b1NumK0, β0Low0sK0]
    simp only [map_mul, map_neg, map_prod, map_pow, hdB1_eq, hDβ_eq, hβ0_eq]
    congr 2; exact Finset.prod_congr rfl fun s _ ↦ hβ_eq s
  have hz0_eq : eval g₁ (z0StarNumK0 P isStage2) = eval g₂ (z0StarNumK0 P isStage2) := by
    dsimp only [z0StarNumK0, dB0Low0sK0]; simp only [map_mul, map_neg, map_pow, hdB0_eq, hDβ_eq]
  have hy3_eq : eval g₁ (y3StarNumK0 P isStage2 q4) = eval g₂ (y3StarNumK0 P isStage2 q4) := by
    dsimp only [y3StarNumK0]; simp only [map_mul, eval_C, hDall_eq]
  have hu1_eq : eval g₁ (u1sK0 P isStage2 r_kill q4) = eval g₂ (u1sK0 P isStage2 r_kill q4) := by
    dsimp only [u1sK0, u1PolyK0]; simp only [map_mul, map_pow, hDall_eq]
    refine congrArg (fun x ↦ (eval g₂ (DallK0 P isStage2)) ^ (pderiv (lagW3 1) (pderiv (lagW3 2) (pderiv top4V P))).totalDegree * x)
      (hclear_eq _ _ (fun v ↦ ?_) _ hDall_eq)
    unfold upSubB2K0; split_ifs
    · dsimp only [β0Low0sK0]; simp only [map_mul, map_pow, hupB_eq v, hDβ_eq, hβ0_eq]
    · cases lagW3Idx v using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases with
          | zero => exact hb1_eq
          | succ i => cases i using Fin.cases with
            | zero => exact hy3_eq
            | succ i => exact i.elim0
    · rfl
  have hv12_eq : eval g₁ (v12sK0 P isStage2 r_kill q4) = eval g₂ (v12sK0 P isStage2 r_kill q4) := by
    dsimp only [v12sK0, v12PolyK0]; simp only [map_mul, map_pow, hDall_eq]
    refine congrArg (fun x ↦ (eval g₂ (DallK0 P isStage2)) ^ (pderiv (lagW3 0) (pderiv (lagW3 1) (pderiv top4V P))).totalDegree * x)
      (hclear_eq _ _ (fun v ↦ ?_) _ hDall_eq)
    unfold upSubB2K0; split_ifs
    · dsimp only [β0Low0sK0]; simp only [map_mul, map_pow, hupB_eq v, hDβ_eq, hβ0_eq]
    · cases lagW3Idx v using Fin.cases with
      | zero => exact hz0_eq
      | succ i => cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases with
          | zero => rfl
          | succ i => cases i using Fin.cases with
            | zero => exact hy3_eq
            | succ i => exact i.elim0
    · rfl
  exact ⟨hβ_eq, hα_eq, hDβ_eq, ht_eq, hβ0_eq, hdB0_eq, hdB1_eq, hu1_eq, hv12_eq⟩

lemma k0_ht_e0x2 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (isStage2 : Bool)
    (hfact01 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 0 = 0 ∧ HA.degreeOf 1 = 0 ∧ HB.degreeOf 0 = 0 ∧ HB.degreeOf 1 = 0 ∧
        topA P x₀ x₁ x₂ = (X 0 - X 1) * HA ∧ topB P x₀ x₁ x₂ = (X 0 - X 1) * HB)
    (g' : Fin 24 → K) (hβ' : ∀ r, eval (gE0x2K0 g') (βPolyK0 P isStage2 r) ≠ 0) (r : Fin 4) :
    eval (gE0x2K0 g') (tNumK0 P isStage2 r) / eval (gE0x2K0 g') (DβK0 P isStage2) =
      wSliceK0 (gWK0 (gE0x2K0 g')) r 0 1 := by
  have hbase_eq_lin := k0_base_eq_lin (K := K) isStage2
  have hβPoly_ev := k0_βPoly_ev P isStage2
  have hαPoly_ev := k0_αPoly_ev P isStage2
  have hdiv : eval (gE0x2K0 g') (tNumK0 P isStage2 r) / eval (gE0x2K0 g') (DβK0 P isStage2) =
      -eval (gE0x2K0 g') (αPolyK0 P isStage2 r) / eval (gE0x2K0 g') (βPolyK0 P isStage2 r) := by
    dsimp only [tNumK0, DβK0]; simp only [map_mul, map_neg, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval (gE0x2K0 g') (βPolyK0 P isStage2 s)) (Finset.mem_univ r)]
    have hpr : (∏ s ∈ Finset.univ.erase r, eval (gE0x2K0 g') (βPolyK0 P isStage2 s)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ' s
    field_simp [hβ' r, hpr]
  rw [hdiv]
  set g0 := gE0x2K0 g'
  obtain ⟨H_A, _, hHA0', _, _, _, htopA_g, _⟩ := hfact01 (g0 0) (g0 1) (g0 2)
  have hgE0' : gE0K0 isStage2 g0 = fun _ ↦ g0 2 := funext fun j ↦ by
    dsimp only [gE0K0, g0, gE0x2K0]; cases isStage2
    · rfl
    · simp [show 8 ≤ 8 + j.1 ∧ 8 + j.1 < 12 by omega]
  have hα_val : eval g0 (αPolyK0 P isStage2 r) = eval (wSliceK0 (gWK0 g0) r 0) (topA P (g0 0) (g0 1) (g0 2)) := by
    rw [hαPoly_ev, SmoothRat.evalMv_val0, eval_topA]; congr 2; funext v
    by_cases hv : v = lagW3 0
    · subst hv; simp [SmoothRat.val0_const, topProfile, wSliceK0, show Cube.weight (lagW3 0) = 3 by decide, lagW3Idx_lagW3]
    · rw [Function.update_of_ne hv, hgE0']
      exact congrFun (baseLowerSRK0_val0_stage1 (g0 0) (g0 1) (g0 2) (gDvK0 isStage2 g0) (gDe0K0 isStage2 g0) (gDeK0 g0) (gWK0 g0) r) v
  have hβ_val : eval g0 (βPolyK0 P isStage2 r) = eval (wSliceK0 (gWK0 g0) r 0) (pderiv 0 (topA P (g0 0) (g0 1) (g0 2))) := by
    rw [hβPoly_ev]
    have hden1 : (SmoothRat.evalMv (baseLowerSRK0 (gX₀K0 g0) (gX₁K0 g0) (gX₂K0 g0) (gDvK0 isStage2 g0) (gE0K0 isStage2 g0) (gDe0K0 isStage2 g0) (gDeK0 g0) (gWK0 g0) r)
        (pderiv (lagW3 0) (pderiv top4V P))).den = 1 := by
      rw [show baseLowerSRK0 (gX₀K0 g0) (gX₁K0 g0) (gX₂K0 g0) (gDvK0 isStage2 g0) (gE0K0 isStage2 g0) (gDe0K0 isStage2 g0) (gDeK0 g0) (gWK0 g0) r =
          fun v ↦ SmoothRat.lin (eval (g0 ∘ embLowK0 r) (aLK0 isStage2 v)) (eval (g0 ∘ embLowK0 r) (bLK0 isStage2 v)) from funext (hbase_eq_lin g0 r)]
      simp [SmoothRat.evalMv, SmoothRat.lin]
    have hv0 := evalMv_num_eval0_of_den1 (baseLowerSRK0 (gX₀K0 g0) (gX₁K0 g0) (gX₂K0 g0) (gDvK0 isStage2 g0) (gE0K0 isStage2 g0) (gDe0K0 isStage2 g0) (gDeK0 g0) (gWK0 g0) r)
      (pderiv (lagW3 0) (pderiv top4V P)) hden1
    rw [hv0, show gX₀K0 g0 = g0 0 from rfl, show gX₁K0 g0 = g0 1 from rfl, show gX₂K0 g0 = g0 2 from rfl, hgE0', baseLowerSRK0_val0_stage1]
    exact eval_topProfile_pderiv_lagW3_topA hMA (g0 0) (g0 1) (g0 2) (wSliceK0 (gWK0 g0) r 0) 0
  have hd0_eq : pderiv (0 : Fin 4) (topA P (g0 0) (g0 1) (g0 2)) = H_A := by
    rw [htopA_g, Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero hHA0', smul_zero, zero_add]; simp [pderiv_X]
  rw [hα_val, hβ_val, hd0_eq, htopA_g, map_mul, map_sub, eval_X, eval_X, show wSliceK0 (gWK0 g0) r 0 0 = 0 by simp [wSliceK0]]
  have hHA_ne : eval (wSliceK0 (gWK0 g0) r 0) H_A ≠ 0 := by rw [← hd0_eq, ← hβ_val]; exact hβ' r
  field_simp [hHA_ne]; ring

lemma k0_w0_match {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (isStage2 : Bool)
    (hfact01 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 0 = 0 ∧ HA.degreeOf 1 = 0 ∧ HB.degreeOf 0 = 0 ∧ HB.degreeOf 1 = 0 ∧
        topA P x₀ x₁ x₂ = (X 0 - X 1) * HA ∧ topB P x₀ x₁ x₂ = (X 0 - X 1) * HB)
    (g' : Fin 24 → K) (hβ' : ∀ r, eval (gSyncK0 (gE0x2K0 g')) (βPolyK0 P isStage2 r) ≠ 0) (m : Fin 3) :
    eval (gSyncK0 (gE0x2K0 g')) (tNumK0 P isStage2 ⟨m.1 + 1, by omega⟩) /
      eval (gSyncK0 (gE0x2K0 g')) (DβK0 P isStage2) =
      (gSyncK0 (gE0x2K0 g')) (embLowK0 1 ⟨13 + m.1, by omega⟩) := by
  have ht1 := k0_ht_e0x2 hMA isStage2 hfact01 (gSyncK0 (gE0x2K0 g')) (by rwa [hgs_e0K0]) ⟨m.1 + 1, by omega⟩
  rw [hgs_e0K0] at ht1; rw [ht1]
  have hgW_sync : gWK0 (gSyncK0 (gE0x2K0 g')) = gWK0 (gE0x2K0 g') ∘ syncW := gWK0_gSyncK0 (gE0x2K0 g')
  rw [hgW_sync]
  have hm1 := wSliceK0_m1_eq (gWK0 (gE0x2K0 g') ∘ syncW)
  have hsync1 := wSliceK0_syncW_one (gWK0 (gE0x2K0 g')) 0
  have hsync0 := wSliceK0_syncW_zero (gWK0 (gE0x2K0 g')) 0
  have hemb_w : (gSyncK0 (gE0x2K0 g')) (embLowK0 1 ⟨13 + m.1, by omega⟩) =
      wSliceK0 (gWK0 (gE0x2K0 g') ∘ syncW) 1 0 ⟨m.1 + 1, by omega⟩ := by
    rw [← hgW_sync]; dsimp only [wSliceK0, gWK0, embLowK0]
    have hcond : 13 + m.1 ≠ 0 ∧ 13 + m.1 ≠ 1 ∧ 13 + m.1 ≠ 2 ∧ ¬ 13 + m.1 < 7 ∧
        ¬ 13 + m.1 < 10 ∧ ¬ 13 + m.1 < 13 ∧ (⟨m.1 + 1, by omega⟩ : Fin 4) ≠ 0 := by
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        fun h0 ↦ by have := congrArg Fin.val h0; dsimp at this; omega⟩
    have hfin : (⟨13 + m.1 - 12, by omega⟩ : Fin 4) = ⟨m.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2.1, hcond.2.2.2.2.2.2, ↓reduceIte, ↓reduceDIte, hfin]
  rw [hemb_w, hsync1]
  fin_cases m
  · exact hm1.2.1.trans (congrFun hsync0 1)
  · exact hm1.2.2.1.trans (congrFun hsync0 2)
  · exact hm1.2.2.2.trans (congrFun hsync0 3)

lemma k0_Q_branch2_stage1 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (r_kill : Fin 4)
    (hfact01 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 0 = 0 ∧ HA.degreeOf 1 = 0 ∧ HB.degreeOf 0 = 0 ∧ HB.degreeOf 1 = 0 ∧
        topA P x₀ x₁ x₂ = (X 0 - X 1) * HA ∧ topB P x₀ x₁ x₂ = (X 0 - X 1) * HB)
    (Ck : MvPolynomial (Fin 16) K)
    (hCk_inv_36 : ∀ (s : Fin 16), 3 ≤ s.1 ∧ s.1 < 7 → ∀ (p : Fin 16 → K) (c : K), eval (Function.update p s c) Ck = eval p Ck)
    (q : Fin 5 → K)
    (hDβ_gd : eval (gdK0 q) (DβK0 P false) ≠ 0)
    (hβ0Low0_gd : eval (gdK0 q) (β0Low0PolyK0 P false) ≠ 0)
    (hv12_gd_ne : eval (gdK0 q) (v12sK0 P false r_kill (q 4)) ≠ 0)
    (hWlow_ne : Wlow0PolyK0 P false Ck ≠ 0)
    (hbadE0 : badEPolyK0 P false r_kill Ck (q 4) = 0) :
    (aeval (subSyncK0 (K := K)) (Wlow0PolyK0 P false Ck) ≠ 0) ∧
    (∀ g' : Fin 24 → K, (∀ r, eval (gSyncK0 (gE0x2K0 g')) (βPolyK0 P false r) ≠ 0) →
      eval (gSyncK0 (gE0x2K0 g')) (Wlow0PolyK0 P false Ck) =
        (eval (gSyncK0 (gE0x2K0 g')) (DβK0 P false)) ^ Ck.totalDegree *
          eval (gSyncK0 (gE0x2K0 g')) (rename (embLowK0 1) Ck)) := by
  have heq_full : (DβK0 P false) ^ (2 * (pderiv (lagW3 0) (pderiv top4V P)).totalDegree) *
      Wlow0PolyK0 P false Ck * (βPolyK0 P false 1) ^ 2 * u1sK0 P false r_kill (q 4) =
      (DβK0 P false) ^ Ck.totalDegree * rename (embLowK0 1) Ck *
      (β0Low0PolyK0 P false) ^ 2 * v12sK0 P false r_kill (q 4) := sub_eq_zero.mp hbadE0
  have hB_ne : (DβK0 P false) ^ Ck.totalDegree * (β0Low0PolyK0 P false) ^ 2 * v12sK0 P false r_kill (q 4) ≠ 0 := by
    intro h0; have hev := congrArg (eval (gdK0 q)) h0
    rw [map_zero, map_mul, map_mul, map_pow, map_pow] at hev
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hDβ_gd) (pow_ne_zero _ hβ0Low0_gd)) hv12_gd_ne hev
  have hCk_inv_of_poly1 (s : Fin 16)
      (hinv : ∀ (g' : Fin 24 → K) (c : K), eval (Function.update g' (embLowK0 1 s) c) (rename (embLowK0 1) Ck) = eval g' (rename (embLowK0 1) Ck)) :
      ∀ (p : Fin 16 → K) (c : K), eval (Function.update p s c) Ck = eval p Ck := by
    intro p c
    let g' : Fin 24 → K := fun j ↦ if hj : ∃ t : Fin 16, embLowK0 1 t = j then p hj.choose else 0
    have hg'_comp : g' ∘ embLowK0 1 = p := funext fun t ↦ by
      have hex : ∃ t' : Fin 16, embLowK0 1 t' = embLowK0 1 t := ⟨t, rfl⟩
      simp only [Function.comp_apply, g', dite_eq_left hex]
      exact congrArg p (embLowK0_injective 1 hex.choose_spec)
    have hupd_comp : Function.update g' (embLowK0 1 s) c ∘ embLowK0 1 = Function.update p s c := funext fun t ↦ by
      by_cases ht : t = s
      · subst ht; simp
      · rw [Function.comp_apply, Function.update_of_ne (fun heq ↦ ht (embLowK0_injective 1 heq)), Function.update_of_ne ht]
        exact congrFun hg'_comp t
    have h1 := hinv g' c
    rw [eval_rename, eval_rename, hupd_comp, hg'_comp] at h1; exact h1
  have hWlow0_ev (g' : Fin 24 → K) (hD : eval g' (DβK0 P false) ≠ 0) :
      eval g' (Wlow0PolyK0 P false Ck) = (eval g' (DβK0 P false)) ^ Ck.totalDegree *
        eval (fun i : Fin 16 ↦ eval g' (sub16Low0K0 P false i) / eval g' (DβK0 P false)) Ck :=
    clearEvalMv_eval (sub16Low0K0 P false) (DβK0 P false) Ck g' hD
  have hinv_1012 (s : Fin 16) (hs : s.1 = 10 ∨ s.1 = 11 ∨ s.1 = 12) :
      ∀ (p : Fin 16 → K) (c : K), eval (Function.update p s c) Ck = eval p Ck := by
    have hidx_range : 8 ≤ (embLowK0 1 s).1 ∧ (embLowK0 1 s).1 < 12 := by
      rcases hs with h10 | h11 | h12
      · have : s = 10 := Fin.ext h10; subst this; decide
      · have : s = 11 := Fin.ext h11; subst this; decide
      · have : s = 12 := Fin.ext h12; subst this; decide
    have hbase_inv (g' : Fin 24 → K) (c : K) :=
      k0_no_pert_base P false r_kill (q 4) (Function.update g' (embLowK0 1 s) c) g'
        ⟨by simp [Function.update_of_ne (show (0 : Fin 24) ≠ embLowK0 1 s by intro h0; have := congrArg Fin.val h0; dsimp at this; omega)],
         by simp [Function.update_of_ne (show (1 : Fin 24) ≠ embLowK0 1 s by intro h0; have := congrArg Fin.val h0; dsimp at this; omega)],
         by simp [Function.update_of_ne (show (2 : Fin 24) ≠ embLowK0 1 s by intro h0; have := congrArg Fin.val h0; dsimp at this; omega)]⟩
        (fun htr ↦ by cases htr)
        (fun j ↦ by simp [Function.update_of_ne (show (⟨18 + j.1, by omega⟩ : Fin 24) ≠ embLowK0 1 s by intro h0; have := congrArg Fin.val h0; dsimp at this; omega)])
    have hWlow_inv (g' : Fin 24 → K) (c : K) :
        eval (Function.update g' (embLowK0 1 s) c) (Wlow0PolyK0 P false Ck) = eval g' (Wlow0PolyK0 P false Ck) := by
      have hbi := hbase_inv g' c
      unfold Wlow0PolyK0 clearEvalMv; rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [map_mul, map_pow, eval_C, hbi.2.2.1]; congr 1
      rw [map_prod, map_prod]; refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [map_pow, map_pow]; congr 1; dsimp only [sub16Low0K0]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with h0' h1' h2' h3' h4' h5'
      · simp [hbi.2.2.1, Function.update_of_ne (show (0 : Fin 24) ≠ embLowK0 1 s by intro h0; have := congrArg Fin.val h0; dsimp at this; omega)]
      · simp [hbi.2.2.1, Function.update_of_ne (show (1 : Fin 24) ≠ embLowK0 1 s by intro h0; have := congrArg Fin.val h0; dsimp at this; omega)]
      · simp [hbi.2.2.1, Function.update_of_ne (show (2 : Fin 24) ≠ embLowK0 1 s by intro h0; have := congrArg Fin.val h0; dsimp at this; omega)]
      · simp
      · simp [hbi.2.2.1, Function.update_of_ne (show (⟨12 + (t.1 - 7), by omega⟩ : Fin 24) ≠ embLowK0 1 s by intro h0; have := congrArg Fin.val h0; dsimp at this; omega)]
      · simp [hbi.2.2.1, Function.update_of_ne (show (⟨12 + (t.1 - 7), by omega⟩ : Fin 24) ≠ embLowK0 1 s by intro h0; have := congrArg Fin.val h0; dsimp at this; omega)]
      · exact hbi.2.2.2.1 _
    have hinv_p1 := eval_update_eq_of_mul_eq (embLowK0 1 s) hB_ne
      (show (DβK0 P false) ^ (2 * (pderiv (lagW3 0) (pderiv top4V P)).totalDegree) * Wlow0PolyK0 P false Ck * (βPolyK0 P false 1) ^ 2 * u1sK0 P false r_kill (q 4) =
          ((DβK0 P false) ^ Ck.totalDegree * (β0Low0PolyK0 P false) ^ 2 * v12sK0 P false r_kill (q 4)) * rename (embLowK0 1) Ck by linear_combination heq_full)
      (fun g' c ↦ by have hbi := hbase_inv g' c; simp only [map_mul, map_pow, hbi.2.2.1, hWlow_inv g' c, hbi.1 1, hbi.2.2.2.2.2.2.2.1])
      (fun g' c ↦ by have hbi := hbase_inv g' c; simp only [map_mul, map_pow, hbi.2.2.1, hbi.2.2.2.2.1, hbi.2.2.2.2.2.2.2.2])
    exact hCk_inv_of_poly1 s hinv_p1
  have hinv_89 (s : Fin 16) (hs : s.1 = 8 ∨ s.1 = 9) :
      ∀ (p : Fin 16 → K) (c : K), eval (Function.update p s c) Ck = eval p Ck := by
    have hidx_1516 : embLowK0 1 s = 15 ∨ embLowK0 1 s = 16 := by
      rcases hs with h8 | h9
      · have : s = 8 := Fin.ext h8; subst this; decide
      · have : s = 9 := Fin.ext h9; subst this; decide
    have hbase_inv (g' : Fin 24 → K) (c : K) :=
      k0_no_pert_base P false r_kill (q 4) (Function.update g' (embLowK0 1 s) c) g'
        ⟨by rcases hidx_1516 with h' | h' <;> simp [h'],
         by rcases hidx_1516 with h' | h' <;> simp [h'],
         by rcases hidx_1516 with h' | h' <;> simp [h']⟩
        (fun htr ↦ by cases htr)
        (fun j ↦ by
          rcases hidx_1516 with h' | h' <;> rw [h'] <;>
          · rw [Function.update_of_ne]; intro h0; have := congrArg Fin.val h0; dsimp at this; omega)
    have hWlow_inv (g' : Fin 24 → K) (c : K) :
        eval (Function.update g' (embLowK0 1 s) c) (Wlow0PolyK0 P false Ck) = eval g' (Wlow0PolyK0 P false Ck) := by
      have hpoly_inv : aeval (fun j : Fin 24 ↦ if j = embLowK0 1 s then C c else X j) (Wlow0PolyK0 P false Ck) = Wlow0PolyK0 P false Ck := by
        have hmul0 : DβK0 P false * (aeval (fun j : Fin 24 ↦ if j = embLowK0 1 s then C c else X j) (Wlow0PolyK0 P false Ck) - Wlow0PolyK0 P false Ck) = 0 := by
          apply mv_eq_of_eval_eq'; intro g0; rw [map_zero, map_mul, map_sub, eval_aeval_eq]
          by_cases hD0 : eval g0 (DβK0 P false) = 0
          · rw [hD0, zero_mul]
          · have harg0 : (fun j : Fin 24 ↦ eval g0 (if j = embLowK0 1 s then C c else X j)) =
                Function.update g0 (embLowK0 1 s) c := funext fun j ↦ by by_cases hj : j = embLowK0 1 s <;> simp [hj]
            rw [harg0]; have hbi := hbase_inv g0 c
            have hD1 : eval (Function.update g0 (embLowK0 1 s) c) (DβK0 P false) ≠ 0 := by rwa [hbi.2.2.1]
            rw [hWlow0_ev _ hD1, hWlow0_ev _ hD0, hbi.2.2.1]
            set v1 : Fin 16 → K := fun i ↦ eval (Function.update g0 (embLowK0 1 s) c) (sub16Low0K0 P false i) / eval g0 (DβK0 P false)
            set v2 : Fin 16 → K := fun i ↦ eval g0 (sub16Low0K0 P false i) / eval g0 (DβK0 P false)
            have hdiff : v1 = Function.update (Function.update (Function.update v2 10 (v1 10)) 11 (v1 11)) 12 (v1 12) := by
              funext t; by_cases h12 : t = 12
              · subst h12; simp
              · rw [Function.update_of_ne h12]; by_cases h11 : t = 11
                · subst h11; simp
                · rw [Function.update_of_ne h11]; by_cases h10 : t = 10
                  · subst h10; simp
                  · rw [Function.update_of_ne h10]; dsimp only [v1, v2]; congr 1
                    have hD := hbi.2.2.1
                    dsimp only [sub16Low0K0]; simp only [Bool.false_eq_true, ↓reduceIte]
                    split_ifs with h0' h1' h2' h3' h4' h5'
                    · rcases hidx_1516 with h' | h' <;> rw [h'] at hD ⊢ <;> simp [hD]
                    · rcases hidx_1516 with h' | h' <;> rw [h'] at hD ⊢ <;> simp [hD]
                    · rcases hidx_1516 with h' | h' <;> rw [h'] at hD ⊢ <;> simp [hD]
                    · simp
                    · rcases hidx_1516 with h' | h' <;> rw [h'] at hD ⊢
                      · simp [hD, Function.update_of_ne (show (⟨12 + (t.1 - 7), by omega⟩ : Fin 24) ≠ 15 by intro he; have := congrArg Fin.val he; simp at this; omega)]
                      · simp [hD, Function.update_of_ne (show (⟨12 + (t.1 - 7), by omega⟩ : Fin 24) ≠ 16 by intro he; have := congrArg Fin.val he; simp at this; omega)]
                    · exfalso; have : t.1 = 10 ∨ t.1 = 11 ∨ t.1 = 12 := by omega
                      rcases this with ht10 | ht11 | ht12
                      · exact h10 (Fin.ext ht10)
                      · exact h11 (Fin.ext ht11)
                      · exact h12 (Fin.ext ht12)
                    · exact hbi.2.2.2.1 _
            have hCk_eq : eval v1 Ck = eval v2 Ck := by
              rw [hdiff, hinv_1012 12 (Or.inr (Or.inr rfl)), hinv_1012 11 (Or.inr (Or.inl rfl)), hinv_1012 10 (Or.inl rfl)]
            rw [hCk_eq, sub_self, mul_zero]
        have hDβ_ne : DβK0 P false ≠ 0 := fun h0 ↦ hDβ_gd (by rw [h0, map_zero])
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hDβ_ne)
      have hev := congrArg (eval g') hpoly_inv
      rw [eval_aeval_eq] at hev
      have harg : (fun j : Fin 24 ↦ eval g' (if j = embLowK0 1 s then C c else X j)) =
          Function.update g' (embLowK0 1 s) c := funext fun j ↦ by by_cases hj : j = embLowK0 1 s <;> simp [hj]
      rwa [harg] at hev
    have hinv_p1 := eval_update_eq_of_mul_eq (embLowK0 1 s) hB_ne
      (show (DβK0 P false) ^ (2 * (pderiv (lagW3 0) (pderiv top4V P)).totalDegree) * Wlow0PolyK0 P false Ck * (βPolyK0 P false 1) ^ 2 * u1sK0 P false r_kill (q 4) =
          ((DβK0 P false) ^ Ck.totalDegree * (β0Low0PolyK0 P false) ^ 2 * v12sK0 P false r_kill (q 4)) * rename (embLowK0 1) Ck by linear_combination heq_full)
      (fun g' c ↦ by have hbi := hbase_inv g' c; simp only [map_mul, map_pow, hbi.2.2.1, hWlow_inv g' c, hbi.1 1, hbi.2.2.2.2.2.2.2.1])
      (fun g' c ↦ by have hbi := hbase_inv g' c; simp only [map_mul, map_pow, hbi.2.2.1, hbi.2.2.2.2.1, hbi.2.2.2.2.2.2.2.2])
    exact hCk_inv_of_poly1 s hinv_p1
  constructor
  · have hDβ_ne : DβK0 P false ≠ 0 := fun h0 ↦ hDβ_gd (by rw [h0, map_zero])
    have hDβ_sync_ne : aeval (subSyncK0 (K := K)) (DβK0 P false) ≠ 0 := fun h0 ↦ hDβ_gd (by
      have := congrArg (eval (gdK0 q)) h0; rw [map_zero, haeval_syncK0, hgd_syncK0] at this; exact this)
    obtain ⟨g1, hg1⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hDβ_ne hDβ_sync_ne) hWlow_ne)
    rw [map_mul, map_mul, haeval_syncK0] at hg1
    have hD1 : eval g1 (DβK0 P false) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hg1)
    have hDs : eval (gSyncK0 (gE0x2K0 g1)) (DβK0 P false) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hg1)
    have hW1 : eval g1 (Wlow0PolyK0 P false Ck) ≠ 0 := right_ne_zero_of_mul hg1
    intro h0; have hev := congrArg (eval g1) h0
    rw [map_zero, haeval_syncK0, hWlow0_ev _ hDs] at hev
    rw [hWlow0_ev _ hD1] at hW1; apply hW1
    have hβ1_ne (r : Fin 4) : eval (gE0x2K0 g1) (βPolyK0 P false r) ≠ 0 := by
      have hbi := k0_no_pert_base P false r_kill (q 4) (gE0x2K0 g1) g1 ⟨rfl, rfl, rfl⟩ (fun htr ↦ by cases htr)
        (fun s ↦ by dsimp only [gE0x2K0]; simp [show ¬ (8 ≤ 18 + s.1 ∧ 18 + s.1 < 12) by omega])
      rw [hbi.1 r]; dsimp only [DβK0] at hD1; rw [map_prod] at hD1
      exact Finset.prod_ne_zero_iff.mp hD1 r (Finset.mem_univ r)
    have hβs_ne (r : Fin 4) : eval (gSyncK0 (gE0x2K0 g1)) (βPolyK0 P false r) ≠ 0 := by
      dsimp only [DβK0] at hDs; rw [map_prod] at hDs
      exact Finset.prod_ne_zero_iff.mp hDs r (Finset.mem_univ r)
    have ht_same (r : Fin 4) : eval (gSyncK0 (gE0x2K0 g1)) (tNumK0 P false r) / eval (gSyncK0 (gE0x2K0 g1)) (DβK0 P false) =
        eval g1 (tNumK0 P false r) / eval g1 (DβK0 P false) := by
      have hbi := k0_no_pert_base P false r_kill (q 4) (gE0x2K0 g1) g1 ⟨rfl, rfl, rfl⟩ (fun htr ↦ by cases htr)
        (fun s ↦ by dsimp only [gE0x2K0]; simp [show ¬ (8 ≤ 18 + s.1 ∧ 18 + s.1 < 12) by omega])
      rw [← hbi.2.2.2.1 r, ← hbi.2.2.1, k0_ht_e0x2 hMA false hfact01 g1 hβ1_ne r]
      have hts := k0_ht_e0x2 hMA false hfact01 (gSyncK0 (gE0x2K0 g1)) (by rwa [hgs_e0K0]) r
      rw [hgs_e0K0] at hts; rw [hts]
      have hgW_s : gWK0 (gSyncK0 (gE0x2K0 g1)) = gWK0 (gE0x2K0 g1) ∘ syncW := gWK0_gSyncK0 (gE0x2K0 g1)
      rw [hgW_s]
      have hm1 := wSliceK0_m1_eq (gWK0 (gE0x2K0 g1) ∘ syncW)
      have hm2 := wSliceK0_m1_eq (gWK0 (gE0x2K0 g1))
      have hs0 := wSliceK0_syncW_zero (gWK0 (gE0x2K0 g1)) 0
      fin_cases r
      · exact congrFun hs0 1
      · exact hm1.2.1.trans ((congrFun hs0 1).trans hm2.2.1.symm)
      · exact hm1.2.2.1.trans ((congrFun hs0 2).trans hm2.2.2.1.symm)
      · exact hm1.2.2.2.trans ((congrFun hs0 3).trans hm2.2.2.2.symm)
    have hCk0 : eval (fun i ↦ eval (gSyncK0 (gE0x2K0 g1)) (sub16Low0K0 P false i) / eval (gSyncK0 (gE0x2K0 g1)) (DβK0 P false)) Ck = 0 :=
      (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hDs)
    have hu_eq : (fun i ↦ eval g1 (sub16Low0K0 P false i) / eval g1 (DβK0 P false)) =
        (fun i ↦ eval (gSyncK0 (gE0x2K0 g1)) (sub16Low0K0 P false i) / eval (gSyncK0 (gE0x2K0 g1)) (DβK0 P false)) := funext fun i ↦ by
      dsimp only [sub16Low0K0]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with h0' h1' h2' h3' h4' h5'
      · simp only [map_mul, eval_X, gSyncK0, gE0x2K0, show ¬ (18 ≤ (0 : Fin 24).1) by decide, show ¬ (8 ≤ (0 : Fin 24).1 ∧ (0 : Fin 24).1 < 12) by decide, ↓reduceIte, ↓reduceDIte]; field_simp [hD1, hDs]
      · simp only [map_mul, eval_X, gSyncK0, gE0x2K0, show ¬ (18 ≤ (1 : Fin 24).1) by decide, show ¬ (8 ≤ (1 : Fin 24).1 ∧ (1 : Fin 24).1 < 12) by decide, ↓reduceIte, ↓reduceDIte]; field_simp [hD1, hDs]
      · simp only [map_mul, eval_X, gSyncK0, gE0x2K0, show ¬ (18 ≤ (2 : Fin 24).1) by decide, show ¬ (8 ≤ (2 : Fin 24).1 ∧ (2 : Fin 24).1 < 12) by decide, ↓reduceIte, ↓reduceDIte]; field_simp [hD1, hDs]
      · simp
      · simp only [map_mul, eval_X, gSyncK0, gE0x2K0, show ¬ (18 ≤ 12 + (i.1 - 7)) by omega, show ¬ (8 ≤ 12 + (i.1 - 7) ∧ 12 + (i.1 - 7) < 12) by omega, ↓reduceIte, ↓reduceDIte]
        field_simp [hD1, hDs]
      · simp only [map_mul, eval_X, gSyncK0, gE0x2K0, show ¬ (18 ≤ 12 + (i.1 - 7)) by omega, show ¬ (8 ≤ 12 + (i.1 - 7) ∧ 12 + (i.1 - 7) < 12) by omega, ↓reduceIte, ↓reduceDIte]
        field_simp [hD1, hDs]
      · exact (ht_same _).symm
    rw [hu_eq, hCk0, mul_zero]
  · intro g' hβ'
    set gs := gSyncK0 (gE0x2K0 g')
    have hDs : eval gs (DβK0 P false) ≠ 0 := by dsimp only [DβK0]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ' r
    rw [hWlow0_ev gs hDs]; congr 1; rw [eval_rename]
    set v1 : Fin 16 → K := fun i ↦ eval gs (sub16Low0K0 P false i) / eval gs (DβK0 P false)
    set v2 : Fin 16 → K := gs ∘ embLowK0 1
    have hstep : v1 = Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update (Function.update v2
          3 (v1 3)) 4 (v1 4)) 5 (v1 5)) 6 (v1 6)) 8 (v1 8)) 9 (v1 9)) 10 (v1 10)) 11 (v1 11)) 12 (v1 12) := by
      have hupd (j : Fin 16) (h3 : j ≠ 3) (h4 : j ≠ 4) (h5 : j ≠ 5) (h6 : j ≠ 6)
          (h8 : j ≠ 8) (h9 : j ≠ 9) (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12) :
          Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update (Function.update (Function.update v2
              3 (v1 3)) 4 (v1 4)) 5 (v1 5)) 6 (v1 6)) 8 (v1 8)) 9 (v1 9)) 10 (v1 10)) 11 (v1 11)) 12 (v1 12) j = v2 j := by
        simp [h3, h4, h5, h6, h8, h9, h10, h11, h12]
      funext i; fin_cases i
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · simp
      · simp
      · simp
      · simp
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · simp
      · simp
      · simp
      · simp
      · simp
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact k0_w0_match hMA false hfact01 g' hβ' 0
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact k0_w0_match hMA false hfact01 g' hβ' 1
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact k0_w0_match hMA false hfact01 g' hβ' 2
    rw [hstep, hinv_1012 12 (Or.inr (Or.inr rfl)), hinv_1012 11 (Or.inr (Or.inl rfl)),
      hinv_1012 10 (Or.inl rfl), hinv_89 9 (Or.inr rfl), hinv_89 8 (Or.inl rfl),
      hCk_inv_36 6 ⟨by omega, by omega⟩, hCk_inv_36 5 ⟨by omega, by omega⟩,
      hCk_inv_36 4 ⟨by omega, by omega⟩, hCk_inv_36 3 ⟨by omega, by omega⟩]

set_option maxHeartbeats 600000 in
lemma k0_Q_branch2_stage2 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (r_kill : Fin 4)
    (hfact01 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 0 = 0 ∧ HA.degreeOf 1 = 0 ∧ HB.degreeOf 0 = 0 ∧ HB.degreeOf 1 = 0 ∧
        topA P x₀ x₁ x₂ = (X 0 - X 1) * HA ∧ topB P x₀ x₁ x₂ = (X 0 - X 1) * HB)
    (Ck : MvPolynomial (Fin 16) K)
    (q : Fin 5 → K)
    (hqA : diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 0 ≠ 0)
    (hβ_gd : ∀ r, eval (gdK0 q) (βPolyK0 P true r) = diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 0)
    (hDβ_gd : eval (gdK0 q) (DβK0 P true) ≠ 0)
    (hβ0Low0_gd : eval (gdK0 q) (β0Low0PolyK0 P true) ≠ 0)
    (hv12_gd_ne : eval (gdK0 q) (v12sK0 P true r_kill (q 4)) ≠ 0)
    (hWlow_ne : Wlow0PolyK0 P true Ck ≠ 0)
    (hbadE0 : badEPolyK0 P true r_kill Ck (q 4) = 0) :
    (aeval (subSyncK0 (K := K)) (Wlow0PolyK0 P true Ck) ≠ 0) ∧
    (∀ g' : Fin 24 → K, (∀ r, eval (gSyncK0 (gE0x2K0 g')) (βPolyK0 P true r) ≠ 0) →
      eval (gSyncK0 (gE0x2K0 g')) (Wlow0PolyK0 P true Ck) =
        (eval (gSyncK0 (gE0x2K0 g')) (DβK0 P true)) ^ Ck.totalDegree *
          eval (gSyncK0 (gE0x2K0 g')) (rename (embLowK0 1) Ck)) := by
  let Wlow0_e0 := aeval (subE0K0 (K := K)) (Wlow0PolyK0 P true Ck)
  let Ck1_e0 := aeval (subE0K0 (K := K)) (rename (embLowK0 1) Ck)
  let Dβ_e0 := aeval (subE0K0 (K := K)) (DβK0 P true)
  let β1_e0 := aeval (subE0K0 (K := K)) (βPolyK0 P true 1)
  let β0L_e0 := aeval (subE0K0 (K := K)) (β0Low0PolyK0 P true)
  let u1_e0 := aeval (subE0K0 (K := K)) (u1sK0 P true r_kill (q 4))
  let v12_e0 := aeval (subE0K0 (K := K)) (v12sK0 P true r_kill (q 4))
  have hWlow0_ev (g' : Fin 24 → K) (hD : eval g' (DβK0 P true) ≠ 0) :
      eval g' (Wlow0PolyK0 P true Ck) = (eval g' (DβK0 P true)) ^ Ck.totalDegree *
        eval (fun i : Fin 16 ↦ eval g' (sub16Low0K0 P true i) / eval g' (DβK0 P true)) Ck :=
    clearEvalMv_eval (sub16Low0K0 P true) (DβK0 P true) Ck g' hD
  have heq_e0 : Dβ_e0 ^ (2 * (pderiv (lagW3 0) (pderiv top4V P)).totalDegree) * Wlow0_e0 * β1_e0 ^ 2 * u1_e0 =
      Dβ_e0 ^ Ck.totalDegree * Ck1_e0 * β0L_e0 ^ 2 * v12_e0 := by
    have h0 := congrArg (aeval (subE0K0 (K := K))) hbadE0
    simp only [badEPolyK0, map_sub, map_mul, map_pow, map_zero] at h0; exact sub_eq_zero.mp h0
  have hB_e0_ne : Dβ_e0 ^ Ck.totalDegree * β0L_e0 ^ 2 * v12_e0 ≠ 0 := fun h0 ↦ by
    have hev := congrArg (eval (gdK0 q)) h0
    simp only [map_zero, map_mul, map_pow, Dβ_e0, β0L_e0, v12_e0, haeval_e0K0, hgd_e0K0] at hev
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hDβ_gd) (pow_ne_zero _ hβ0Low0_gd)) hv12_gd_ne hev
  have hCk1_e0_ne : Ck1_e0 ≠ 0 := by
    intro h0; apply hWlow_ne
    have hmul0 : DβK0 P true * Wlow0PolyK0 P true Ck = 0 := by
      apply mv_eq_of_eval_eq'; intro g0; rw [map_zero, map_mul]
      by_cases hD0 : eval g0 (DβK0 P true) = 0
      · rw [hD0, zero_mul]
      · rw [hWlow0_ev g0 hD0]
        set p0 : Fin 16 → K := fun i ↦ eval g0 (sub16Low0K0 P true i) / eval g0 (DβK0 P true)
        let g' : Fin 24 → K := fun j ↦ if hj : ∃ t : Fin 16, embLowK0 1 t = j then p0 hj.choose else 0
        have hp0_1012 : p0 10 = p0 2 ∧ p0 11 = p0 2 ∧ p0 12 = p0 2 := by
          refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [p0, sub16Low0K0]; simp [hD0])
        have hg'_comp : gE0x2K0 g' ∘ embLowK0 1 = p0 := funext fun t ↦ by
          have hex : ∃ t' : Fin 16, embLowK0 1 t' = embLowK0 1 t := ⟨t, rfl⟩
          dsimp only [Function.comp_apply, gE0x2K0]
          split_ifs with hr
          · have ht1012 : t = 10 ∨ t = 11 ∨ t = 12 := embLowK0_1_in_8_12 t hr
            have h2ex : ∃ t' : Fin 16, embLowK0 1 t' = 2 := ⟨2, by decide⟩
            simp only [g', dite_eq_left h2ex]
            have hc2 : h2ex.choose = 2 := embLowK0_injective 1 (h2ex.choose_spec.trans (by decide : (2 : Fin 24) = embLowK0 1 2))
            rw [hc2]; rcases ht1012 with rfl | rfl | rfl
            · exact hp0_1012.1.symm
            · exact hp0_1012.2.1.symm
            · exact hp0_1012.2.2.symm
          · simp only [g', dite_eq_left hex]; exact congrArg p0 (embLowK0_injective 1 hex.choose_spec)
        have hev0 := congrArg (eval g') h0
        rw [map_zero, haeval_e0K0, eval_rename, hg'_comp] at hev0; rw [hev0, mul_zero, mul_zero]
    have hDβ_ne : DβK0 P true ≠ 0 := fun h0 ↦ hDβ_gd (by rw [h0, map_zero])
    exact (mul_eq_zero.mp hmul0).resolve_left hDβ_ne
  have hRHS_ne : Dβ_e0 ^ Ck.totalDegree * Ck1_e0 * β0L_e0 ^ 2 * v12_e0 ≠ 0 := by
    have : Dβ_e0 ^ Ck.totalDegree * Ck1_e0 * β0L_e0 ^ 2 * v12_e0 = (Dβ_e0 ^ Ck.totalDegree * β0L_e0 ^ 2 * v12_e0) * Ck1_e0 := by ring
    rw [this]; exact mul_ne_zero hB_e0_ne hCk1_e0_ne
  have hWlow0_e0_ne : Wlow0_e0 ≠ 0 := fun h0 ↦ hRHS_ne (by rw [← heq_e0, h0]; ring)
  have hu1_e0_ne : u1_e0 ≠ 0 := fun h0 ↦ hRHS_ne (by rw [← heq_e0, h0]; ring)
  have hCk_e0_inv (s : Fin 16) (hs_ne : s ≠ 10 ∧ s ≠ 11 ∧ s ≠ 12 ∧ s ≠ 2)
      (hinv : ∀ (g' : Fin 24 → K) (c : K), eval (Function.update g' (embLowK0 1 s) c) Ck1_e0 = eval g' Ck1_e0) :
      ∀ (p : Fin 16 → K) (c : K), p 10 = p 2 → p 11 = p 2 → p 12 = p 2 →
        eval (Function.update p s c) Ck = eval p Ck := by
    intro p c h10 h11 h12
    let g' : Fin 24 → K := fun j ↦ if hj : ∃ t : Fin 16, embLowK0 1 t = j then p hj.choose else 0
    have hemb_not812 : ¬ (8 ≤ (embLowK0 1 s).1 ∧ (embLowK0 1 s).1 < 12) := embLowK0_1_not_8_12 s hs_ne
    have hemb_ne2 : embLowK0 1 s ≠ 2 := fun h2 ↦ hs_ne.2.2.2 (embLowK0_injective 1 (h2.trans (by decide : (2 : Fin 24) = embLowK0 1 2)))
    have hg_comp : gE0x2K0 g' ∘ embLowK0 1 = p := funext fun t ↦ by
      have hex : ∃ t' : Fin 16, embLowK0 1 t' = embLowK0 1 t := ⟨t, rfl⟩
      dsimp only [Function.comp_apply, gE0x2K0]; split_ifs with hr
      · have ht1012 : t = 10 ∨ t = 11 ∨ t = 12 := embLowK0_1_in_8_12 t hr
        have h2ex : ∃ t' : Fin 16, embLowK0 1 t' = 2 := ⟨2, by decide⟩
        simp only [g', dite_eq_left h2ex]
        have hc2 : h2ex.choose = 2 := embLowK0_injective 1 (h2ex.choose_spec.trans (by decide : (2 : Fin 24) = embLowK0 1 2))
        rw [hc2]; rcases ht1012 with rfl | rfl | rfl <;> simp [h10, h11, h12]
      · simp only [g', dite_eq_left hex]; exact congrArg p (embLowK0_injective 1 hex.choose_spec)
    have hupd_comp : gE0x2K0 (Function.update g' (embLowK0 1 s) c) ∘ embLowK0 1 = Function.update p s c := funext fun t ↦ by
      by_cases ht : t = s
      · subst ht; dsimp only [Function.comp_apply, gE0x2K0]; simp [hemb_not812]
      · rw [Function.update_of_ne ht]; dsimp only [Function.comp_apply, gE0x2K0]; split_ifs with hr
        · rw [Function.update_of_ne hemb_ne2.symm]
          have ht1012 : t = 10 ∨ t = 11 ∨ t = 12 := embLowK0_1_in_8_12 t hr
          have h2ex : ∃ t' : Fin 16, embLowK0 1 t' = 2 := ⟨2, by decide⟩
          simp only [g', dite_eq_left h2ex]
          have hc2 : h2ex.choose = 2 := embLowK0_injective 1 (h2ex.choose_spec.trans (by decide : (2 : Fin 24) = embLowK0 1 2))
          rw [hc2]; rcases ht1012 with rfl | rfl | rfl <;> simp [h10, h11, h12]
        · rw [Function.update_of_ne (fun he ↦ ht (embLowK0_injective 1 he))]
          have hex : ∃ t' : Fin 16, embLowK0 1 t' = embLowK0 1 t := ⟨t, rfl⟩
          simp only [g', dite_eq_left hex]; exact congrArg p (embLowK0_injective 1 hex.choose_spec)
    have h1 := hinv g' c
    dsimp only [Ck1_e0] at h1; rw [haeval_e0K0, haeval_e0K0, eval_rename, eval_rename, hupd_comp, hg_comp] at h1; exact h1
  have hinv_3_8_9 (s : Fin 16) (hs : s = 3 ∨ s = 8 ∨ s = 9) :
      ∀ (p : Fin 16 → K) (c : K), p 10 = p 2 → p 11 = p 2 → p 12 = p 2 →
        eval (Function.update p s c) Ck = eval p Ck := by
    have hidx : embLowK0 1 s = 3 ∨ embLowK0 1 s = 15 ∨ embLowK0 1 s = 16 := by
      rcases hs with rfl | rfl | rfl <;> decide
    have hbase_inv (g' : Fin 24 → K) (c : K) :=
      k0_no_pert_base P true r_kill (q 4) (gE0x2K0 (Function.update g' (embLowK0 1 s) c)) (gE0x2K0 g')
        ⟨by rcases hidx with h' | h' | h' <;> simp [h', gE0x2K0],
         by rcases hidx with h' | h' | h' <;> simp [h', gE0x2K0],
         by rcases hidx with h' | h' | h' <;> simp [h', gE0x2K0]⟩
        (fun _ j ↦ by rcases hidx with h' | h' | h' <;> simp [h', gE0x2K0, show 8 ≤ 8 + j.1 ∧ 8 + j.1 < 12 by omega])
        (fun j ↦ by
          rcases hidx with h' | h' | h' <;> rw [h'] <;>
          · simp only [gE0x2K0, show ¬ (8 ≤ 18 + j.1 ∧ 18 + j.1 < 12) by omega, ↓reduceIte]
            rw [Function.update_of_ne]; intro he; have := congrArg Fin.val he; dsimp at this; omega)
    have hWlow_inv (g' : Fin 24 → K) (c : K) :
        eval (Function.update g' (embLowK0 1 s) c) Wlow0_e0 = eval g' Wlow0_e0 := by
      dsimp only [Wlow0_e0]; rw [haeval_e0K0, haeval_e0K0]
      have hbi := hbase_inv g' c
      unfold Wlow0PolyK0 clearEvalMv; rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [map_mul, map_pow, eval_C, hbi.2.2.1]; congr 1
      rw [map_prod, map_prod]; refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [map_pow, map_pow]; congr 1; have hD := hbi.2.2.1; dsimp only [sub16Low0K0]; simp only [↓reduceIte]
      split_ifs with h0' h1' h2' h3' h4' h5'
      · rcases hidx with h' | h' | h' <;> rw [h'] at hD ⊢ <;> simp [hD, gE0x2K0]
      · rcases hidx with h' | h' | h' <;> rw [h'] at hD ⊢ <;> simp [hD, gE0x2K0]
      · rcases hidx with h' | h' | h' <;> rw [h'] at hD ⊢ <;> simp [hD, gE0x2K0]
      · rcases hidx with h' | h' | h' <;> rw [h'] at hD ⊢
        · simp [hD, gE0x2K0, show ¬ (8 ≤ 3 + (t.1 - 3 + 1) ∧ 3 + (t.1 - 3 + 1) < 12) by omega, Function.update_of_ne (show (⟨3 + (t.1 - 3 + 1), by omega⟩ : Fin 24) ≠ 3 by intro he; have := congrArg Fin.val he; change 3 + (t.1 - 3 + 1) = 3 at this; omega)]
        · simp [hD, gE0x2K0, show ¬ (8 ≤ 3 + (t.1 - 3 + 1) ∧ 3 + (t.1 - 3 + 1) < 12) by omega, Function.update_of_ne (show (⟨3 + (t.1 - 3 + 1), by omega⟩ : Fin 24) ≠ 15 by intro he; have := congrArg Fin.val he; change 3 + (t.1 - 3 + 1) = 15 at this; omega)]
        · simp [hD, gE0x2K0, show ¬ (8 ≤ 3 + (t.1 - 3 + 1) ∧ 3 + (t.1 - 3 + 1) < 12) by omega, Function.update_of_ne (show (⟨3 + (t.1 - 3 + 1), by omega⟩ : Fin 24) ≠ 16 by intro he; have := congrArg Fin.val he; change 3 + (t.1 - 3 + 1) = 16 at this; omega)]
      · rcases hidx with h' | h' | h' <;> rw [h'] at hD ⊢
        · simp [hD, gE0x2K0, Function.update_of_ne (show (⟨12 + (t.1 - 7), by omega⟩ : Fin 24) ≠ 3 by intro he; have := congrArg Fin.val he; change 12 + (t.1 - 7) = 3 at this; omega)]
        · simp [hD, gE0x2K0, Function.update_of_ne (show (⟨12 + (t.1 - 7), by omega⟩ : Fin 24) ≠ 15 by intro he; have := congrArg Fin.val he; change 12 + (t.1 - 7) = 15 at this; omega)]
        · simp [hD, gE0x2K0, Function.update_of_ne (show (⟨12 + (t.1 - 7), by omega⟩ : Fin 24) ≠ 16 by intro he; have := congrArg Fin.val he; change 12 + (t.1 - 7) = 16 at this; omega)]
      · rcases hidx with h' | h' | h' <;> rw [h'] at hD ⊢ <;> simp [hD, gE0x2K0]
      · exact hbi.2.2.2.1 _
    have hinv_p1 := eval_update_eq_of_mul_eq (embLowK0 1 s) hB_e0_ne
      (show Dβ_e0 ^ (2 * (pderiv (lagW3 0) (pderiv top4V P)).totalDegree) * Wlow0_e0 * β1_e0 ^ 2 * u1_e0 =
          (Dβ_e0 ^ Ck.totalDegree * β0L_e0 ^ 2 * v12_e0) * Ck1_e0 by linear_combination heq_e0)
      (fun g' c ↦ by have hbi := hbase_inv g' c; simp only [map_mul, map_pow, Dβ_e0, β1_e0, u1_e0, haeval_e0K0, hbi.2.2.1, hWlow_inv g' c, hbi.1 1, hbi.2.2.2.2.2.2.2.1])
      (fun g' c ↦ by have hbi := hbase_inv g' c; simp only [map_mul, map_pow, Dβ_e0, β0L_e0, v12_e0, haeval_e0K0, hbi.2.2.1, hbi.2.2.2.2.1, hbi.2.2.2.2.2.2.2.2])
    exact hCk_e0_inv s (by rcases hs with rfl | rfl | rfl <;> decide) hinv_p1
  have hinv_4 : ∀ (p : Fin 16 → K) (c : K), p 10 = p 2 → p 11 = p 2 → p 12 = p 2 →
      eval (Function.update p 4 c) Ck = eval p Ck := by
    have hA_ne : Dβ_e0 ^ (2 * (pderiv (lagW3 0) (pderiv top4V P)).totalDegree) * β1_e0 ^ 2 * u1_e0 ≠ 0 := by
      have hD_ne : Dβ_e0 ≠ 0 := fun h0 ↦ hDβ_gd (by have := congrArg (eval (gdK0 q)) h0; rw [map_zero, haeval_e0K0, hgd_e0K0] at this; exact this)
      have hβ1_ne : β1_e0 ≠ 0 := fun h0 ↦ hqA (by have := congrArg (eval (gdK0 q)) h0; rw [map_zero, haeval_e0K0, hgd_e0K0, hβ_gd 1] at this; exact this)
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hD_ne) (pow_ne_zero _ hβ1_ne)) hu1_e0_ne
    have hbase_inv5 (g' : Fin 24 → K) (c : K) :=
      k0_no_pert_base P true r_kill (q 4) (gE0x2K0 (Function.update g' 5 c)) (gE0x2K0 g')
        ⟨by simp [gE0x2K0], by simp [gE0x2K0], by simp [gE0x2K0]⟩
        (fun _ j ↦ by simp [gE0x2K0, show 8 ≤ 8 + j.1 ∧ 8 + j.1 < 12 by omega])
        (fun j ↦ by simp [gE0x2K0, show ¬ (8 ≤ 18 + j.1 ∧ 18 + j.1 < 12) by omega, Function.update_of_ne (show (⟨18 + j.1, by omega⟩ : Fin 24) ≠ 5 by intro he; have := congrArg Fin.val he; dsimp at this; omega)])
    have hCk1_inv5 (g' : Fin 24 → K) (c : K) : eval (Function.update g' 5 c) Ck1_e0 = eval g' Ck1_e0 := by
      dsimp only [Ck1_e0]; rw [haeval_e0K0, haeval_e0K0, eval_rename, eval_rename]
      congr 2; funext t; dsimp only [Function.comp_apply, gE0x2K0]
      have hne5 : embLowK0 1 t ≠ 5 := by revert t; decide
      split_ifs <;> simp [Function.update_of_ne hne5]
    have hWlow_inv5 := eval_update_eq_of_mul_eq (5 : Fin 24) hA_ne
      (show Dβ_e0 ^ Ck.totalDegree * Ck1_e0 * β0L_e0 ^ 2 * v12_e0 =
          (Dβ_e0 ^ (2 * (pderiv (lagW3 0) (pderiv top4V P)).totalDegree) * β1_e0 ^ 2 * u1_e0) * Wlow0_e0 by linear_combination -heq_e0)
      (fun g' c ↦ by have hbi := hbase_inv5 g' c; simp only [map_mul, map_pow, Dβ_e0, β0L_e0, v12_e0, haeval_e0K0, hbi.2.2.1, hCk1_inv5 g' c, hbi.2.2.2.2.1, hbi.2.2.2.2.2.2.2.2])
      (fun g' c ↦ by have hbi := hbase_inv5 g' c; simp only [map_mul, map_pow, Dβ_e0, β1_e0, u1_e0, haeval_e0K0, hbi.2.2.1, hbi.1 1, hbi.2.2.2.2.2.2.2.1])
    intro p c h10 h11 h12
    let subC2 : Fin 16 → MvPolynomial (Fin 16) K := fun i ↦ if i = 10 ∨ i = 11 ∨ i = 12 then X 2 else X i
    let Ck_e0 : MvPolynomial (Fin 16) K := aeval subC2 Ck
    let Ck_diff : MvPolynomial (Fin 17) K :=
      aeval (fun i : Fin 16 ↦ if i = 4 then X 16 else X ⟨i.1, by omega⟩) Ck_e0 -
      rename (fun i : Fin 16 ↦ ⟨i.1, by omega⟩) Ck_e0
    let eW (q17 : Fin 17 → K) : Fin 24 → K := fun i ↦
      if i.1 = 0 then q17 0 else if i.1 = 1 then q17 1 else if i.1 = 2 then q17 2
      else if i.1 = 4 then q17 3 else if i.1 = 5 then q17 4 else if i.1 = 6 then q17 5 else if i.1 = 7 then q17 6
      else if 8 ≤ i.1 ∧ i.1 < 12 then q17 2
      else if i.1 = 12 then q17 7 else if i.1 = 13 then q17 8 else if i.1 = 14 then q17 9
      else if i.1 = 18 then q17 13 else if i.1 = 19 then q17 14 else if i.1 = 20 then q17 15
      else if 18 ≤ i.1 then q17 13 else 0
    let subEW : Fin 24 → MvPolynomial (Fin 17) K := fun i ↦
      if i.1 = 0 then X 0 else if i.1 = 1 then X 1 else if i.1 = 2 then X 2
      else if i.1 = 4 then X 3 else if i.1 = 5 then X 4 else if i.1 = 6 then X 5 else if i.1 = 7 then X 6
      else if 8 ≤ i.1 ∧ i.1 < 12 then X 2
      else if i.1 = 12 then X 7 else if i.1 = 13 then X 8 else if i.1 = 14 then X 9
      else if i.1 = 18 then X 13 else if i.1 = 19 then X 14 else if i.1 = 20 then X 15
      else if 18 ≤ i.1 then X 13 else 0
    have hDβ17_ne : aeval subEW (DβK0 P true) ≠ 0 := by
      let qd17 : Fin 17 → K := fun i ↦
        if i.1 = 0 then q 0 else if i.1 = 1 then q 1 else if i.1 = 2 then q 2
        else if i.1 < 13 then 0 else q 3
      intro h0; have hev := congrArg (eval qd17) h0
      rw [map_zero, eval_aeval_eq] at hev
      have harg_gd' : (fun i ↦ eval qd17 (subEW i)) = gdK0 q := funext fun i ↦ by
        dsimp only [subEW, qd17, gdK0]; fin_cases i <;> simp
      rw [harg_gd'] at hev; exact hDβ_gd hev
    have hprod0 : aeval subEW (DβK0 P true) * Ck_diff = 0 := by
      apply mv_eq_of_eval_eq'; intro q17; rw [map_zero, map_mul]
      by_cases hD0 : eval q17 (aeval subEW (DβK0 P true)) = 0
      · rw [hD0, zero_mul]
      · have heW_eq : (fun i ↦ eval q17 (subEW i)) = eW q17 := funext fun i ↦ by
          dsimp only [subEW, eW]; fin_cases i <;> simp
        rw [eval_aeval_eq, heW_eq] at hD0
        have hge0 : gE0x2K0 (eW q17) = eW q17 := funext fun i ↦ by
          dsimp only [gE0x2K0, eW]; fin_cases i <;> simp
        have hβ17 (r : Fin 4) : eval (gE0x2K0 (eW q17)) (βPolyK0 P true r) ≠ 0 := by
          rw [hge0]; dsimp only [DβK0] at hD0; rw [map_prod] at hD0
          exact Finset.prod_ne_zero_iff.mp hD0 r (Finset.mem_univ r)
        have hinv5 := hWlow_inv5 (eW q17) (q17 16)
        dsimp only [Wlow0_e0] at hinv5; rw [haeval_e0K0, haeval_e0K0] at hinv5
        have hbi5 := hbase_inv5 (eW q17) (q17 16)
        have hD1 : eval (gE0x2K0 (Function.update (eW q17) 5 (q17 16))) (DβK0 P true) ≠ 0 := by rw [hbi5.2.2.1, hge0]; exact hD0
        rw [hWlow0_ev _ hD1, hWlow0_ev _ (by rwa [hge0]), hbi5.2.2.1] at hinv5
        have hCk_eq := (mul_left_cancel₀ (pow_ne_zero Ck.totalDegree (by rwa [hge0]))) hinv5
        have hidx1 : (lagW2Idx (Fin.tail (Fin.insertNth (α := fun _ ↦ Bool) 1 false (lagW3 1)))).1 = 0 := by decide
        have hidx2 : (lagW2Idx (Fin.tail (Fin.insertNth (α := fun _ ↦ Bool) 1 false (lagW3 2)))).1 = 1 := by decide
        have hidx3 : (lagW2Idx (Fin.tail (Fin.insertNth (α := fun _ ↦ Bool) 1 false (lagW3 3)))).1 = 2 := by decide
        have ht_eW (r : Fin 4) : eval (eW q17) (tNumK0 P true r) / eval (eW q17) (DβK0 P true) =
            match r with | 0 => q17 13 | 1 => q17 13 | 2 => q17 14 | 3 => q17 15 := by
          have h1 := k0_ht_e0x2 hMA true hfact01 (eW q17) hβ17 r; rw [hge0] at h1; rw [h1]
          have hm := wSliceK0_m1_eq (gWK0 (eW q17))
          have hw_vals : wSliceK0 (gWK0 (eW q17)) 0 0 1 = q17 13 ∧ wSliceK0 (gWK0 (eW q17)) 0 0 2 = q17 14 ∧ wSliceK0 (gWK0 (eW q17)) 0 0 3 = q17 15 := by
            refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [wSliceK0, gWK0]; simp [hidx1, hidx2, hidx3, eW])
          fin_cases r
          · exact hw_vals.1
          · exact hm.2.1.trans hw_vals.1
          · exact hm.2.2.1.trans hw_vals.2.1
          · exact hm.2.2.2.trans hw_vals.2.2
        have hv_eq2 : (fun i ↦ eval (gE0x2K0 (eW q17)) (sub16Low0K0 P true i) / eval (gE0x2K0 (eW q17)) (DβK0 P true)) =
            fun i ↦ eval (fun j : Fin 16 ↦ q17 ⟨j.1, by omega⟩) (subC2 i) := funext fun i ↦ by
          rw [hge0]; fin_cases i
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simpa using ht_eW 1
          · dsimp only [sub16Low0K0, subC2]; simpa using ht_eW 2
          · dsimp only [sub16Low0K0, subC2]; simpa using ht_eW 3
        have hv_eq1 : (fun i ↦ eval (gE0x2K0 (Function.update (eW q17) 5 (q17 16))) (sub16Low0K0 P true i) / eval (gE0x2K0 (eW q17)) (DβK0 P true)) =
            fun i ↦ eval (Function.update (fun j : Fin 16 ↦ q17 ⟨j.1, by omega⟩) 4 (q17 16)) (subC2 i) := funext fun i ↦ by
          have hupd_e0 : gE0x2K0 (Function.update (eW q17) 5 (q17 16)) = Function.update (eW q17) 5 (q17 16) := funext fun j ↦ by
            dsimp only [gE0x2K0, eW]; fin_cases j <;> simp
          have hD5 : eval (Function.update (eW q17) 5 (q17 16)) (DβK0 P true) = eval (eW q17) (DβK0 P true) := by
            have := hbi5.2.2.1; rwa [hupd_e0, hge0] at this
          rw [hupd_e0, hge0]; fin_cases i
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]; rfl
          · dsimp only [sub16Low0K0, subC2]; simp [hD5, hD0]; rfl
          · have hti := hbi5.2.2.2.1 1; rw [hupd_e0, hge0] at hti
            dsimp only [sub16Low0K0, subC2]; simp only [show ¬ (13 : ℕ) = 0 by omega, show ¬ (13 : ℕ) = 1 by omega, show ¬ (13 : ℕ) = 2 by omega, show ¬ (13 : ℕ) < 7 by omega, show ¬ (13 : ℕ) < 10 by omega, show ¬ (13 : ℕ) < 13 by omega, ↓reduceIte, ↓reduceDIte]
            rw [show (⟨13 - 12, by omega⟩ : Fin 4) = 1 from rfl, hti]; simpa using ht_eW 1
          · have hti := hbi5.2.2.2.1 2; rw [hupd_e0, hge0] at hti
            dsimp only [sub16Low0K0, subC2]; simp only [show ¬ (14 : ℕ) = 0 by omega, show ¬ (14 : ℕ) = 1 by omega, show ¬ (14 : ℕ) = 2 by omega, show ¬ (14 : ℕ) < 7 by omega, show ¬ (14 : ℕ) < 10 by omega, show ¬ (14 : ℕ) < 13 by omega, ↓reduceIte, ↓reduceDIte]
            rw [show (⟨14 - 12, by omega⟩ : Fin 4) = 2 from rfl, hti]; simpa using ht_eW 2
          · have hti := hbi5.2.2.2.1 3; rw [hupd_e0, hge0] at hti
            dsimp only [sub16Low0K0, subC2]; simp only [show ¬ (15 : ℕ) = 0 by omega, show ¬ (15 : ℕ) = 1 by omega, show ¬ (15 : ℕ) = 2 by omega, show ¬ (15 : ℕ) < 7 by omega, show ¬ (15 : ℕ) < 10 by omega, show ¬ (15 : ℕ) < 13 by omega, ↓reduceIte, ↓reduceDIte]
            rw [show (⟨15 - 12, by omega⟩ : Fin 4) = 3 from rfl, hti]; simpa using ht_eW 3
        rw [hv_eq1, hv_eq2] at hCk_eq
        dsimp only [Ck_diff]; rw [map_sub, eval_aeval_eq, eval_rename]
        dsimp only [Ck_e0]; rw [eval_aeval_eq, eval_aeval_eq]
        have harg1 : (fun i : Fin 16 ↦ eval q17 (if i = 4 then X 16 else X ⟨i.1, by omega⟩)) =
            Function.update (fun j : Fin 16 ↦ q17 ⟨j.1, by omega⟩) 4 (q17 16) := funext fun i ↦ by
          by_cases hi : i = 4 <;> simp [hi]
        have harg2 : (q17 ∘ fun i : Fin 16 ↦ (⟨i.1, by omega⟩ : Fin 17)) = (fun j : Fin 16 ↦ q17 ⟨j.1, by omega⟩) := rfl
        rw [harg1, harg2, hCk_eq, eval_aeval_eq, sub_self, mul_zero]
    have hCk_diff0 : Ck_diff = 0 := (mul_eq_zero.mp hprod0).resolve_left hDβ17_ne
    let q17 : Fin 17 → K := fun j ↦ if h : j.1 < 16 then p ⟨j.1, h⟩ else c
    have hev := congrArg (eval q17) hCk_diff0
    rw [map_zero] at hev; dsimp only [Ck_diff] at hev; rw [map_sub, eval_aeval_eq, eval_rename] at hev
    dsimp only [Ck_e0] at hev; rw [eval_aeval_eq, eval_aeval_eq] at hev
    have hp1 : (fun i ↦ eval (fun j ↦ eval q17 (if j = 4 then X 16 else X ⟨j.1, by omega⟩)) (subC2 i)) =
        Function.update p 4 c := funext fun i ↦ by
      dsimp only [subC2, q17]; split_ifs with h1012
      · rcases h1012 with rfl | rfl | rfl <;> simp [h10, h11, h12]
      · by_cases hi : i = 4 <;> simp [hi, i.isLt]
    have hp2 : (fun i ↦ eval (q17 ∘ fun j : Fin 16 ↦ ⟨j.1, by omega⟩) (subC2 i)) = p := funext fun i ↦ by
      dsimp only [subC2, q17]; split_ifs with h1012
      · rcases h1012 with rfl | rfl | rfl <;> simp [h10, h11, h12]
      · simp [i.isLt]
    rw [hp1, hp2] at hev; exact sub_eq_zero.mp hev
  constructor
  · have hDβ_e0_ne : Dβ_e0 ≠ 0 := fun h0 ↦ hDβ_gd (by have := congrArg (eval (gdK0 q)) h0; rw [map_zero, haeval_e0K0, hgd_e0K0] at this; exact this)
    have hDβ_sync_ne : aeval (subSyncK0 (K := K)) (DβK0 P true) ≠ 0 := fun h0 ↦ hDβ_gd (by have := congrArg (eval (gdK0 q)) h0; rw [map_zero, haeval_syncK0, hgd_syncK0] at this; exact this)
    obtain ⟨g1, hg1⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hDβ_e0_ne hDβ_sync_ne) hWlow0_e0_ne)
    rw [map_mul, map_mul, haeval_e0K0, haeval_syncK0, haeval_e0K0] at hg1
    have hD1 : eval (gE0x2K0 g1) (DβK0 P true) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hg1)
    have hDs : eval (gSyncK0 (gE0x2K0 g1)) (DβK0 P true) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hg1)
    have hW1 : eval (gE0x2K0 g1) (Wlow0PolyK0 P true Ck) ≠ 0 := right_ne_zero_of_mul hg1
    intro h0; have hev := congrArg (eval g1) h0
    rw [map_zero, haeval_syncK0, hWlow0_ev _ hDs] at hev
    rw [hWlow0_ev _ hD1] at hW1; apply hW1
    have hβ1_ne (r : Fin 4) : eval (gE0x2K0 g1) (βPolyK0 P true r) ≠ 0 := by
      dsimp only [DβK0] at hD1; rw [map_prod] at hD1; exact Finset.prod_ne_zero_iff.mp hD1 r (Finset.mem_univ r)
    have ht_same (r : Fin 4) : eval (gSyncK0 (gE0x2K0 g1)) (tNumK0 P true r) / eval (gSyncK0 (gE0x2K0 g1)) (DβK0 P true) =
        eval (gE0x2K0 g1) (tNumK0 P true r) / eval (gE0x2K0 g1) (DβK0 P true) := by
      rw [k0_ht_e0x2 hMA true hfact01 g1 hβ1_ne r]
      have hβs_ne (s : Fin 4) : eval (gSyncK0 (gE0x2K0 g1)) (βPolyK0 P true s) ≠ 0 := by
        dsimp only [DβK0] at hDs; rw [map_prod] at hDs; exact Finset.prod_ne_zero_iff.mp hDs s (Finset.mem_univ s)
      have hts := k0_ht_e0x2 hMA true hfact01 (gSyncK0 (gE0x2K0 g1)) (by rwa [hgs_e0K0]) r
      rw [hgs_e0K0] at hts; rw [hts]
      have hgW_s : gWK0 (gSyncK0 (gE0x2K0 g1)) = gWK0 (gE0x2K0 g1) ∘ syncW := gWK0_gSyncK0 (gE0x2K0 g1)
      rw [hgW_s]
      have hm1 := wSliceK0_m1_eq (gWK0 (gE0x2K0 g1) ∘ syncW)
      have hm2 := wSliceK0_m1_eq (gWK0 (gE0x2K0 g1))
      have hs0 := wSliceK0_syncW_zero (gWK0 (gE0x2K0 g1)) 0
      fin_cases r
      · exact congrFun hs0 1
      · exact hm1.2.1.trans ((congrFun hs0 1).trans hm2.2.1.symm)
      · exact hm1.2.2.1.trans ((congrFun hs0 2).trans hm2.2.2.1.symm)
      · exact hm1.2.2.2.trans ((congrFun hs0 3).trans hm2.2.2.2.symm)
    have hCk0 : eval (fun i ↦ eval (gSyncK0 (gE0x2K0 g1)) (sub16Low0K0 P true i) / eval (gSyncK0 (gE0x2K0 g1)) (DβK0 P true)) Ck = 0 :=
      (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hDs)
    have hu_eq : (fun i ↦ eval (gE0x2K0 g1) (sub16Low0K0 P true i) / eval (gE0x2K0 g1) (DβK0 P true)) =
        (fun i ↦ eval (gSyncK0 (gE0x2K0 g1)) (sub16Low0K0 P true i) / eval (gSyncK0 (gE0x2K0 g1)) (DβK0 P true)) := funext fun i ↦ by
      dsimp only [sub16Low0K0]; simp only [↓reduceIte]
      split_ifs with h0' h1' h2' h3' h4' h5'
      · simp only [map_mul, eval_X, gSyncK0, show ¬ (18 ≤ (0 : Fin 24).1) by decide, ↓reduceDIte]; field_simp [hD1, hDs]
      · simp only [map_mul, eval_X, gSyncK0, show ¬ (18 ≤ (1 : Fin 24).1) by decide, ↓reduceDIte]; field_simp [hD1, hDs]
      · simp only [map_mul, eval_X, gSyncK0, show ¬ (18 ≤ (2 : Fin 24).1) by decide, ↓reduceDIte]; field_simp [hD1, hDs]
      · simp only [map_mul, eval_X, gSyncK0, show ¬ (18 ≤ 3 + (i.1 - 3 + 1)) by omega, ↓reduceDIte]; field_simp [hD1, hDs]
      · simp only [map_mul, eval_X, gSyncK0, show ¬ (18 ≤ 12 + (i.1 - 7)) by omega, ↓reduceDIte]; field_simp [hD1, hDs]
      · simp only [map_mul, eval_X, gSyncK0, show ¬ (18 ≤ (2 : Fin 24).1) by decide, ↓reduceDIte]; field_simp [hD1, hDs]
      · exact (ht_same _).symm
    rw [hu_eq, hCk0, mul_zero]
  · intro g' hβ'
    set gs := gSyncK0 (gE0x2K0 g')
    have hDs : eval gs (DβK0 P true) ≠ 0 := by dsimp only [DβK0]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ' r
    rw [hWlow0_ev gs hDs]; congr 1; rw [eval_rename]
    set v1 : Fin 16 → K := fun i ↦ eval gs (sub16Low0K0 P true i) / eval gs (DβK0 P true)
    set v2 : Fin 16 → K := gs ∘ embLowK0 1
    have hv2_1012 : v2 10 = v2 2 ∧ v2 11 = v2 2 ∧ v2 12 = v2 2 := by
      refine ⟨?_, ?_, ?_⟩
      · have he : embLowK0 1 10 = 11 := by decide
        dsimp only [v2]; rw [Function.comp_apply, he, Function.comp_apply, show embLowK0 1 2 = 2 by decide]
        dsimp only [gs, gSyncK0, gE0x2K0]; simp
      · have he : embLowK0 1 11 = 10 := by decide
        dsimp only [v2]; rw [Function.comp_apply, he, Function.comp_apply, show embLowK0 1 2 = 2 by decide]
        dsimp only [gs, gSyncK0, gE0x2K0]; simp
      · have he : embLowK0 1 12 = 8 := by decide
        dsimp only [v2]; rw [Function.comp_apply, he, Function.comp_apply, show embLowK0 1 2 = 2 by decide]
        dsimp only [gs, gSyncK0, gE0x2K0]; simp
    have hstep : v1 = Function.update (Function.update (Function.update (Function.update v2
        3 (v1 3)) 4 (v1 4)) 8 (v1 8)) 9 (v1 9) := by
      have hupd (j : Fin 16) (h3 : j ≠ 3) (h4 : j ≠ 4) (h8 : j ≠ 8) (h9 : j ≠ 9) :
          Function.update (Function.update (Function.update (Function.update v2
            3 (v1 3)) 4 (v1 4)) 8 (v1 8)) 9 (v1 9) j = v2 j := by
        simp [h3, h4, h8, h9]
      funext i; fin_cases i
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide)]; dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide)]; dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide)]; dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · simp
      · simp
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide)]; dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide)]; dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide)]; dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · simp
      · simp
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide), show v2 ⟨10, by omega⟩ = v2 2 from hv2_1012.1]
        dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide), show v2 ⟨11, by omega⟩ = v2 2 from hv2_1012.2.1]
        dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide), show v2 ⟨12, by omega⟩ = v2 2 from hv2_1012.2.2]
        dsimp only [v1, v2, sub16Low0K0]; simp [hDs]; rfl
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide)]; exact k0_w0_match hMA true hfact01 g' hβ' 0
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide)]; exact k0_w0_match hMA true hfact01 g' hβ' 1
      · rw [hupd _ (by decide) (by decide) (by decide) (by decide)]; exact k0_w0_match hMA true hfact01 g' hβ' 2
    rw [hstep,
      hinv_3_8_9 9 (Or.inr (Or.inr rfl)) _ _ (by simp [hv2_1012.1]) (by simp [hv2_1012.2.1]) (by simp [hv2_1012.2.2]),
      hinv_3_8_9 8 (Or.inr (Or.inl rfl)) _ _ (by simp [hv2_1012.1]) (by simp [hv2_1012.2.1]) (by simp [hv2_1012.2.2]),
      hinv_4 _ _ (by simp [hv2_1012.1]) (by simp [hv2_1012.2.1]) (by simp [hv2_1012.2.2]),
      hinv_3_8_9 3 (Or.inl rfl) _ _ hv2_1012.1 hv2_1012.2.1 hv2_1012.2.2]

lemma k0_Q_branch2_ne [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0) (r_kill : Fin 4)
    (hlower0_indep :
      (∃ (x₀ x₁ x₂ : K) (w : Fin 6 → K),
        (∀ r : Fin 4, eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂)) ≠ 0) ∧
        eval (fun r ↦ -eval (wSliceK0 w r 0) (topA P x₀ x₁ x₂) /
            eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂))) (topA P x₀ x₁ x₂) ≠ 0) ∨
      (r_kill ≠ 0 ∧ r_kill ≠ 1 ∧
        ∀ x₀ x₁ x₂ : K,
          ∃ HA HB : MvPolynomial (Fin 4) K,
            HA.degreeOf 0 = 0 ∧ HA.degreeOf 1 = 0 ∧
            HB.degreeOf 0 = 0 ∧ HB.degreeOf 1 = 0 ∧
            topA P x₀ x₁ x₂ = (X 0 - X 1) * HA ∧
            topB P x₀ x₁ x₂ = (X 0 - X 1) * HB))
    (isStage2 : Bool) (Ck : MvPolynomial (Fin 16) K)
    (hCk_inv_36 : isStage2 = false → ∀ (s : Fin 16), 3 ≤ s.1 ∧ s.1 < 7 →
      ∀ (p : Fin 16 → K) (c : K), eval (Function.update p s c) Ck = eval p Ck)
    (q : Fin 5 → K)
    (hqA : diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 0 ≠ 0)
    (hqB : diagTaylor1Vec (q 4) (topA P (q 1) (q 2) (q 3)) 0 ≠ 0) :
    QBranch2K0 P isStage2 r_kill Ck (q 4) ≠ 0 := by
  classical
  have hMA := h.multiAffine
  set A := pderiv top4V P
  have hbase_eq_lin := k0_base_eq_lin (K := K) isStage2
  have hβPoly_ev := k0_βPoly_ev P isStage2
  have hαPoly_ev := k0_αPoly_ev P isStage2
  have hβ0Low0_ev := k0_β0Low0_ev P isStage2
  have hupSubB2_ev := k0_upSubB2_ev P isStage2 r_kill
  obtain ⟨hβ_gd, ht_gd, hDβ_gd, hβ0Low0_gd⟩ := k0_gd_props hMA hL isStage2 q hqA
  dsimp only [QBranch2K0]; split_ifs with hcond hv1
  · exact hv1
  · obtain ⟨hA0_z, hWlow_ne⟩ := hcond
    have hB2 : r_kill ≠ 0 ∧ r_kill ≠ 1 ∧ ∀ x₀ x₁ x₂ : K,
        ∃ HA HB : MvPolynomial (Fin 4) K,
          HA.degreeOf 0 = 0 ∧ HA.degreeOf 1 = 0 ∧ HB.degreeOf 0 = 0 ∧ HB.degreeOf 1 = 0 ∧
          topA P x₀ x₁ x₂ = (X 0 - X 1) * HA ∧ topB P x₀ x₁ x₂ = (X 0 - X 1) * HB := by
      rcases hlower0_indep with ⟨x₀, x₁, x₂, w, hβw, hAw⟩ | hB2
      · exfalso
        let gw : Fin 24 → K := fun i ↦
          if i.1 = 0 then x₀ else if i.1 = 1 then x₁ else if i.1 = 2 then x₂
          else if i.1 < 8 then 0 else if i.1 < 12 then x₂ else if i.1 < 18 then 0 else w ⟨i.1 - 18, by omega⟩
        have hβ_gw (r : Fin 4) : eval gw (βPolyK0 P isStage2 r) = eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂)) := by
          rw [hβPoly_ev]
          have hden1 : (SmoothRat.evalMv (baseLowerSRK0 (gX₀K0 gw) (gX₁K0 gw) (gX₂K0 gw) (gDvK0 isStage2 gw) (gE0K0 isStage2 gw) (gDe0K0 isStage2 gw) (gDeK0 gw) (gWK0 gw) r)
              (pderiv (lagW3 0) A)).den = 1 := by
            rw [show baseLowerSRK0 (gX₀K0 gw) (gX₁K0 gw) (gX₂K0 gw) (gDvK0 isStage2 gw) (gE0K0 isStage2 gw) (gDe0K0 isStage2 gw) (gDeK0 gw) (gWK0 gw) r =
                fun v ↦ SmoothRat.lin (eval (gw ∘ embLowK0 r) (aLK0 isStage2 v)) (eval (gw ∘ embLowK0 r) (bLK0 isStage2 v)) from funext (hbase_eq_lin gw r)]
            simp [SmoothRat.evalMv, SmoothRat.lin]
          have hv0 := evalMv_num_eval0_of_den1 (baseLowerSRK0 (gX₀K0 gw) (gX₁K0 gw) (gX₂K0 gw) (gDvK0 isStage2 gw) (gE0K0 isStage2 gw) (gDe0K0 isStage2 gw) (gDeK0 gw) (gWK0 gw) r)
            (pderiv (lagW3 0) A) hden1
          rw [hv0]
          have hgE0 : gE0K0 isStage2 gw = fun _ ↦ x₂ := funext fun j ↦ by
            dsimp only [gE0K0, gw]; cases isStage2 <;> simp [show 8 + j.1 ≠ 0 ∧ 8 + j.1 ≠ 1 ∧ 8 + j.1 ≠ 2 ∧ ¬ 8 + j.1 < 8 ∧ 8 + j.1 < 12 by omega]
          have hgW : gWK0 gw = w := funext fun s ↦ by
            dsimp only [gWK0, gw]; simp [show 18 + s.1 ≠ 0 ∧ 18 + s.1 ≠ 1 ∧ 18 + s.1 ≠ 2 ∧ ¬ 18 + s.1 < 8 ∧ ¬ 18 + s.1 < 12 ∧ ¬ 18 + s.1 < 18 by omega]
          rw [show gX₀K0 gw = x₀ from rfl, show gX₁K0 gw = x₁ from rfl, show gX₂K0 gw = x₂ from rfl, hgE0, hgW,
              baseLowerSRK0_val0_stage1]
          exact eval_topProfile_pderiv_lagW3_topA hMA x₀ x₁ x₂ (wSliceK0 w r 0) 0
        have hα_gw (r : Fin 4) : eval gw (αPolyK0 P isStage2 r) = eval (wSliceK0 w r 0) (topA P x₀ x₁ x₂) := by
          rw [hαPoly_ev, SmoothRat.evalMv_val0, eval_topA]
          have hgE0 : gE0K0 isStage2 gw = fun _ ↦ x₂ := funext fun j ↦ by
            dsimp only [gE0K0, gw]; cases isStage2 <;> simp [show 8 + j.1 ≠ 0 ∧ 8 + j.1 ≠ 1 ∧ 8 + j.1 ≠ 2 ∧ ¬ 8 + j.1 < 8 ∧ 8 + j.1 < 12 by omega]
          have hgW : gWK0 gw = w := funext fun s ↦ by
            dsimp only [gWK0, gw]; simp [show 18 + s.1 ≠ 0 ∧ 18 + s.1 ≠ 1 ∧ 18 + s.1 ≠ 2 ∧ ¬ 18 + s.1 < 8 ∧ ¬ 18 + s.1 < 12 ∧ ¬ 18 + s.1 < 18 by omega]
          congr 2; funext v; by_cases hv : v = lagW3 0
          · subst hv; simp [SmoothRat.val0_const, topProfile, wSliceK0, show Cube.weight (lagW3 0) = 3 by decide, lagW3Idx_lagW3]
          · rw [Function.update_of_ne hv, show gX₀K0 gw = x₀ from rfl, show gX₁K0 gw = x₁ from rfl, show gX₂K0 gw = x₂ from rfl, hgE0, hgW]
            exact congrFun (baseLowerSRK0_val0_stage1 x₀ x₁ x₂ (gDvK0 isStage2 gw) (gDe0K0 isStage2 gw) (gDeK0 gw) w r) v
        have hDβ_gw : eval gw (DβK0 P isStage2) ≠ 0 := by
          dsimp only [DβK0]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ by rw [hβ_gw r]; exact hβw r
        have hev := congrArg (eval gw) hA0_z
        rw [map_zero] at hev; dsimp only [A0Low0PolyRawK0] at hev
        rw [clearEvalMv_eval _ _ _ _ hDβ_gw] at hev
        have harg : (fun v ↦ eval gw (if Cube.weight v = 0 then X 0 * DβK0 P isStage2 else if Cube.weight v = 1 then X 1 * DβK0 P isStage2
            else if Cube.weight v = 2 then X 2 * DβK0 P isStage2 else if Cube.weight v = 3 then tNumK0 P isStage2 (lagW3Idx v) else 0) / eval gw (DβK0 P isStage2)) =
            topProfile x₀ x₁ x₂ (fun r ↦ -eval (wSliceK0 w r 0) (topA P x₀ x₁ x₂) / eval (wSliceK0 w r 0) (pderiv 0 (topA P x₀ x₁ x₂))) 0 := by
          funext v; unfold topProfile
          split_ifs with h0' h1' h2' h3'
          · simp only [map_mul, eval_X, show gw 0 = x₀ from rfl]; field_simp [hDβ_gw]
          · simp only [map_mul, eval_X, show gw 1 = x₁ from rfl]; field_simp [hDβ_gw]
          · simp only [map_mul, eval_X, show gw 2 = x₂ from rfl]; field_simp [hDβ_gw]
          · set r := lagW3Idx v; dsimp only [tNumK0, DβK0]; simp only [map_mul, map_neg, map_prod]
            rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval gw (βPolyK0 P isStage2 s)) (Finset.mem_univ r)]
            have hpr : (∏ s ∈ Finset.univ.erase r, eval gw (βPolyK0 P isStage2 s)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun s _ ↦ by rw [hβ_gw s]; exact hβw s
            rw [show -eval gw (αPolyK0 P isStage2 r) * (∏ s ∈ Finset.univ.erase r, eval gw (βPolyK0 P isStage2 s)) /
                (eval gw (βPolyK0 P isStage2 r) * ∏ s ∈ Finset.univ.erase r, eval gw (βPolyK0 P isStage2 s)) =
                -eval gw (αPolyK0 P isStage2 r) / eval gw (βPolyK0 P isStage2 r) by field_simp [show eval gw (βPolyK0 P isStage2 r) ≠ 0 by rw [hβ_gw r]; exact hβw r, hpr],
              hα_gw r, hβ_gw r]
          · simp
        rw [harg, ← eval_topA] at hev
        exact hAw ((mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hDβ_gw))
      · exact hB2
    obtain ⟨_, _, hfact01⟩ := hB2
    have hDall_gd : eval (gdK0 q) (DallK0 P isStage2) ≠ 0 := by
      dsimp only [DallK0, β0Low0sK0]; rw [map_mul, map_mul, map_pow]
      exact mul_ne_zero hDβ_gd (mul_ne_zero (pow_ne_zero _ hDβ_gd) hβ0Low0_gd)
    have hup_base_gd (v : Vertex 4) (hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4) :
        eval (gdK0 q) (upSubBaseK0 P isStage2 r_kill (fun _ ↦ 0) v) / eval (gdK0 q) (DβK0 P isStage2) =
          topProfile (q 1) (q 2) (q 3) (fun _ ↦ 0) 0 v := by
      unfold upSubBaseK0 topProfile
      have hwt_t : Cube.weight (Fin.insertNth r_kill.succ true v) = Cube.weight v + 1 :=
        weight_insertNth_true_eq' r_kill.succ v
      by_cases h0' : Cube.weight v = 0
      · rw [dite_eq_left hv, ite_eq_left h0']; dsimp only; rw [hwt_t, h0']
        simp only [zero_add, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, map_mul, eval_X, show gdK0 q 1 = q 1 from rfl]
        field_simp [hDβ_gd]
      · by_cases h1' : Cube.weight v = 1
        · rw [dite_eq_left hv, ite_eq_right h0', ite_eq_left h1']; dsimp only; rw [hwt_t, h1']
          simp only [show 1 + 1 ≠ 0 by omega, show 1 + 1 ≠ 1 by omega, ↓reduceIte]
          split_ifs with hb hs
          · simp only [map_mul, eval_X]
            have he0_g : gdK0 q ⟨8 + (e0Idx5 ⟨Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v, hv⟩).1, by omega⟩ = q 2 := by
              dsimp only [gdK0]; split_ifs <;> first | rfl | omega
            rw [he0_g]; field_simp [hDβ_gd]
          · simp only [map_mul, eval_X, show gdK0 q 2 = q 2 from rfl]; field_simp [hDβ_gd]
          · simp only [map_mul, eval_X, show gdK0 q 2 = q 2 from rfl]; field_simp [hDβ_gd]
        · have h2' : Cube.weight v = 2 := by omega
          rw [dite_eq_left hv, ite_eq_right h0', ite_eq_right h1', ite_eq_left h2']; dsimp only; rw [hwt_t, h2']
          simp only [show 2 + 1 ≠ 0 by omega, show 2 + 1 ≠ 1 by omega, show 2 + 1 ≠ 2 by omega, ↓reduceIte]
          by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v 0 = true
          · rw [ite_eq_left hb]; simp only [map_mul, eval_X]
            have hw_g : gdK0 q ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 0 (Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v))).1, by omega⟩ = q 3 := by
              dsimp only [gdK0]; split_ifs <;> first | rfl | omega
            rw [hw_g]; field_simp [hDβ_gd]
          · rw [ite_eq_right hb]
            set r' := u0Idx5 ⟨Fin.insertNth (α := fun _ ↦ Bool) r_kill.succ true v, hv⟩
            dsimp only [tNumK0, DβK0]; simp only [map_mul, map_neg, map_prod]
            rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval (gdK0 q) (βPolyK0 P isStage2 s)) (Finset.mem_univ r')]
            have hpr : (∏ s ∈ Finset.univ.erase r', eval (gdK0 q) (βPolyK0 P isStage2 s)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun s _ ↦ by rw [hβ_gd s]; exact hqA
            rw [show -eval (gdK0 q) (αPolyK0 P isStage2 r') * (∏ s ∈ Finset.univ.erase r', eval (gdK0 q) (βPolyK0 P isStage2 s)) /
                (eval (gdK0 q) (βPolyK0 P isStage2 r') * ∏ s ∈ Finset.univ.erase r', eval (gdK0 q) (βPolyK0 P isStage2 s)) =
                -eval (gdK0 q) (αPolyK0 P isStage2 r') / eval (gdK0 q) (βPolyK0 P isStage2 r') by field_simp [show eval (gdK0 q) (βPolyK0 P isStage2 r') ≠ 0 by rw [hβ_gd r']; exact hqA, hpr],
              ht_gd r']
    obtain ⟨HA, HB, hHA0, hHA1, _, _, htopA_q, _⟩ := hfact01 (q 1) (q 2) (q 3)
    have hpderiv_topA (m : Fin 4) (y : Fin 4 → K) :
        eval (topProfile (q 1) (q 2) (q 3) y 0) (pderiv (lagW3 m) A) = eval y (pderiv m (topA P (q 1) (q 2) (q 3))) :=
      eval_topProfile_pderiv_lagW3_topA hMA (q 1) (q 2) (q 3) y m
    have hpderiv2_topA (m₁ m₂ : Fin 4) (y : Fin 4 → K) :
        eval (topProfile (q 1) (q 2) (q 3) y 0) (pderiv (lagW3 m₁) (pderiv (lagW3 m₂) A)) =
          eval y (pderiv m₁ (pderiv m₂ (topA P (q 1) (q 2) (q 3)))) := by
      have hMA2 : (pderiv (lagW3 m₂) A).degreeOf (lagW3 m₁) ≤ 1 :=
        (degreeOf_pderiv_le A (lagW3 m₂) (lagW3 m₁)).trans (isMultiAffine_pderiv_top4V hMA (lagW3 m₁))
      have hMA2' : (pderiv m₂ (topA P (q 1) (q 2) (q 3))).degreeOf m₁ ≤ 1 :=
        (degreeOf_pderiv_le _ m₂ m₁).trans (isMultiAffine_topA hMA (q 1) (q 2) (q 3) m₁)
      have h1 := eval_update_of_degreeOf_le_one hMA2' y 1
      have g1 := eval_update_of_degreeOf_le_one hMA2 (topProfile (q 1) (q 2) (q 3) y 0) 1
      have htp (c : K) : topProfile (q 1) (q 2) (q 3) (Function.update y m₁ c) 0 =
          Function.update (topProfile (q 1) (q 2) (q 3) y 0) (lagW3 m₁) c := by
        funext v; by_cases hv : v = lagW3 m₁
        · subst hv; simp [topProfile, weight_lagW3_eq m₁, lagW3Idx_lagW3]
        · rw [Function.update_of_ne hv]; unfold topProfile
          split_ifs with h0' h1' h2' h3'
          · rfl
          · rfl
          · rfl
          · have hne : lagW3Idx v ≠ m₁ := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
            simp [hne]
          · rfl
      simp only [← hpderiv_topA m₂, htp] at h1; linear_combination h1 - g1
    have harg_gd (y0 y1 y2 y3 : MvPolynomial (Fin 24) K) :
        (fun v ↦
          if hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4 then
            eval (gdK0 q) (upSubBaseK0 P isStage2 r_kill (fun _ ↦ 0) v) / eval (gdK0 q) (DβK0 P isStage2)
          else if Cube.weight (Fin.insertNth r_kill.succ true v) = 4 then
            match lagW3Idx v with
            | 0 => eval (gdK0 q) y0 / eval (gdK0 q) (DallK0 P isStage2)
            | 1 => eval (gdK0 q) y1 / eval (gdK0 q) (DallK0 P isStage2)
            | 2 => eval (gdK0 q) y2 / eval (gdK0 q) (DallK0 P isStage2)
            | 3 => eval (gdK0 q) y3 / eval (gdK0 q) (DallK0 P isStage2)
          else 0) =
          topProfile (q 1) (q 2) (q 3)
            ![eval (gdK0 q) y0 / eval (gdK0 q) (DallK0 P isStage2), eval (gdK0 q) y1 / eval (gdK0 q) (DallK0 P isStage2),
              eval (gdK0 q) y2 / eval (gdK0 q) (DallK0 P isStage2), eval (gdK0 q) y3 / eval (gdK0 q) (DallK0 P isStage2)] 0 := by
      funext v
      have hwt_t : Cube.weight (Fin.insertNth r_kill.succ true v) = Cube.weight v + 1 :=
        weight_insertNth_true_eq' r_kill.succ v
      by_cases hv : Cube.weight (Fin.insertNth r_kill.succ true v) < 4
      · rw [dite_eq_left hv, hup_base_gd v hv]; unfold topProfile
        have hne3 : Cube.weight v ≠ 3 := by omega
        have hne4 : Cube.weight v ≠ 4 := by omega
        split_ifs <;> rfl
      · rw [dite_eq_right hv]; by_cases h4 : Cube.weight (Fin.insertNth r_kill.succ true v) = 4
        · rw [ite_eq_left h4]; have h3 : Cube.weight v = 3 := by omega
          unfold topProfile; simp only [h3, ↓reduceIte]
          cases lagW3Idx v using Fin.cases with
          | zero => rfl
          | succ i => cases i using Fin.cases with
            | zero => rfl
            | succ i => cases i using Fin.cases with
              | zero => rfl
              | succ i => cases i using Fin.cases with
                | zero => rfl
                | succ i => exact i.elim0
        · rw [ite_eq_right h4]; have hle := Cube.CountingCompletion.weight_le v
          have h4v : Cube.weight v = 4 := by omega
          simp [topProfile, h4v]
    have hu1_gd : eval (gdK0 q) (u1sK0 P isStage2 r_kill (q 4)) = 0 := by
      dsimp only [u1sK0, u1PolyK0]; rw [map_mul, hupSubB2_ev (gdK0 q) (fun r ↦ by rw [hβ_gd r]; exact hqA) hβ0Low0_gd,
        harg_gd, hpderiv2_topA 0 1, htopA_q]
      have hd01 : pderiv (0 : Fin 4) (pderiv (1 : Fin 4) ((X 0 - X 1) * HA)) = 0 := by
        have hd1 : pderiv (1 : Fin 4) ((X 0 - X 1) * HA) = -HA := by
          rw [Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero hHA1, smul_zero, zero_add]; simp [pderiv_X]
        rw [hd1, map_neg, pderiv_eq_zero_of_degreeOf_zero hHA0, neg_zero]
      rw [hd01, map_zero, mul_zero, mul_zero]
    have hv12_gd_ne : eval (gdK0 q) (v12sK0 P isStage2 r_kill (q 4)) ≠ 0 := by
      have hv1_zero : eval ![eval (gdK0 q) (z0StarNumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2), 0,
          eval (gdK0 q) (b1NumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2), q 4]
          (pderiv 1 (topA P (q 1) (q 2) (q 3))) = 0 := by
        have hv1_ev := congrArg (eval (gdK0 q)) (not_ne_iff.mp hv1)
        rw [map_zero] at hv1_ev; dsimp only [v1PolyK0] at hv1_ev
        rw [hupSubB2_ev (gdK0 q) (fun r ↦ by rw [hβ_gd r]; exact hqA) hβ0Low0_gd, harg_gd, hpderiv_topA 1] at hv1_ev
        have hy3 : eval (gdK0 q) (y3StarNumK0 P isStage2 (q 4)) / eval (gdK0 q) (DallK0 P isStage2) = q 4 := by
          dsimp only [y3StarNumK0]; rw [map_mul, eval_C]; field_simp [hDall_gd]
        rw [show eval (gdK0 q) (0 : MvPolynomial (Fin 24) K) / eval (gdK0 q) (DallK0 P isStage2) = 0 by simp, hy3] at hv1_ev
        exact (mul_eq_zero.mp hv1_ev).resolve_left (pow_ne_zero _ hDall_gd)
      have hd1 : pderiv (1 : Fin 4) (topA P (q 1) (q 2) (q 3)) = -HA := by
        rw [htopA_q, Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero hHA1, smul_zero, zero_add]; simp [pderiv_X]
      have hd0 : pderiv (0 : Fin 4) (topA P (q 1) (q 2) (q 3)) = HA := by
        rw [htopA_q, Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero hHA0, smul_zero, zero_add]; simp [pderiv_X]
      rw [hd1, map_neg, neg_eq_zero] at hv1_zero
      have hHA_q4 : eval (fun _ : Fin 4 ↦ q 4) HA ≠ 0 := by
        have := hqB; unfold diagTaylor1Vec at this; rwa [hd0] at this
      have hHA_b1 : eval (Function.update (fun _ : Fin 4 ↦ q 4) 2 (eval (gdK0 q) (b1NumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2))) HA = 0 := by
        rw [← hv1_zero]
        have h1 := eval_update_of_degreeOf_zero' hHA0 (Function.update (fun _ : Fin 4 ↦ q 4) 2 (eval (gdK0 q) (b1NumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2))) (eval (gdK0 q) (z0StarNumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2))
        have h2 := eval_update_of_degreeOf_zero' hHA1 (Function.update (Function.update (fun _ : Fin 4 ↦ q 4) 2 (eval (gdK0 q) (b1NumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2))) 0 (eval (gdK0 q) (z0StarNumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2))) 0
        rw [← h1, ← h2]; congr 2; funext m; fin_cases m <;> simp
      have hMA_HA2 : HA.degreeOf 2 ≤ 1 := by
        have hle := isMultiAffine_topA hMA (q 1) (q 2) (q 3) 2
        have hpd := degreeOf_pderiv_le (topA P (q 1) (q 2) (q 3)) 0 2
        rw [hd0] at hpd; exact hpd.trans hle
      have hlin1 := eval_update_of_degreeOf_le_one hMA_HA2 (fun _ : Fin 4 ↦ q 4) (q 4)
      have hlin2 := eval_update_of_degreeOf_le_one hMA_HA2 (fun _ : Fin 4 ↦ q 4) (eval (gdK0 q) (b1NumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2))
      rw [Function.update_eq_self] at hlin1; rw [hHA_b1] at hlin2
      have hp2_ne : eval (fun _ : Fin 4 ↦ q 4) (pderiv 2 HA) ≠ 0 := by
        intro h0; apply hHA_q4; linear_combination hlin1 - hlin2 + (q 4 - eval (gdK0 q) (b1NumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2)) * h0
      dsimp only [v12sK0, v12PolyK0]; rw [map_mul, map_pow, hupSubB2_ev (gdK0 q) (fun r ↦ by rw [hβ_gd r]; exact hqA) hβ0Low0_gd,
        harg_gd, hpderiv2_topA 1 2]
      refine mul_ne_zero (pow_ne_zero _ hDall_gd) (mul_ne_zero (pow_ne_zero _ hDall_gd) ?_)
      have hy3 : eval (gdK0 q) (y3StarNumK0 P isStage2 (q 4)) / eval (gdK0 q) (DallK0 P isStage2) = q 4 := by
        dsimp only [y3StarNumK0]; rw [map_mul, eval_C]; field_simp [hDall_gd]
      rw [show eval (gdK0 q) (0 : MvPolynomial (Fin 24) K) / eval (gdK0 q) (DallK0 P isStage2) = 0 by simp, hy3]
      have hd12 : pderiv (1 : Fin 4) (pderiv (2 : Fin 4) (topA P (q 1) (q 2) (q 3))) = -pderiv 2 HA := by
        rw [htopA_q, Derivation.leibniz, map_sub, pderiv_X, pderiv_X,
          Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2), Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
          sub_self, smul_zero, add_zero, smul_eq_mul, Derivation.leibniz]
        have h01 : (pderiv 2 HA).degreeOf 1 = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le HA 2 1).trans (le_of_eq hHA1))
        rw [pderiv_eq_zero_of_degreeOf_zero h01, smul_zero, zero_add]; simp [pderiv_X]
      rw [hd12, map_neg, neg_ne_zero]
      have h00 : (pderiv 2 HA).degreeOf 0 = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le HA 2 0).trans (le_of_eq hHA0))
      have h01 : (pderiv 2 HA).degreeOf 1 = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le HA 2 1).trans (le_of_eq hHA1))
      have h02 : (pderiv 2 HA).degreeOf 2 = 0 := degreeOf_pderiv_self_zero hMA_HA2
      have hsame : eval ![eval (gdK0 q) (z0StarNumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2), 0, 0, q 4] (pderiv 2 HA) =
          eval (fun _ : Fin 4 ↦ q 4) (pderiv 2 HA) := by
        have e0 := eval_update_of_degreeOf_zero' h00 (fun _ : Fin 4 ↦ q 4) (eval (gdK0 q) (z0StarNumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2))
        have e1 := eval_update_of_degreeOf_zero' h01 (Function.update (fun _ : Fin 4 ↦ q 4) 0 (eval (gdK0 q) (z0StarNumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2))) 0
        have e2 := eval_update_of_degreeOf_zero' h02 (Function.update (Function.update (fun _ : Fin 4 ↦ q 4) 0 (eval (gdK0 q) (z0StarNumK0 P isStage2) / eval (gdK0 q) (DallK0 P isStage2))) 1 0) 0
        rw [← e0, ← e1, ← e2]; congr 2; funext m; fin_cases m <;> simp
      rw [hsame]; exact hp2_ne
    intro hbadE0
    have heq_full : (DβK0 P isStage2) ^ (2 * (pderiv (lagW3 0) A).totalDegree) * Wlow0PolyK0 P isStage2 Ck *
        (βPolyK0 P isStage2 1) ^ 2 * u1sK0 P isStage2 r_kill (q 4) =
        (DβK0 P isStage2) ^ Ck.totalDegree * rename (embLowK0 1) Ck *
        (β0Low0PolyK0 P isStage2) ^ 2 * v12sK0 P isStage2 r_kill (q 4) := sub_eq_zero.mp hbadE0
    have hCk_sync_eq :
        (aeval (subSyncK0 (K := K)) (Wlow0PolyK0 P isStage2 Ck) ≠ 0) ∧
        (∀ g' : Fin 24 → K, (∀ r, eval (gSyncK0 (gE0x2K0 g')) (βPolyK0 P isStage2 r) ≠ 0) →
          eval (gSyncK0 (gE0x2K0 g')) (Wlow0PolyK0 P isStage2 Ck) =
            (eval (gSyncK0 (gE0x2K0 g')) (DβK0 P isStage2)) ^ Ck.totalDegree *
              eval (gSyncK0 (gE0x2K0 g')) (rename (embLowK0 1) Ck)) := by
      cases isStage2
      · exact k0_Q_branch2_stage1 hMA r_kill hfact01 Ck (hCk_inv_36 rfl) q hDβ_gd hβ0Low0_gd hv12_gd_ne hWlow_ne hbadE0
      · exact k0_Q_branch2_stage2 hMA r_kill hfact01 Ck q hqA hβ_gd hDβ_gd hβ0Low0_gd hv12_gd_ne hWlow_ne hbadE0
    obtain ⟨hWlow_sync_ne, hW_eq_Ck⟩ := hCk_sync_eq
    have hDβ_sync_ne : aeval (subSyncK0 (K := K)) (DβK0 P isStage2) ≠ 0 := fun h0 ↦ hDβ_gd (by have := congrArg (eval (gdK0 q)) h0; rw [map_zero, haeval_syncK0, hgd_syncK0] at this; exact this)
    have hβ1_sync_ne : aeval (subSyncK0 (K := K)) (βPolyK0 P isStage2 1) ≠ 0 := fun h0 ↦ hqA (by have := congrArg (eval (gdK0 q)) h0; rw [map_zero, haeval_syncK0, hgd_syncK0, hβ_gd 1] at this; exact this)
    have hprod_sync : aeval (subSyncK0 (K := K)) (DβK0 P isStage2) * aeval (subSyncK0 (K := K)) (Wlow0PolyK0 P isStage2 Ck) *
        aeval (subSyncK0 (K := K)) (βPolyK0 P isStage2 1) ^ 2 *
        (aeval (subSyncK0 (K := K)) (u1sK0 P isStage2 r_kill (q 4)) - aeval (subSyncK0 (K := K)) (v12sK0 P isStage2 r_kill (q 4))) = 0 := by
      apply mv_eq_of_eval_eq'; intro g'; rw [map_zero, map_mul, map_mul, map_mul, map_pow, map_sub]
      simp only [haeval_syncK0]
      set gs := gSyncK0 (gE0x2K0 g')
      by_cases hD0 : eval gs (DβK0 P isStage2) = 0
      · rw [hD0, zero_mul, zero_mul, zero_mul]
      · have hβ' (r : Fin 4) : eval gs (βPolyK0 P isStage2 r) ≠ 0 := by
          dsimp only [DβK0] at hD0; rw [map_prod] at hD0; exact Finset.prod_ne_zero_iff.mp hD0 r (Finset.mem_univ r)
        have hW_eq := hW_eq_Ck g' hβ'
        have hβ0_eq_β1 : eval gs (β0Low0PolyK0 P isStage2) = (eval gs (DβK0 P isStage2)) ^ (pderiv (lagW3 0) A).totalDegree * eval gs (βPolyK0 P isStage2 1) := by
          rw [hβ0Low0_ev gs hβ']; congr 1
          have ht_s (r : Fin 4) : -eval gs (αPolyK0 P isStage2 r) / eval gs (βPolyK0 P isStage2 r) = wSliceK0 (gWK0 gs) r 0 1 := by
            have h1 := k0_ht_e0x2 hMA isStage2 hfact01 gs (by rwa [show gE0x2K0 gs = gs from hgs_e0K0 g']) r
            rw [show gE0x2K0 gs = gs from hgs_e0K0 g'] at h1; rw [← h1]
            dsimp only [tNumK0, DβK0]; simp only [map_mul, map_neg, map_prod]
            rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval gs (βPolyK0 P isStage2 s)) (Finset.mem_univ r)]
            have hpr : (∏ s ∈ Finset.univ.erase r, eval gs (βPolyK0 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ' s
            field_simp [hβ' r, hpr]
          have hgW_s : gWK0 gs = gWK0 (gE0x2K0 g') ∘ syncW := gWK0_gSyncK0 (gE0x2K0 g')
          have hprof : topProfile (gs 0) (gs 1) (gs 2) (fun r ↦ -eval gs (αPolyK0 P isStage2 r) / eval gs (βPolyK0 P isStage2 r)) 0 =
              Function.update (topProfile (gs 0) (gs 1) (gs 2) (wSliceK0 (gWK0 gs) 1 0) 0) (lagW3 0) (wSliceK0 (gWK0 gs) 0 0 1) := by
            funext v; by_cases hv : v = lagW3 0
            · subst hv; simp [topProfile, show Cube.weight (lagW3 0) = 3 by decide, lagW3Idx_lagW3, ht_s 0]
            · rw [Function.update_of_ne hv]; unfold topProfile
              split_ifs with h0' h1' h2' h3'
              · rfl
              · rfl
              · rfl
              · have hne0 : lagW3Idx v ≠ 0 := fun h0'' ↦ hv (by rw [← lagW3_lagW3Idx h3', h0''])
                dsimp only; rw [ht_s (lagW3Idx v), hgW_s]
                have hm := wSliceK0_m1_eq (gWK0 (gE0x2K0 g') ∘ syncW)
                have hs1 := wSliceK0_syncW_one (gWK0 (gE0x2K0 g')) 0
                have hs0 := wSliceK0_syncW_zero (gWK0 (gE0x2K0 g')) 0
                rw [hs1]
                generalize hidx : lagW3Idx v = m; fin_cases m
                · exact absurd hidx hne0
                · exact hm.2.1.trans (congrFun hs0 1)
                · exact hm.2.2.1.trans (congrFun hs0 2)
                · exact hm.2.2.2.trans (congrFun hs0 3)
              · rfl
          rw [hprof, eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (isMultiAffine_pderiv_top4V hMA (lagW3 0)))]
          rw [hβPoly_ev]
          have hden1 : (SmoothRat.evalMv (baseLowerSRK0 (gX₀K0 gs) (gX₁K0 gs) (gX₂K0 gs) (gDvK0 isStage2 gs) (gE0K0 isStage2 gs) (gDe0K0 isStage2 gs) (gDeK0 gs) (gWK0 gs) 1)
              (pderiv (lagW3 0) A)).den = 1 := by
            rw [show baseLowerSRK0 (gX₀K0 gs) (gX₁K0 gs) (gX₂K0 gs) (gDvK0 isStage2 gs) (gE0K0 isStage2 gs) (gDe0K0 isStage2 gs) (gDeK0 gs) (gWK0 gs) 1 =
                fun v ↦ SmoothRat.lin (eval (gs ∘ embLowK0 1) (aLK0 isStage2 v)) (eval (gs ∘ embLowK0 1) (bLK0 isStage2 v)) from funext (hbase_eq_lin gs 1)]
            simp [SmoothRat.evalMv, SmoothRat.lin]
          rw [evalMv_num_eval0_of_den1 _ _ hden1]
          have hgE0s : gE0K0 isStage2 gs = fun _ ↦ gs 2 := funext fun j ↦ by
            dsimp only [gE0K0, gs, gSyncK0, gE0x2K0]; cases isStage2
            · rfl
            · simp [show ¬ (18 ≤ 8 + j.1) by omega, show 8 ≤ 8 + j.1 ∧ 8 + j.1 < 12 by omega]
          rw [show gX₀K0 gs = gs 0 from rfl, show gX₁K0 gs = gs 1 from rfl, show gX₂K0 gs = gs 2 from rfl, hgE0s,
              baseLowerSRK0_val0_stage1]
        have hbad_ev := congrArg (eval gs) heq_full
        simp only [map_mul, map_pow] at hbad_ev
        rw [hW_eq, hβ0_eq_β1] at hbad_ev
        have hfact : (eval gs (DβK0 P isStage2)) ^ (2 * (pderiv (lagW3 0) A).totalDegree + Ck.totalDegree) *
            (eval gs (rename (embLowK0 1) Ck) * (eval gs (βPolyK0 P isStage2 1)) ^ 2 *
              (eval gs (u1sK0 P isStage2 r_kill (q 4)) - eval gs (v12sK0 P isStage2 r_kill (q 4)))) = 0 := by
          linear_combination hbad_ev
        have hzero := (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero _ hD0)
        rw [hW_eq]; linear_combination (eval gs (DβK0 P isStage2)) ^ (Ck.totalDegree + 1) * hzero
    have hfac_ne : aeval (subSyncK0 (K := K)) (DβK0 P isStage2) * aeval (subSyncK0 (K := K)) (Wlow0PolyK0 P isStage2 Ck) *
        aeval (subSyncK0 (K := K)) (βPolyK0 P isStage2 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hDβ_sync_ne hWlow_sync_ne) (pow_ne_zero 2 hβ1_sync_ne)
    have huv_eq : aeval (subSyncK0 (K := K)) (u1sK0 P isStage2 r_kill (q 4)) = aeval (subSyncK0 (K := K)) (v12sK0 P isStage2 r_kill (q 4)) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod_sync).resolve_left hfac_ne)
    have hev_gd := congrArg (eval (gdK0 q)) huv_eq
    rw [haeval_syncK0, haeval_syncK0, hgd_syncK0, hu1_gd] at hev_gd
    exact hv12_gd_ne hev_gd.symm
  · exact one_ne_zero

end FourFaceK0

end IntegrableSystems.BHCC.GlobalO1LevelProp
