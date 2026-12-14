/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroKleinNZCore

/-!
# Theorem B (`Klein ≢ 0` Exclusion): General `k_B = 3` (`w3Deg = 1`) Cross-Kill (`World2S2ZW3ZeroKleinNZK3`)

Pure-algebraic elimination of EVERY weighted-degree-3 form `W_B` with nonzero weight-3 derivative
(`∃ q, pderiv (lagW3 q) W_B ≠ 0`), WITHOUT assuming `BVanishWlow23` sum identities, for EVERY
`(c₁, c₂) ≠ (0, 0)` over any field `K` of characteristic `0` (`[Field K] [CharZero K]`):

1. **Section 1 (`E₁` and `E₂` at `c₂ = 0`):**
   - `nullPlane_span_two_of_t1_sub_t2` and `nullPlane_span_two_of_t0_sub_t3`: for `c₂ = 0, c₁ ≠ 0`,
     the four `nullPlane c₁ 0 q` Wronskian equations with `h = C a * (X 1 - X 2)` (resp. `X 0 - X 3`)
     still force `g = C α * h + C β * topBFormPoly c₁ 0`!
   - `ratio_indep_y_of_E1` (center `ic = 0`) and `ratio_indep_y_of_E2` (center `ic = 2`) close BOTH
     exceptional forms directly via `ratio_indep_y_of_span_two_w3_le1` for ALL degrees `k` at once!
2. **Section 2 (Universal Missing-`e` `H1`-Failure Lemma):**
   - For every center `ic ∈ {0, 2, 4}` and slot `q : Fin 4`, each of the 3 `y`-slots `r ≠ r_back(ic, q)`
     depends linearly on a unique `e`-variable missing from `faceW2` and from all other `y`-slots.
   - Subtracting `e_m = 1` minus `e_m = 0` eliminates `P_e` completely and forces `H1Conseq` for ALL
     `(c₁, c₂) ≠ (0, 0)`.
   - `three_center_h1_kills_all_y`: simultaneous `H1` failure at `{0, 2, 4}` kills ALL 24 `a_{k, r}`
     unconditionally for EVERY `(c₁, c₂) ≠ (0, 0)` with ZERO exceptions!
3. **Section 3 (`H2`-Failure Classification):**
   - Setting `u = 0` on 2-variable `e`-lines kills `P_e` identically and eliminates 12 of the 24
     `a_{k, r}` for ALL `(c₁, c₂) ≠ (0, 0)` and ALL `ic ∈ {0, 2, 4}`.
   - The `u¹`-coefficient then kills all 24 `a_{k, r}` for nondegenerate `c₁ ≠ 0, c₂ ≠ 0, c₁ + c₂ ≠ 0`;
     forces `W_B = C lam * E1Poly` (or `E2Poly`) at `c₂ = 0`; and kills all 24 `a_{k, r}` against the
     other centers at `c₁ + c₂ = 0` and `c₁ = 0`.
4. **Section 4 (`ratio_indep_y_of_k3_with_y_general`):**
   Combines all cases into the unconditional `y`-independence theorem for arbitrary `k_B = 3` (`w3Deg = 1`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero.KleinNZ

open MvPolynomial Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep hiding lagW3Idx
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

noncomputable section

open scoped Classical

variable {K : Type*} [Field K]

private lemma fin4_cases (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by revert q; decide

/-! ### Section 1. `c₂ = 0` Exceptional Forms `E₁` and `E₂` via Direct `nullPlane` Span-Two -/

private def mIdx4 (S : Finset (Fin 4)) : Fin 4 →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

private theorem eval_multiaffine4_16 {g : MvPolynomial (Fin 4) K}
    (hg : ∀ q : Fin 4, g.degreeOf q ≤ 1) (t : Fin 4 → K) :
    eval t g =
      g.coeff 0 +
      g.coeff (mIdx4 {0}) * t 0 + g.coeff (mIdx4 {1}) * t 1 +
      g.coeff (mIdx4 {2}) * t 2 + g.coeff (mIdx4 {3}) * t 3 +
      g.coeff (mIdx4 {0, 1}) * (t 0 * t 1) + g.coeff (mIdx4 {0, 2}) * (t 0 * t 2) +
      g.coeff (mIdx4 {0, 3}) * (t 0 * t 3) + g.coeff (mIdx4 {1, 2}) * (t 1 * t 2) +
      g.coeff (mIdx4 {1, 3}) * (t 1 * t 3) + g.coeff (mIdx4 {2, 3}) * (t 2 * t 3) +
      g.coeff (mIdx4 {0, 1, 2}) * (t 0 * t 1 * t 2) +
      g.coeff (mIdx4 {0, 1, 3}) * (t 0 * t 1 * t 3) +
      g.coeff (mIdx4 {0, 2, 3}) * (t 0 * t 2 * t 3) +
      g.coeff (mIdx4 {1, 2, 3}) * (t 1 * t 2 * t 3) +
      g.coeff (mIdx4 {0, 1, 2, 3}) * (t 0 * t 1 * t 2 * t 3) := by
  have hg_sum : g = ∑ S : Finset (Fin 4), monomial (mIdx4 S) (g.coeff (mIdx4 S)) := by
    ext s; rw [coeff_sum]
    by_cases hle : ∀ i : Fin 4, s i ≤ 1
    · let S₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 ↦ s i = 1)
      have hs_eq : mIdx4 S₀ = s := by
        ext i; dsimp only [mIdx4, S₀]
        rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := hle i; split_ifs with h1 <;> omega
      rw [Finset.sum_eq_single S₀]
      · rw [coeff_monomial, ite_eq_left hs_eq, hs_eq]
      · intro S _ hne
        rw [coeff_monomial, ite_eq_right]
        intro heq; apply hne; ext i
        have h1 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f i) (heq.trans hs_eq.symm)
        dsimp only [mIdx4] at h1
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at h1
        by_cases hS : i ∈ S <;> by_cases hS0 : i ∈ S₀ <;> simp_all
      · intro h; exact absurd (Finset.mem_univ S₀) h
    · push Not at hle; obtain ⟨i, hi⟩ := hle
      have hs0 : g.coeff s = 0 := by
        by_contra hne
        have := (monomial_le_degreeOf i (mem_support_iff.mpr hne)).trans (hg i); omega
      rw [hs0]; symm
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      rw [coeff_monomial, ite_eq_right]
      intro heq
      have h1 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f i) heq
      dsimp only [mIdx4] at h1
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at h1
      split_ifs at h1 <;> omega
  conv_lhs => rw [hg_sum]
  rw [map_sum]
  have hm_eval (S : Finset (Fin 4)) :
      eval t (monomial (mIdx4 S) (g.coeff (mIdx4 S))) = g.coeff (mIdx4 S) * ∏ i ∈ S, t i := by
    rw [eval_monomial, Finsupp.prod]; congr 1
    have hsup : (mIdx4 S).support = S := by
      ext i; simp only [Finsupp.mem_support_iff, mIdx4, Finsupp.finsetSum_apply,
        Finsupp.single_apply, Finset.sum_ite_eq']
      by_cases hi : i ∈ S <;> simp [hi]
    rw [hsup]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have h1 : mIdx4 S i = 1 := by
      simp only [mIdx4, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq', ite_eq_left hi]
    rw [h1, pow_one]
  simp_rw [hm_eval]
  have huniv : (Finset.univ : Finset (Finset (Fin 4))) =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hm0 : mIdx4 ∅ = 0 := by simp [mIdx4]
  rw [hm0]
  simp only [Finset.prod_empty, mul_one, Finset.prod_singleton,
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)))]
  ring

private theorem eval_pderiv_of_eval_16 {g : MvPolynomial (Fin 4) K}
    (hg : ∀ q : Fin 4, g.degreeOf q ≤ 1) (q : Fin 4) (t : Fin 4 → K) :
    eval t (pderiv q g) = eval (update t q 1) g - eval (update t q 0) g := by
  have h1 := eval_update_linear_kw (hg q) t 1
  linear_combination -h1

/-- For `c₂ = 0, c₁ ≠ 0` and `h = C a * (X 1 - X 2)` (`a ≠ 0`), the four `nullPlane c₁ 0 q`
Wronskian equations on multiaffine `g` force `g ∈ span { h, topBFormPoly c₁ 0 }`. -/
theorem nullPlane_span_two_of_t1_sub_t2 [CharZero K] {c₁ a : K} (hc₁ : c₁ ≠ 0) (ha : a ≠ 0)
    {g : MvPolynomial (Fin 4) K} (hg_ma : ∀ q : Fin 4, g.degreeOf q ≤ 1)
    (hD : ∀ q : Fin 4, ∀ t : Fin 4 → K, nullPlane c₁ 0 q t →
      eval t (pderiv q (C a * (X 1 - X 2))) * eval t g =
        eval t (C a * (X 1 - X 2)) * eval t (pderiv q g)) :
    ∃ α β : K, g = C α * (C a * (X 1 - X 2)) + C β * topBFormPoly c₁ 0 := by
  set c0 := g.coeff 0
  set c1 := g.coeff (mIdx4 {0})
  set c2 := g.coeff (mIdx4 {1})
  set c3 := g.coeff (mIdx4 {0, 1})
  set c4 := g.coeff (mIdx4 {2})
  set c5 := g.coeff (mIdx4 {0, 2})
  set c6 := g.coeff (mIdx4 {1, 2})
  set c7 := g.coeff (mIdx4 {0, 1, 2})
  set c8 := g.coeff (mIdx4 {3})
  set c9 := g.coeff (mIdx4 {0, 3})
  set c10 := g.coeff (mIdx4 {1, 3})
  set c11 := g.coeff (mIdx4 {0, 1, 3})
  set c12 := g.coeff (mIdx4 {2, 3})
  set c13 := g.coeff (mIdx4 {0, 2, 3})
  set c14 := g.coeff (mIdx4 {1, 2, 3})
  set c15 := g.coeff (mIdx4 {0, 1, 2, 3})
  have hpd_h : ∀ q : Fin 4, pderiv q (C a * (X 1 - X 2 : MvPolynomial (Fin 4) K)) =
      match q with | 0 => 0 | 1 => C a | 2 => -C a | 3 => 0 := fun q ↦ by
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := fin4_cases q
    rcases hq with rfl | rfl | rfl | rfl <;> simp [Derivation.leibniz, map_sub, pderiv_X]
  have hW (q : Fin 4) (t : Fin 4 → K) (ht : nullPlane c₁ 0 q t) :
      (match q with | 0 => (0 : K) | 1 => 1 | 2 => -1 | 3 => 0) * eval t g -
        (t 1 - t 2) * (eval (update t q 1) g - eval (update t q 0) g) = 0 := by
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
    · have hq := hD _ t ht
      rw [hpd_h, eval_pderiv_of_eval_16 hg_ma _ t] at hq
      simp only [map_mul, map_sub, map_neg, map_zero, eval_C, eval_X] at hq
      exact (mul_eq_zero.mp (show a * _ = 0 by linear_combination hq)).resolve_left ha
  have hnull03 (t0 t1 t2 : K) : nullPlane c₁ 0 0 ![t0, t1, t2, t1] := by simp [nullPlane]
  have hnull12 (t0 t1 t3 : K) : nullPlane c₁ 0 1 ![t0, t1, t0, t3] := by simp [nullPlane]
  have hnull32 (t0 t1 t3 : K) : nullPlane c₁ 0 3 ![t0, t1, t0, t3] := by simp [nullPlane]
  have ev_eq (t : Fin 4 → K) : eval t g =
      c0 + c1 * t 0 + c2 * t 1 + c4 * t 2 + c8 * t 3 +
      c3 * (t 0 * t 1) + c5 * (t 0 * t 2) + c9 * (t 0 * t 3) +
      c6 * (t 1 * t 2) + c10 * (t 1 * t 3) + c12 * (t 2 * t 3) +
      c7 * (t 0 * t 1 * t 2) + c11 * (t 0 * t 1 * t 3) +
      c13 * (t 0 * t 2 * t 3) + c14 * (t 1 * t 2 * t 3) +
      c15 * (t 0 * t 1 * t 2 * t 3) := eval_multiaffine4_16 hg_ma t
  have e0 : c1 + c5 = 0 := by
    have h := hW 0 ![0, 0, 1, 0] (hnull03 0 0 1); simp [ev_eq, update] at h; linear_combination h
  have e1 : -c1 + c5 = 0 := by
    have h := hW 0 ![0, 0, -1, 0] (hnull03 0 0 (-1)); simp [ev_eq, update] at h; linear_combination h
  have e2 : -c1 - c11 - c3 - c9 = 0 := by
    have h := hW 0 ![0, 1, 0, 1] (hnull03 0 1 0); simp [ev_eq, update] at h; linear_combination h
  have e3 : -2 * c1 - 2 * c11 + 2 * c13 + 2 * c15 - 2 * c3 + 2 * c5 + 2 * c7 - 2 * c9 = 0 := by
    have h := hW 0 ![0, 1, -1, 1] (hnull03 0 1 (-1)); simp [ev_eq, update] at h; linear_combination -2 * h
  have e4 : c1 + c11 - c3 - c9 = 0 := by
    have h := hW 0 ![0, -1, 0, -1] (hnull03 0 (-1) 0); simp [ev_eq, update] at h; linear_combination h
  have e5 : 2 * c1 + 2 * c11 - 2 * c13 + 2 * c15 - 2 * c3 + 2 * c5 - 2 * c7 - 2 * c9 = 0 := by
    have h := hW 0 ![0, -1, 1, -1] (hnull03 0 (-1) 1); simp [ev_eq, update] at h
    rcases h with h0 | h0
    · norm_num at h0
    · linear_combination 2 * h0
  have e6 : c0 = 0 := by
    have h := hW 1 ![0, 0, 0, 0] (hnull12 0 0 0); simp [ev_eq, update] at h; linear_combination h
  have e7 : c0 + c8 = 0 := by
    have h := hW 1 ![0, 0, 0, 1] (hnull12 0 0 1); simp [ev_eq, update] at h; linear_combination h
  have e8 : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 = 0 := by
    have h := hW 1 ![1, 0, 1, 0] (hnull12 1 0 0); simp [ev_eq, update] at h; linear_combination h
  have e9 : c0 + c1 + c10 + c11 + c12 + c13 + c14 + c15 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 = 0 := by
    have h := hW 1 ![1, 0, 1, 1] (hnull12 1 0 1); simp [ev_eq, update] at h; linear_combination h
  have e10 : c0 - c1 - c2 + c3 - c4 + c5 + c6 - c7 = 0 := by
    have h := hW 1 ![-1, 0, -1, 0] (hnull12 (-1) 0 0); simp [ev_eq, update] at h; linear_combination h
  have e11 : c0 - c1 - c10 + c11 - c12 + c13 + c14 - c15 - c2 + c3 - c4 + c5 + c6 - c7 + c8 - c9 = 0 := by
    have h := hW 1 ![-1, 0, -1, 1] (hnull12 (-1) 0 1); simp [ev_eq, update] at h; linear_combination h
  have e12 : c0 + 2 * c1 + 2 * c2 + 4 * c3 + 2 * c4 + 4 * c5 + 4 * c6 + 8 * c7 = 0 := by
    have h := hW 1 ![2, 0, 2, 0] (hnull12 2 0 0); simp [ev_eq, update] at h; linear_combination h
  have e13 : -c10 - c8 = 0 := by
    have h := hW 3 ![0, 1, 0, 0] (hnull32 0 1 0); simp [ev_eq, update] at h; linear_combination h
  have hc0 : c0 = 0 := e6
  have hc1 : c1 = 0 := by linear_combination (1 / 2 : K) * e0 - (1 / 2 : K) * e1
  have hc5 : c5 = 0 := by linear_combination (1 / 2 : K) * e0 + (1 / 2 : K) * e1
  have hc8 : c8 = 0 := by linear_combination -e6 + e7
  have hc10 : c10 = 0 := by linear_combination e6 - e7 - e13
  have hc11 : c11 = 0 := by linear_combination -(1 / 2 : K) * e0 + (1 / 2 : K) * e1 - (1 / 2 : K) * e2 + (1 / 2 : K) * e4
  have hc7 : c7 = 0 := by linear_combination (1 / 2 : K) * e6 - (1 / 2 : K) * e8 - (1 / 6 : K) * e10 + (1 / 6 : K) * e12
  have hc13 : c13 = 0 := by
    linear_combination -(1 / 2 : K) * e2 + (1 / 4 : K) * e3 + (1 / 2 : K) * e4 - (1 / 4 : K) * e5
      - (1 / 2 : K) * e6 + (1 / 2 : K) * e8 + (1 / 6 : K) * e10 - (1 / 6 : K) * e12
  have hc14 : c14 = 0 := by
    linear_combination (1 / 2 : K) * e0 - (1 / 2 : K) * e1 + e2 - (1 / 4 : K) * e3 - e4 + (1 / 4 : K) * e5
      + (3 / 2 : K) * e6 - e7 - e8 + (1 / 2 : K) * e9 - (2 / 3 : K) * e10 + (1 / 2 : K) * e11 + (1 / 6 : K) * e12
  have hc15 : c15 = 0 := by
    linear_combination -(1 / 2 : K) * e0 - (1 / 2 : K) * e1 - (1 / 2 : K) * e2 + (1 / 4 : K) * e3
      - (1 / 2 : K) * e4 + (1 / 4 : K) * e5
  have hc4 : c4 = -c2 := by
    linear_combination -(1 / 2 : K) * e0 + (1 / 2 : K) * e1 - (1 / 2 : K) * e6 + e8 - (1 / 3 : K) * e10 - (1 / 6 : K) * e12
  have hc3 : c3 = c12 := by
    linear_combination -(1 / 2 : K) * e0 - (1 / 2 : K) * e1 - e2 + (1 / 4 : K) * e3 - e4 + (1 / 4 : K) * e5
      + e6 - e7 + (1 / 2 : K) * e8 - (1 / 2 : K) * e9 - (1 / 2 : K) * e10 + (1 / 2 : K) * e11 - e13
  have hc6 : c6 = -c12 := by
    linear_combination e2 - (1 / 4 : K) * e3 + e4 - (1 / 4 : K) * e5 - 2 * e6 + e7
      + (1 / 2 : K) * e9 + e10 - (1 / 2 : K) * e11 + e13
  have hc9 : c9 = -c12 := by
    linear_combination (1 / 2 : K) * e0 + (1 / 2 : K) * e1 + (1 / 2 : K) * e2 - (1 / 4 : K) * e3
      + (1 / 2 : K) * e4 - (1 / 4 : K) * e5 - e6 + e7 - (1 / 2 : K) * e8 + (1 / 2 : K) * e9
      + (1 / 2 : K) * e10 - (1 / 2 : K) * e11 + e13
  refine ⟨c2 / a, c12 / c₁, MvPolynomial.funext fun t ↦ ?_⟩
  rw [ev_eq, hc0, hc1, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc13, hc14, hc15]
  simp only [map_add, map_mul, map_sub, eval_C, eval_X, eval_topBFormPoly, topBForm]
  field_simp [ha, hc₁]; ring

/-- For `c₂ = 0, c₁ ≠ 0` and `h = C a * (X 0 - X 3)` (`a ≠ 0`), the four `nullPlane c₁ 0 q`
Wronskian equations on multiaffine `g` force `g ∈ span { h, topBFormPoly c₁ 0 }`. -/
theorem nullPlane_span_two_of_t0_sub_t3 [CharZero K] {c₁ a : K} (hc₁ : c₁ ≠ 0) (ha : a ≠ 0)
    {g : MvPolynomial (Fin 4) K} (hg_ma : ∀ q : Fin 4, g.degreeOf q ≤ 1)
    (hD : ∀ q : Fin 4, ∀ t : Fin 4 → K, nullPlane c₁ 0 q t →
      eval t (pderiv q (C a * (X 0 - X 3))) * eval t g =
        eval t (C a * (X 0 - X 3)) * eval t (pderiv q g)) :
    ∃ α β : K, g = C α * (C a * (X 0 - X 3)) + C β * topBFormPoly c₁ 0 := by
  set c0 := g.coeff 0
  set c1 := g.coeff (mIdx4 {0})
  set c2 := g.coeff (mIdx4 {1})
  set c3 := g.coeff (mIdx4 {0, 1})
  set c4 := g.coeff (mIdx4 {2})
  set c5 := g.coeff (mIdx4 {0, 2})
  set c6 := g.coeff (mIdx4 {1, 2})
  set c7 := g.coeff (mIdx4 {0, 1, 2})
  set c8 := g.coeff (mIdx4 {3})
  set c9 := g.coeff (mIdx4 {0, 3})
  set c10 := g.coeff (mIdx4 {1, 3})
  set c11 := g.coeff (mIdx4 {0, 1, 3})
  set c12 := g.coeff (mIdx4 {2, 3})
  set c13 := g.coeff (mIdx4 {0, 2, 3})
  set c14 := g.coeff (mIdx4 {1, 2, 3})
  set c15 := g.coeff (mIdx4 {0, 1, 2, 3})
  have hpd_h : ∀ q : Fin 4, pderiv q (C a * (X 0 - X 3 : MvPolynomial (Fin 4) K)) =
      match q with | 0 => C a | 1 => 0 | 2 => 0 | 3 => -C a := fun q ↦ by
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := fin4_cases q
    rcases hq with rfl | rfl | rfl | rfl <;> simp [Derivation.leibniz, map_sub, pderiv_X]
  have hW (q : Fin 4) (t : Fin 4 → K) (ht : nullPlane c₁ 0 q t) :
      (match q with | 0 => (1 : K) | 1 => 0 | 2 => 0 | 3 => -1) * eval t g -
        (t 0 - t 3) * (eval (update t q 1) g - eval (update t q 0) g) = 0 := by
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
    · have hq := hD _ t ht
      rw [hpd_h, eval_pderiv_of_eval_16 hg_ma _ t] at hq
      simp only [map_mul, map_sub, map_neg, map_zero, eval_C, eval_X] at hq
      exact (mul_eq_zero.mp (show a * _ = 0 by linear_combination hq)).resolve_left ha
  have hnull03 (t0 t1 t2 : K) : nullPlane c₁ 0 0 ![t0, t1, t2, t1] := by simp [nullPlane]
  have hnull12 (t0 t1 t3 : K) : nullPlane c₁ 0 1 ![t0, t1, t0, t3] := by simp [nullPlane]
  have hnull23 (t0 t1 t2 : K) : nullPlane c₁ 0 2 ![t0, t1, t2, t1] := by simp [nullPlane]
  have ev_eq (t : Fin 4 → K) : eval t g =
      c0 + c1 * t 0 + c2 * t 1 + c4 * t 2 + c8 * t 3 +
      c3 * (t 0 * t 1) + c5 * (t 0 * t 2) + c9 * (t 0 * t 3) +
      c6 * (t 1 * t 2) + c10 * (t 1 * t 3) + c12 * (t 2 * t 3) +
      c7 * (t 0 * t 1 * t 2) + c11 * (t 0 * t 1 * t 3) +
      c13 * (t 0 * t 2 * t 3) + c14 * (t 1 * t 2 * t 3) +
      c15 * (t 0 * t 1 * t 2 * t 3) := eval_multiaffine4_16 hg_ma t
  have e0 : c0 = 0 := by
    have h := hW 0 ![0, 0, 0, 0] (hnull03 0 0 0); simp [ev_eq, update] at h; linear_combination h
  have e1 : c0 + c4 = 0 := by
    have h := hW 0 ![0, 0, 1, 0] (hnull03 0 0 1); simp [ev_eq, update] at h; linear_combination h
  have e2 : c0 + c1 + c10 + c11 + c2 + c3 + c8 + c9 = 0 := by
    have h := hW 0 ![0, 1, 0, 1] (hnull03 0 1 0); simp [ev_eq, update] at h; linear_combination h
  have e3 : c0 + c1 + c10 + c11 + c12 + c13 + c14 + c15 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 = 0 := by
    have h := hW 0 ![0, 1, 1, 1] (hnull03 0 1 1); simp [ev_eq, update] at h; linear_combination h
  have e4 : c0 - c1 + c10 - c11 - c2 + c3 - c8 + c9 = 0 := by
    have h := hW 0 ![0, -1, 0, -1] (hnull03 0 (-1) 0); simp [ev_eq, update] at h; linear_combination h
  have e5 : c0 - c1 + c10 - c11 - c12 + c13 + c14 - c15 - c2 + c3 + c4 - c5 - c6 + c7 - c8 + c9 = 0 := by
    have h := hW 0 ![0, -1, 1, -1] (hnull03 0 (-1) 1); simp [ev_eq, update] at h; linear_combination h
  have e6 : c0 + 2 * c1 + 4 * c10 + 8 * c11 + 2 * c2 + 4 * c3 + 2 * c8 + 4 * c9 = 0 := by
    have h := hW 0 ![0, 2, 0, 2] (hnull03 0 2 0); simp [ev_eq, update] at h; linear_combination h
  have e7 : c0 + 2 * c1 + 4 * c10 + 8 * c11 + 2 * c12 + 4 * c13 + 4 * c14 + 8 * c15 + 2 * c2 + 4 * c3 + c4 + 2 * c5 + 2 * c6 + 4 * c7 + 2 * c8 + 4 * c9 = 0 := by
    have h := hW 0 ![0, 2, 1, 2] (hnull03 0 2 1); simp [ev_eq, update] at h; linear_combination h
  have e8 : c10 + c2 = 0 := by
    have h := hW 1 ![0, 0, 0, 1] (hnull12 0 0 1); simp [ev_eq, update] at h; linear_combination h
  have e9 : c10 - c2 = 0 := by
    have h := hW 1 ![0, 0, 0, -1] (hnull12 0 0 (-1)); simp [ev_eq, update] at h; linear_combination h
  have e10 : -c2 - c3 - c6 - c7 = 0 := by
    have h := hW 1 ![1, 0, 1, 0] (hnull12 1 0 0); simp [ev_eq, update] at h; linear_combination h
  have e11 : 2 * c10 + 2 * c11 + 2 * c14 + 2 * c15 - 2 * c2 - 2 * c3 - 2 * c6 - 2 * c7 = 0 := by
    have h := hW 1 ![1, 0, 1, -1] (hnull12 1 0 (-1)); simp [ev_eq, update] at h; linear_combination -2 * h
  have e12 : c2 - c3 - c6 + c7 = 0 := by
    have h := hW 1 ![-1, 0, -1, 0] (hnull12 (-1) 0 0); simp [ev_eq, update] at h; linear_combination h
  have e13 : c12 + c14 + c4 + c6 = 0 := by
    have h := hW 2 ![0, 1, 0, 1] (hnull23 0 1 0); simp [ev_eq, update] at h; linear_combination h
  have hc0 : c0 = 0 := e0
  have hc2 : c2 = 0 := by linear_combination (1 / 2 : K) * e8 - (1 / 2 : K) * e9
  have hc4 : c4 = 0 := by linear_combination -e0 + e1
  have hc10 : c10 = 0 := by linear_combination (1 / 2 : K) * e8 + (1 / 2 : K) * e9
  have hc7 : c7 = 0 := by linear_combination -(1 / 2 : K) * e8 + (1 / 2 : K) * e9 - (1 / 2 : K) * e10 + (1 / 2 : K) * e12
  have hc11 : c11 = 0 := by linear_combination (1 / 2 : K) * e0 - (1 / 2 : K) * e2 - (1 / 6 : K) * e4 + (1 / 6 : K) * e6
  have hc15 : c15 = 0 := by
    linear_combination -(1 / 2 : K) * e0 + (1 / 2 : K) * e1 + (1 / 2 : K) * e2 - (1 / 2 : K) * e3
      + (1 / 6 : K) * e4 - (1 / 6 : K) * e5 - (1 / 6 : K) * e6 + (1 / 6 : K) * e7
  have hc14 : c14 = 0 := by
    linear_combination -(1 / 2 : K) * e1 + (1 / 2 : K) * e3 + (1 / 6 : K) * e5 - (1 / 6 : K) * e7
      - (1 / 2 : K) * e8 - (1 / 2 : K) * e9 - e10 + (1 / 2 : K) * e11
  have hc13 : c13 = 0 := by
    linear_combination e0 - (1 / 2 : K) * e1 - (1 / 2 : K) * e2 - (1 / 2 : K) * e4 + (1 / 3 : K) * e5
      + (1 / 6 : K) * e7 + e8 + (3 / 2 : K) * e10 - (1 / 2 : K) * e11 - (1 / 2 : K) * e12
  have hc5 : c5 = 0 := by
    linear_combination -(1 / 2 : K) * e0 - e2 + (3 / 2 : K) * e3 + (1 / 3 : K) * e4 - (1 / 6 : K) * e5
      + (1 / 6 : K) * e6 - (1 / 3 : K) * e7 - (1 / 2 : K) * e8 - (1 / 2 : K) * e9 - e10 + (1 / 2 : K) * e11 - e13
  have hc8 : c8 = -c1 := by
    linear_combination -(1 / 2 : K) * e0 + e2 - (1 / 3 : K) * e4 - (1 / 6 : K) * e6 - (1 / 2 : K) * e8 + (1 / 2 : K) * e9
  have hc3 : c3 = c12 := by
    linear_combination -e0 + (1 / 2 : K) * e1 + (1 / 2 : K) * e3 + (1 / 6 : K) * e5 - (1 / 6 : K) * e7
      - (1 / 2 : K) * e8 - (1 / 2 : K) * e9 - (3 / 2 : K) * e10 + (1 / 2 : K) * e11 - (1 / 2 : K) * e12 - e13
  have hc6 : c6 = -c12 := by
    linear_combination e0 - (1 / 2 : K) * e1 - (1 / 2 : K) * e3 - (1 / 6 : K) * e5 + (1 / 6 : K) * e7
      + (1 / 2 : K) * e8 + (1 / 2 : K) * e9 + e10 - (1 / 2 : K) * e11 + e13
  have hc9 : c9 = -c12 := by
    linear_combination -(1 / 2 : K) * e1 + (1 / 2 : K) * e2 - (1 / 2 : K) * e3 + (1 / 2 : K) * e4
      - (1 / 6 : K) * e5 + (1 / 6 : K) * e7 + (3 / 2 : K) * e10 - (1 / 2 : K) * e11 + (1 / 2 : K) * e12 + e13
  refine ⟨c1 / a, c12 / c₁, MvPolynomial.funext fun t ↦ ?_⟩
  rw [ev_eq, hc0, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc13, hc14, hc15]
  simp only [map_add, map_mul, map_sub, eval_C, eval_X, eval_topBFormPoly, topBForm]
  field_simp [ha, hc₁]; ring

/-- The two `c₂ = 0` exceptional weighted-degree-3 forms `E₁` and `E₂`. -/
def E1Poly : MvPolynomial (Vertex 4) K :=
  (X (w2Vert4 0) - X (w2Vert4 4)) * X (lagW3 1) - (X (w2Vert4 1) - X (w2Vert4 5)) * X (lagW3 2)

def E2Poly : MvPolynomial (Vertex 4) K :=
  (X (w2Vert4 0) - X (w2Vert4 1)) * X (lagW3 0) + (X (w2Vert4 4) - X (w2Vert4 5)) * X (lagW3 3)

private theorem eval_vec23_E1Poly (e : Fin 6 → K) (y : Fin 4 → K) :
    eval (vec23 e y) (E1Poly (K := K)) = (e 0 - e 4) * y 1 - (e 1 - e 5) * y 2 := by
  unfold E1Poly; simp only [map_sub, map_mul, eval_X, vec23, wt_w2Vert4_kw, wt_lagW3_kw,
    w2Idx4_w2Vert4_kw, lagW3Idx_lagW3_kw, ↓reduceIte, show (3 : ℕ) ≠ 2 by omega]

private theorem eval_vec23_E2Poly (e : Fin 6 → K) (y : Fin 4 → K) :
    eval (vec23 e y) (E2Poly (K := K)) = (e 0 - e 1) * y 0 + (e 4 - e 5) * y 3 := by
  unfold E2Poly; simp only [map_add, map_sub, map_mul, eval_X, vec23, wt_w2Vert4_kw, wt_lagW3_kw,
    w2Idx4_w2Vert4_kw, lagW3Idx_lagW3_kw, ↓reduceIte, show (3 : ℕ) ≠ 2 by omega]

/-- Helper: build `sub4 F` and its evaluation/multiaffinity/pderiv properties for center `ic`. -/
private theorem span_two_of_sub4_lin [CharZero K]
    {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ s : K} (hc₁ : c₁ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ 0 (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R)
    (hH1 : ∀ q : Fin 4, ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ 0 q t ∧
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ 0 (fun r ↦ starEtaC ic e t (miss2Vert m (m.succAbove r))) / s
      eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
        (fun r ↦ ζ ((ic.succAbove q).succAbove r))) W_B ≠ 0)
    {q₁ q₂ : Fin 4} (hpair : (q₁ = 1 ∧ q₂ = 2) ∨ (q₁ = 0 ∧ q₂ = 3))
    {openE : MvPolynomial (Fin 6) K} (_hopenE_ne : openE ≠ 0)
    (hopenL : ∀ e : Fin 6 → K, eval e openE ≠ 0 → ∀ q : Fin 4, eval e (starLPolyC ic c₁ 0 q) ≠ 0)
    (hform : ∀ e : Fin 6 → K, eval e openE ≠ 0 → ∃ a : K, a ≠ 0 ∧ ∀ t : Fin 4 → K,
      eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ 0 r) * t r + eval e (starCPolyC ic c₁ 0 r)) / s)) W_B =
        a * (t q₁ - t q₂)) :
    ∀ e : Fin 6 → K, eval e openE ≠ 0 →
      (∀ q : Fin 4, eval e (starLPolyC ic c₁ 0 q) ≠ 0) ∧
      ∃ α β : K, ∀ t : Fin 4 → K,
        let z : Fin 4 → K := fun r ↦ (eval e (starLPolyC ic c₁ 0 r) * t r + eval e (starCPolyC ic c₁ 0 r)) / s
        eval (vec23 e z) W_R = α * eval (vec23 e z) W_B + β * topBForm c₁ 0 t := by
  intro e he
  refine ⟨hopenL e he, ?_⟩
  obtain ⟨a, ha, hBa⟩ := hform e he
  let sub4 (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
    eval₂ C (fun v ↦
      if Cube.weight v = 2 then C (e (w2Idx4 v))
      else if Cube.weight v = 3 then
        C (eval e (starLPolyC ic c₁ 0 (lagW3Idx v)) / s) * X (lagW3Idx v) +
          C (eval e (starCPolyC ic c₁ 0 (lagW3Idx v)) / s)
      else 0) F
  have hsub4_eval (F : MvPolynomial (Vertex 4) K) (t : Fin 4 → K) :
      eval t (sub4 F) =
        eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ 0 r) * t r + eval e (starCPolyC ic c₁ 0 r)) / s)) F := by
    dsimp only [sub4]; rw [eval_eval₂_C_kw]
    congr 2; funext v; unfold vec23
    by_cases h2 : Cube.weight v = 2
    · simp [h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : Cube.weight v = 3
      · rw [ite_eq_left h3, ite_eq_left h3]; simp only [map_add, map_mul, eval_C, eval_X]; ring
      · simp [h3]
  have hsub4_ma (F : MvPolynomial (Vertex 4) K) (hF_ma : IsMultiAffine F) (q : Fin 4) :
      (sub4 F).degreeOf q ≤ 1 := by
    dsimp only [sub4]
    conv_lhs => rw [F.as_sum, eval₂_sum]
    refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    rw [eval₂_monomial]; refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
    refine (degreeOf_prod_le q _ _).trans ?_
    have hterm : ∀ v ∈ d.support,
        ((if Cube.weight v = 2 then C (e (w2Idx4 v))
          else if Cube.weight v = 3 then
            C (eval e (starLPolyC ic c₁ 0 (lagW3Idx v)) / s) * X (lagW3Idx v) +
              C (eval e (starCPolyC ic c₁ 0 (lagW3Idx v)) / s)
          else (0 : MvPolynomial (Fin 4) K)) ^ d v).degreeOf q ≤
        if v = lagW3 q then d v else 0 := fun v _ ↦ by
      refine (degreeOf_pow_le q _ _).trans ?_
      by_cases h2 : Cube.weight v = 2
      · rw [ite_eq_left h2, degreeOf_C, mul_zero]; exact Nat.zero_le _
      · rw [ite_eq_right h2]
        by_cases h3 : Cube.weight v = 3
        · rw [ite_eq_left h3]
          have h1 : (C (eval e (starLPolyC ic c₁ 0 (lagW3Idx v)) / s) * X (lagW3Idx v) +
              C (eval e (starCPolyC ic c₁ 0 (lagW3Idx v)) / s) : MvPolynomial (Fin 4) K).degreeOf q ≤
              if v = lagW3 q then 1 else 0 := by
            refine (degreeOf_add_le q _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
            refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add, degreeOf_X]
            by_cases hvq : v = lagW3 q
            · subst hvq; rw [lagW3Idx_lagW3_kw]; simp
            · have hne : lagW3Idx v ≠ q := fun h ↦ hvq (by rw [← lagW3_lagW3Idx_kw v h3, h])
              simp [hvq, Ne.symm hne]
          calc d v * _ ≤ d v * (if v = lagW3 q then 1 else 0) := Nat.mul_le_mul_left _ h1
            _ = if v = lagW3 q then d v else 0 := by split_ifs <;> simp
        · rw [ite_eq_right h3, degreeOf_zero, mul_zero]; exact Nat.zero_le _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs with hv
    · exact (monomial_le_degreeOf (lagW3 q) hd).trans (hF_ma (lagW3 q))
    · exact Nat.zero_le _
  have hsub4_pderiv (F : MvPolynomial (Vertex 4) K) (hF_ma : IsMultiAffine F) (q : Fin 4) (t : Fin 4 → K) :
      eval t (pderiv q (sub4 F)) =
        (eval e (starLPolyC ic c₁ 0 q) / s) *
          eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ 0 r) * t r + eval e (starCPolyC ic c₁ 0 r)) / s))
            (pderiv (lagW3 q) F) := by
    have h1 := eval_update_linear_kw (hsub4_ma F hF_ma q) t 1
    have hpd : eval t (pderiv q (sub4 F)) = eval (update t q 1) (sub4 F) - eval (update t q 0) (sub4 F) := by
      linear_combination -h1
    rw [hpd, hsub4_eval, hsub4_eval]
    have hu (v : K) : vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ 0 r) * update t q v r + eval e (starCPolyC ic c₁ 0 r)) / s) =
        update (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ 0 r) * t r + eval e (starCPolyC ic c₁ 0 r)) / s))
          (lagW3 q) ((eval e (starLPolyC ic c₁ 0 q) * v + eval e (starCPolyC ic c₁ 0 q)) / s) := by
      funext w; unfold vec23
      by_cases hw : w = lagW3 q
      · subst hw; rw [update_self, ite_eq_right (by rw [wt_lagW3_kw]; omega), ite_eq_left (wt_lagW3_kw q),
          lagW3Idx_lagW3_kw]; dsimp only; rw [update_self]
      · rw [update_of_ne hw]
        by_cases h2 : Cube.weight w = 2
        · simp [h2]
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : Cube.weight w = 3
          · rw [ite_eq_left h3, ite_eq_left h3]
            have hne : lagW3Idx w ≠ q := fun h ↦ hw (by rw [← lagW3_lagW3Idx_kw w h3, h])
            dsimp only; rw [update_of_ne hne]
          · simp [h3]
    have hl1 := eval_update_linear_kw (hF_ma (lagW3 q))
      (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ 0 r) * t r + eval e (starCPolyC ic c₁ 0 r)) / s))
      ((eval e (starLPolyC ic c₁ 0 q) * 1 + eval e (starCPolyC ic c₁ 0 q)) / s)
    have hl0 := eval_update_linear_kw (hF_ma (lagW3 q))
      (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ 0 r) * t r + eval e (starCPolyC ic c₁ 0 r)) / s))
      ((eval e (starLPolyC ic c₁ 0 q) * 0 + eval e (starCPolyC ic c₁ 0 q)) / s)
    rw [hu 1, hu 0, hl1, hl0]; ring
  have hsub4_B_eq : sub4 W_B = C a * (X q₁ - X q₂) :=
    MvPolynomial.funext fun t ↦ by rw [hsub4_eval, hBa t]; simp
  have hD (q : Fin 4) (t : Fin 4 → K) (ht : nullPlane c₁ 0 q t) :
      eval t (pderiv q (C a * (X q₁ - X q₂))) * eval t (sub4 W_R) =
        eval t (C a * (X q₁ - X q₂)) * eval t (pderiv q (sub4 W_R)) := by
    rw [← hsub4_B_eq, hsub4_pderiv W_B hWB_ma, hsub4_pderiv W_R hWR_ma, hsub4_eval, hsub4_eval]
    have hw := nullPlane_wronskian_of_cross hic (Or.inl hc₁) hs hWB_ma hWR_ma hcross q (hH1 q) e t ht
    dsimp only at hw; linear_combination (eval e (starLPolyC ic c₁ 0 q) / s) * hw
  have hspan : ∃ α β : K, sub4 W_R = C α * sub4 W_B + C β * topBFormPoly c₁ 0 := by
    rw [hsub4_B_eq]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact nullPlane_span_two_of_t1_sub_t2 hc₁ ha (hsub4_ma W_R hWR_ma) hD
    · exact nullPlane_span_two_of_t0_sub_t3 hc₁ ha (hsub4_ma W_R hWR_ma) hD
  obtain ⟨α, β, hsp⟩ := hspan
  refine ⟨α, β, fun t ↦ ?_⟩
  have hev := congrArg (eval t) hsp
  rwa [hsub4_eval, map_add, map_mul, map_mul, eval_C, eval_C, hsub4_eval, eval_topBFormPoly] at hev

/-- Direct `y`-independence kill for `W_B = C lam * E1Poly` at `c₂ = 0, c₁ ≠ 0` (via center `ic = 0`). -/
theorem ratio_indep_y_of_E1 [CharZero K] {c₁ s lam : K} (hc₁ : c₁ ≠ 0) (hs : s ≠ 0) (hlam : lam ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_eq : W_B = C lam * E1Poly)
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hB_y2_zero : ∀ a b : Fin 4, a ≠ b → ∀ x : Vertex 4 → K, eval x (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)) = 0)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ 0 (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R) :
    ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
  -- 1. Four explicit 0/1 witness points showing H1 holds at `ic = 0` for `E1Poly`!
  have hH1 : ∀ q : Fin 4, ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ 0 q t ∧
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ 0 (fun r ↦ starEtaC 0 e t (miss2Vert m (m.succAbove r))) / s
      eval (vec23 (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q))
        (fun r ↦ ζ (((0 : Fin 5).succAbove q).succAbove r))) W_B ≠ 0 := by
    intro q
    have hval (e : Fin 6 → K) (t : Fin 4 → K) :
        eval (vec23 (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q))
          (fun r ↦ -topBForm c₁ 0 (fun a ↦ starEtaC 0 e t
            (miss2Vert (((0 : Fin 5).succAbove q).succAbove r)
              ((((0 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B =
          lam * ((faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q) 0 -
            faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q) 4) *
            (-topBForm c₁ 0 (fun a ↦ starEtaC 0 e t
              (miss2Vert (((0 : Fin 5).succAbove q).succAbove 1)
                ((((0 : Fin 5).succAbove q).succAbove 1).succAbove a))) / s) -
          (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q) 1 -
            faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q) 5) *
            (-topBForm c₁ 0 (fun a ↦ starEtaC 0 e t
              (miss2Vert (((0 : Fin 5).succAbove q).succAbove 2)
                ((((0 : Fin 5).succAbove q).succAbove 2).succAbove a))) / s)) := by
      rw [hWB_eq, map_mul, eval_C, eval_vec23_E1Poly]
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := fin4_cases q
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨![0, 0, 1, 0, 0, 1], ![0, 0, 1, 0], by simp [nullPlane], ?_⟩
      dsimp only; rw [hval]
      have h0 : faceW2 (starEtaC (K := K) 0 ![0, 0, 1, 0, 0, 1] ![0, 0, 1, 0]) ((0 : Fin 5).succAbove 0) 0 = 0 := by
        rw [show (0 : Fin 5).succAbove 0 = 1 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 1 true (w2Vert4 0)) = some (Sum.inl 0) by decide]
      have h4 : faceW2 (starEtaC (K := K) 0 ![0, 0, 1, 0, 0, 1] ![0, 0, 1, 0]) ((0 : Fin 5).succAbove 0) 4 = 1 := by
        rw [show (0 : Fin 5).succAbove 0 = 1 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 1 true (w2Vert4 4)) = some (Sum.inr 2) by decide]
      have h1 : faceW2 (starEtaC (K := K) 0 ![0, 0, 1, 0, 0, 1] ![0, 0, 1, 0]) ((0 : Fin 5).succAbove 0) 1 = 0 := by
        rw [show (0 : Fin 5).succAbove 0 = 1 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 1 true (w2Vert4 1)) = some (Sum.inl 1) by decide]
      have h5 : faceW2 (starEtaC (K := K) 0 ![0, 0, 1, 0, 0, 1] ![0, 0, 1, 0]) ((0 : Fin 5).succAbove 0) 5 = 0 := by
        rw [show (0 : Fin 5).succAbove 0 = 1 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 1 true (w2Vert4 5)) = some (Sum.inr 1) by decide]
      have hy1 : (fun a : Fin 4 ↦ starEtaC (K := K) 0 ![0, 0, 1, 0, 0, 1] ![0, 0, 1, 0]
            (miss2Vert (((0 : Fin 5).succAbove 0).succAbove 1) ((((0 : Fin 5).succAbove 0).succAbove 1).succAbove a))) =
          ![0, 1, 1, 0] := by
        rw [show ((0 : Fin 5).succAbove 0).succAbove 1 = 2 by decide]
        funext a; unfold starEtaC
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fin4_cases a
        rcases ha with rfl | rfl | rfl | rfl
        · rw [show (2 : Fin 5).succAbove 0 = 0 by decide]; simp [show starIdxC 0 (miss2Vert 2 0) = some (Sum.inr 1) by decide]
        · rw [show (2 : Fin 5).succAbove 1 = 1 by decide]; simp [show starIdxC 0 (miss2Vert 2 1) = some (Sum.inl 5) by decide]
        · rw [show (2 : Fin 5).succAbove 2 = 3 by decide]; simp [show starIdxC 0 (miss2Vert 2 3) = some (Sum.inl 2) by decide]
        · rw [show (2 : Fin 5).succAbove 3 = 4 by decide]; simp [show starIdxC 0 (miss2Vert 2 4) = some (Sum.inl 1) by decide]
      rw [h0, h4, h1, h5, hy1]; simp [topBForm]
      exact ⟨hlam, hc₁, hs⟩
    · refine ⟨![0, 0, 0, 0, 0, 1], ![1, 0, 1, 0], by simp [nullPlane], ?_⟩
      dsimp only; rw [hval]
      have h0 : faceW2 (starEtaC (K := K) 0 ![0, 0, 0, 0, 0, 1] ![1, 0, 1, 0]) ((0 : Fin 5).succAbove 1) 0 = 0 := by
        rw [show (0 : Fin 5).succAbove 1 = 2 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 2 true (w2Vert4 0)) = some (Sum.inl 0) by decide]
      have h4 : faceW2 (starEtaC (K := K) 0 ![0, 0, 0, 0, 0, 1] ![1, 0, 1, 0]) ((0 : Fin 5).succAbove 1) 4 = 1 := by
        rw [show (0 : Fin 5).succAbove 1 = 2 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 2 true (w2Vert4 4)) = some (Sum.inr 2) by decide]
      have h1 : faceW2 (starEtaC (K := K) 0 ![0, 0, 0, 0, 0, 1] ![1, 0, 1, 0]) ((0 : Fin 5).succAbove 1) 1 = 0 := by
        rw [show (0 : Fin 5).succAbove 1 = 2 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 2 true (w2Vert4 1)) = some (Sum.inl 3) by decide]
      have h5 : faceW2 (starEtaC (K := K) 0 ![0, 0, 0, 0, 0, 1] ![1, 0, 1, 0]) ((0 : Fin 5).succAbove 1) 5 = 1 := by
        rw [show (0 : Fin 5).succAbove 1 = 2 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 2 true (w2Vert4 5)) = some (Sum.inr 0) by decide]
      have hy1 : (fun a : Fin 4 ↦ starEtaC (K := K) 0 ![0, 0, 0, 0, 0, 1] ![1, 0, 1, 0]
            (miss2Vert (((0 : Fin 5).succAbove 1).succAbove 1) ((((0 : Fin 5).succAbove 1).succAbove 1).succAbove a))) =
          ![1, 1, 0, 0] := by
        rw [show ((0 : Fin 5).succAbove 1).succAbove 1 = 1 by decide]
        funext a; unfold starEtaC
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fin4_cases a
        rcases ha with rfl | rfl | rfl | rfl
        · rw [show (1 : Fin 5).succAbove 0 = 0 by decide]; simp [show starIdxC 0 (miss2Vert 1 0) = some (Sum.inr 0) by decide]
        · rw [show (1 : Fin 5).succAbove 1 = 2 by decide]; simp [show starIdxC 0 (miss2Vert 1 2) = some (Sum.inl 5) by decide]
        · rw [show (1 : Fin 5).succAbove 2 = 3 by decide]; simp [show starIdxC 0 (miss2Vert 1 3) = some (Sum.inl 4) by decide]
        · rw [show (1 : Fin 5).succAbove 3 = 4 by decide]; simp [show starIdxC 0 (miss2Vert 1 4) = some (Sum.inl 3) by decide]
      have hy2 : (fun a : Fin 4 ↦ starEtaC (K := K) 0 ![0, 0, 0, 0, 0, 1] ![1, 0, 1, 0]
            (miss2Vert (((0 : Fin 5).succAbove 1).succAbove 2) ((((0 : Fin 5).succAbove 1).succAbove 2).succAbove a))) =
          ![1, 0, 0, 0] := by
        rw [show ((0 : Fin 5).succAbove 1).succAbove 2 = 3 by decide]
        funext a; unfold starEtaC
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fin4_cases a
        rcases ha with rfl | rfl | rfl | rfl
        · rw [show (3 : Fin 5).succAbove 0 = 0 by decide]; simp [show starIdxC 0 (miss2Vert 3 0) = some (Sum.inr 2) by decide]
        · rw [show (3 : Fin 5).succAbove 1 = 1 by decide]; simp [show starIdxC 0 (miss2Vert 3 1) = some (Sum.inl 4) by decide]
        · rw [show (3 : Fin 5).succAbove 2 = 2 by decide]; simp [show starIdxC 0 (miss2Vert 3 2) = some (Sum.inl 2) by decide]
        · rw [show (3 : Fin 5).succAbove 3 = 4 by decide]; simp [show starIdxC 0 (miss2Vert 3 4) = some (Sum.inl 0) by decide]
      rw [h0, h4, h1, h5, hy1, hy2]; simp [topBForm]
      exact ⟨hlam, hc₁, hs⟩
    · refine ⟨![0, 0, 0, 0, 1, 1], ![0, 1, 0, 1], by simp [nullPlane], ?_⟩
      dsimp only; rw [hval]
      have h0 : faceW2 (starEtaC (K := K) 0 ![0, 0, 0, 0, 1, 1] ![0, 1, 0, 1]) ((0 : Fin 5).succAbove 2) 0 = 0 := by
        rw [show (0 : Fin 5).succAbove 2 = 3 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 3 true (w2Vert4 0)) = some (Sum.inl 1) by decide]
      have h4 : faceW2 (starEtaC (K := K) 0 ![0, 0, 0, 0, 1, 1] ![0, 1, 0, 1]) ((0 : Fin 5).succAbove 2) 4 = 1 := by
        rw [show (0 : Fin 5).succAbove 2 = 3 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 3 true (w2Vert4 4)) = some (Sum.inr 1) by decide]
      have h1 : faceW2 (starEtaC (K := K) 0 ![0, 0, 0, 0, 1, 1] ![0, 1, 0, 1]) ((0 : Fin 5).succAbove 2) 1 = 0 := by
        rw [show (0 : Fin 5).succAbove 2 = 3 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 3 true (w2Vert4 1)) = some (Sum.inl 3) by decide]
      have h5 : faceW2 (starEtaC (K := K) 0 ![0, 0, 0, 0, 1, 1] ![0, 1, 0, 1]) ((0 : Fin 5).succAbove 2) 5 = 0 := by
        rw [show (0 : Fin 5).succAbove 2 = 3 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 3 true (w2Vert4 5)) = some (Sum.inr 0) by decide]
      have hy1 : (fun a : Fin 4 ↦ starEtaC (K := K) 0 ![0, 0, 0, 0, 1, 1] ![0, 1, 0, 1]
            (miss2Vert (((0 : Fin 5).succAbove 2).succAbove 1) ((((0 : Fin 5).succAbove 2).succAbove 1).succAbove a))) =
          ![0, 1, 1, 0] := by
        rw [show ((0 : Fin 5).succAbove 2).succAbove 1 = 1 by decide]
        funext a; unfold starEtaC
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fin4_cases a
        rcases ha with rfl | rfl | rfl | rfl
        · rw [show (1 : Fin 5).succAbove 0 = 0 by decide]; simp [show starIdxC 0 (miss2Vert 1 0) = some (Sum.inr 0) by decide]
        · rw [show (1 : Fin 5).succAbove 1 = 2 by decide]; simp [show starIdxC 0 (miss2Vert 1 2) = some (Sum.inl 5) by decide]
        · rw [show (1 : Fin 5).succAbove 2 = 3 by decide]; simp [show starIdxC 0 (miss2Vert 1 3) = some (Sum.inl 4) by decide]
        · rw [show (1 : Fin 5).succAbove 3 = 4 by decide]; simp [show starIdxC 0 (miss2Vert 1 4) = some (Sum.inl 3) by decide]
      rw [h0, h4, h1, h5, hy1]; simp [topBForm]
      exact ⟨hlam, hc₁, hs⟩
    · refine ⟨![0, 0, 0, 1, 1, 0], ![0, 1, 0, 0], by simp [nullPlane], ?_⟩
      dsimp only; rw [hval]
      have h0 : faceW2 (starEtaC (K := K) 0 ![0, 0, 0, 1, 1, 0] ![0, 1, 0, 0]) ((0 : Fin 5).succAbove 3) 0 = 0 := by
        rw [show (0 : Fin 5).succAbove 3 = 4 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 4 true (w2Vert4 0)) = some (Sum.inl 2) by decide]
      have h4 : faceW2 (starEtaC (K := K) 0 ![0, 0, 0, 1, 1, 0] ![0, 1, 0, 0]) ((0 : Fin 5).succAbove 3) 4 = 1 := by
        rw [show (0 : Fin 5).succAbove 3 = 4 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 4 true (w2Vert4 4)) = some (Sum.inr 1) by decide]
      have h1 : faceW2 (starEtaC (K := K) 0 ![0, 0, 0, 1, 1, 0] ![0, 1, 0, 0]) ((0 : Fin 5).succAbove 3) 1 = 1 := by
        rw [show (0 : Fin 5).succAbove 3 = 4 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 4 true (w2Vert4 1)) = some (Sum.inl 4) by decide]
      have h5 : faceW2 (starEtaC (K := K) 0 ![0, 0, 0, 1, 1, 0] ![0, 1, 0, 0]) ((0 : Fin 5).succAbove 3) 5 = 0 := by
        rw [show (0 : Fin 5).succAbove 3 = 4 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 0 (Fin.insertNth 4 true (w2Vert4 5)) = some (Sum.inr 0) by decide]
      have hy1 : (fun a : Fin 4 ↦ starEtaC (K := K) 0 ![0, 0, 0, 1, 1, 0] ![0, 1, 0, 0]
            (miss2Vert (((0 : Fin 5).succAbove 3).succAbove 1) ((((0 : Fin 5).succAbove 3).succAbove 1).succAbove a))) =
          ![0, 0, 1, 1] := by
        rw [show ((0 : Fin 5).succAbove 3).succAbove 1 = 1 by decide]
        funext a; unfold starEtaC
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fin4_cases a
        rcases ha with rfl | rfl | rfl | rfl
        · rw [show (1 : Fin 5).succAbove 0 = 0 by decide]; simp [show starIdxC 0 (miss2Vert 1 0) = some (Sum.inr 0) by decide]
        · rw [show (1 : Fin 5).succAbove 1 = 2 by decide]; simp [show starIdxC 0 (miss2Vert 1 2) = some (Sum.inl 5) by decide]
        · rw [show (1 : Fin 5).succAbove 2 = 3 by decide]; simp [show starIdxC 0 (miss2Vert 1 3) = some (Sum.inl 4) by decide]
        · rw [show (1 : Fin 5).succAbove 3 = 4 by decide]; simp [show starIdxC 0 (miss2Vert 1 4) = some (Sum.inl 3) by decide]
      have hy2 : (fun a : Fin 4 ↦ starEtaC (K := K) 0 ![0, 0, 0, 1, 1, 0] ![0, 1, 0, 0]
            (miss2Vert (((0 : Fin 5).succAbove 3).succAbove 2) ((((0 : Fin 5).succAbove 3).succAbove 2).succAbove a))) =
          ![1, 0, 0, 0] := by
        rw [show ((0 : Fin 5).succAbove 3).succAbove 2 = 2 by decide]
        funext a; unfold starEtaC
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fin4_cases a
        rcases ha with rfl | rfl | rfl | rfl
        · rw [show (2 : Fin 5).succAbove 0 = 0 by decide]; simp [show starIdxC 0 (miss2Vert 2 0) = some (Sum.inr 1) by decide]
        · rw [show (2 : Fin 5).succAbove 1 = 1 by decide]; simp [show starIdxC 0 (miss2Vert 2 1) = some (Sum.inl 5) by decide]
        · rw [show (2 : Fin 5).succAbove 2 = 3 by decide]; simp [show starIdxC 0 (miss2Vert 2 3) = some (Sum.inl 2) by decide]
        · rw [show (2 : Fin 5).succAbove 3 = 4 by decide]; simp [show starIdxC 0 (miss2Vert 2 4) = some (Sum.inl 1) by decide]
      rw [h0, h4, h1, h5, hy1, hy2]; simp [topBForm]
      exact ⟨hlam, hc₁, hs⟩
  -- 2. Open set `openE := (X 0 - X 4) * (X 1 - X 5) * ∏ q, starLPolyC 0 c₁ 0 q ≠ 0`!
  let openE : MvPolynomial (Fin 6) K := (X 0 - X 4) * (X 1 - X 5) * ∏ q : Fin 4, starLPolyC 0 c₁ 0 q
  have hopenE_ne : openE ≠ 0 := by
    intro h0
    have hev := congrArg (eval ![1, 1, 0, 2, 0, 0]) h0
    simp [openE, Fin.prod_univ_four, starLPolyC] at hev
    rcases hev with h1 | h1
    · exact hc₁ h1
    · exact hc₁ (by linear_combination -h1)
  have hspan := span_two_of_sub4_lin (Or.inl rfl) hc₁ hs hWB_ma hWR_ma hcross hH1
    (Or.inl ⟨rfl, rfl⟩) hopenE_ne
    (fun e he q ↦ by
      simp only [openE, map_mul, map_prod] at he
      exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he) q (Finset.mem_univ _))
    (fun e he ↦ by
      simp only [openE, map_mul, map_sub, eval_X] at he
      have h04 : e 0 - e 4 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul he)
      have h15 : e 1 - e 5 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul he)
      refine ⟨lam * (c₁ / s) * (e 0 - e 4) * (e 1 - e 5),
        mul_ne_zero (mul_ne_zero (mul_ne_zero hlam (div_ne_zero hc₁ hs)) h04) h15, fun t ↦ ?_⟩
      rw [hWB_eq, map_mul, eval_C, eval_vec23_E1Poly]
      simp only [starLPolyC, starCPolyC, ↓reduceIte, map_sub, map_add, map_mul, map_neg, eval_C, eval_X]
      ring)
  exact ratio_indep_y_of_span_two_w3_le1 (Or.inl rfl) (Or.inl hc₁) hs hWB_ma hWR_ma hB_y2_zero hopenE_ne hspan

/-- Direct `y`-independence kill for `W_B = C lam * E2Poly` at `c₂ = 0, c₁ ≠ 0` (via center `ic = 2`). -/
theorem ratio_indep_y_of_E2 [CharZero K] {c₁ s lam : K} (hc₁ : c₁ ≠ 0) (hs : s ≠ 0) (hlam : lam ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_eq : W_B = C lam * E2Poly)
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hB_y2_zero : ∀ a b : Fin 4, a ≠ b → ∀ x : Vertex 4 → K, eval x (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)) = 0)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ 0 (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R) :
    ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
  have hH1 : ∀ q : Fin 4, ∃ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ 0 q t ∧
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ 0 (fun r ↦ starEtaC 2 e t (miss2Vert m (m.succAbove r))) / s
      eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q))
        (fun r ↦ ζ (((2 : Fin 5).succAbove q).succAbove r))) W_B ≠ 0 := by
    intro q
    have hval (e : Fin 6 → K) (t : Fin 4 → K) :
        eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q))
          (fun r ↦ -topBForm c₁ 0 (fun a ↦ starEtaC 2 e t
            (miss2Vert (((2 : Fin 5).succAbove q).succAbove r)
              ((((2 : Fin 5).succAbove q).succAbove r).succAbove a))) / s)) W_B =
          lam * ((faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q) 0 -
            faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q) 1) *
            (-topBForm c₁ 0 (fun a ↦ starEtaC 2 e t
              (miss2Vert (((2 : Fin 5).succAbove q).succAbove 0)
                ((((2 : Fin 5).succAbove q).succAbove 0).succAbove a))) / s) +
          (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q) 4 -
            faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q) 5) *
            (-topBForm c₁ 0 (fun a ↦ starEtaC 2 e t
              (miss2Vert (((2 : Fin 5).succAbove q).succAbove 3)
                ((((2 : Fin 5).succAbove q).succAbove 3).succAbove a))) / s)) := by
      rw [hWB_eq, map_mul, eval_C, eval_vec23_E2Poly]
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := fin4_cases q
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨![0, 0, 0, 0, 0, 1], ![0, 1, 0, 1], by simp [nullPlane], ?_⟩
      dsimp only; rw [hval]
      have h0 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 0, 0, 1] ![0, 1, 0, 1]) ((2 : Fin 5).succAbove 0) 0 = 0 := by
        rw [show (2 : Fin 5).succAbove 0 = 0 by decide]; unfold faceW2 starEtaC; rw [show starIdxC 2 (Fin.insertNth 0 true (w2Vert4 0)) = some (Sum.inl 0) by decide]; rfl
      have h1 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 0, 0, 1] ![0, 1, 0, 1]) ((2 : Fin 5).succAbove 0) 1 = 1 := by
        rw [show (2 : Fin 5).succAbove 0 = 0 by decide]; unfold faceW2 starEtaC; rw [show starIdxC 2 (Fin.insertNth 0 true (w2Vert4 1)) = some (Sum.inr 3) by decide]; rfl
      have h4 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 0, 0, 1] ![0, 1, 0, 1]) ((2 : Fin 5).succAbove 0) 4 = 0 := by
        rw [show (2 : Fin 5).succAbove 0 = 0 by decide]; unfold faceW2 starEtaC; rw [show starIdxC 2 (Fin.insertNth 0 true (w2Vert4 4)) = some (Sum.inl 2) by decide]; rfl
      have h5 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 0, 0, 1] ![0, 1, 0, 1]) ((2 : Fin 5).succAbove 0) 5 = 1 := by
        rw [show (2 : Fin 5).succAbove 0 = 0 by decide]; unfold faceW2 starEtaC; rw [show starIdxC 2 (Fin.insertNth 0 true (w2Vert4 5)) = some (Sum.inr 1) by decide]; rfl
      have hy0 : (fun a : Fin 4 ↦ starEtaC (K := K) 2 ![0, 0, 0, 0, 0, 1] ![0, 1, 0, 1]
            (miss2Vert (((2 : Fin 5).succAbove 0).succAbove 0) ((((2 : Fin 5).succAbove 0).succAbove 0).succAbove a))) =
          ![1, 1, 0, 0] := by
        rw [show ((2 : Fin 5).succAbove 0).succAbove 0 = 1 by decide]
        funext a; unfold starEtaC
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fin4_cases a
        rcases ha with rfl | rfl | rfl | rfl
        · rw [show (1 : Fin 5).succAbove 0 = 0 by decide]; simp [show starIdxC 2 (miss2Vert 1 0) = some (Sum.inl 5) by decide]
        · rw [show (1 : Fin 5).succAbove 1 = 2 by decide]; simp [show starIdxC 2 (miss2Vert 1 2) = some (Sum.inr 1) by decide]
        · rw [show (1 : Fin 5).succAbove 2 = 3 by decide]; simp [show starIdxC 2 (miss2Vert 1 3) = some (Sum.inl 2) by decide]
        · rw [show (1 : Fin 5).succAbove 3 = 4 by decide]; simp [show starIdxC 2 (miss2Vert 1 4) = some (Sum.inl 1) by decide]
      have hy3 : (fun a : Fin 4 ↦ starEtaC (K := K) 2 ![0, 0, 0, 0, 0, 1] ![0, 1, 0, 1]
            (miss2Vert (((2 : Fin 5).succAbove 0).succAbove 3) ((((2 : Fin 5).succAbove 0).succAbove 3).succAbove a))) =
          ![0, 0, 1, 0] := by
        rw [show ((2 : Fin 5).succAbove 0).succAbove 3 = 4 by decide]
        funext a; unfold starEtaC
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fin4_cases a
        rcases ha with rfl | rfl | rfl | rfl
        · rw [show (4 : Fin 5).succAbove 0 = 0 by decide]; simp [show starIdxC 2 (miss2Vert 4 0) = some (Sum.inl 3) by decide]
        · rw [show (4 : Fin 5).succAbove 1 = 1 by decide]; simp [show starIdxC 2 (miss2Vert 4 1) = some (Sum.inl 1) by decide]
        · rw [show (4 : Fin 5).succAbove 2 = 2 by decide]; simp [show starIdxC 2 (miss2Vert 4 2) = some (Sum.inr 3) by decide]
        · rw [show (4 : Fin 5).succAbove 3 = 3 by decide]; simp [show starIdxC 2 (miss2Vert 4 3) = some (Sum.inl 0) by decide]
      rw [h0, h1, h4, h5, hy0, hy3]; simp [topBForm]
      exact ⟨hlam, hc₁, hs⟩
    · refine ⟨![0, 0, 0, 1, 0, 1], ![0, 0, 0, 1], by simp [nullPlane], ?_⟩
      dsimp only; rw [hval]
      have h0 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 1, 0, 1] ![0, 0, 0, 1]) ((2 : Fin 5).succAbove 1) 0 = 0 := by
        rw [show (2 : Fin 5).succAbove 1 = 1 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 2 (Fin.insertNth 1 true (w2Vert4 0)) = some (Sum.inl 0) by decide]
      have h1 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 1, 0, 1] ![0, 0, 0, 1]) ((2 : Fin 5).succAbove 1) 1 = 1 := by
        rw [show (2 : Fin 5).succAbove 1 = 1 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 2 (Fin.insertNth 1 true (w2Vert4 1)) = some (Sum.inr 3) by decide]
      have h4 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 1, 0, 1] ![0, 0, 0, 1]) ((2 : Fin 5).succAbove 1) 4 = 0 := by
        rw [show (2 : Fin 5).succAbove 1 = 1 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 2 (Fin.insertNth 1 true (w2Vert4 4)) = some (Sum.inl 4) by decide]
      have h5 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 1, 0, 1] ![0, 0, 0, 1]) ((2 : Fin 5).succAbove 1) 5 = 0 := by
        rw [show (2 : Fin 5).succAbove 1 = 1 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 2 (Fin.insertNth 1 true (w2Vert4 5)) = some (Sum.inr 0) by decide]
      have hy0 : (fun a : Fin 4 ↦ starEtaC (K := K) 2 ![0, 0, 0, 1, 0, 1] ![0, 0, 0, 1]
            (miss2Vert (((2 : Fin 5).succAbove 1).succAbove 0) ((((2 : Fin 5).succAbove 1).succAbove 0).succAbove a))) =
          ![1, 0, 0, 1] := by
        rw [show ((2 : Fin 5).succAbove 1).succAbove 0 = 0 by decide]
        funext a; unfold starEtaC
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fin4_cases a
        rcases ha with rfl | rfl | rfl | rfl
        · rw [show (0 : Fin 5).succAbove 0 = 1 by decide]; simp [show starIdxC 2 (miss2Vert 0 1) = some (Sum.inl 5) by decide]
        · rw [show (0 : Fin 5).succAbove 1 = 2 by decide]; simp [show starIdxC 2 (miss2Vert 0 2) = some (Sum.inr 0) by decide]
        · rw [show (0 : Fin 5).succAbove 2 = 3 by decide]; simp [show starIdxC 2 (miss2Vert 0 3) = some (Sum.inl 4) by decide]
        · rw [show (0 : Fin 5).succAbove 3 = 4 by decide]; simp [show starIdxC 2 (miss2Vert 0 4) = some (Sum.inl 3) by decide]
      rw [h0, h1, h4, h5, hy0]; simp [topBForm]
      exact ⟨hlam, hc₁, hs⟩
    · refine ⟨![0, 0, 0, 1, 0, 1], ![0, 1, 0, 1], by simp [nullPlane], ?_⟩
      dsimp only; rw [hval]
      have h0 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 1, 0, 1] ![0, 1, 0, 1]) ((2 : Fin 5).succAbove 2) 0 = 1 := by
        rw [show (2 : Fin 5).succAbove 2 = 3 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 2 (Fin.insertNth 3 true (w2Vert4 0)) = some (Sum.inr 3) by decide]
      have h1 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 1, 0, 1] ![0, 1, 0, 1]) ((2 : Fin 5).succAbove 2) 1 = 0 := by
        rw [show (2 : Fin 5).succAbove 2 = 3 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 2 (Fin.insertNth 3 true (w2Vert4 1)) = some (Sum.inl 1) by decide]
      have h4 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 1, 0, 1] ![0, 1, 0, 1]) ((2 : Fin 5).succAbove 2) 4 = 0 := by
        rw [show (2 : Fin 5).succAbove 2 = 3 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 2 (Fin.insertNth 3 true (w2Vert4 4)) = some (Sum.inr 0) by decide]
      have h5 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 1, 0, 1] ![0, 1, 0, 1]) ((2 : Fin 5).succAbove 2) 5 = 1 := by
        rw [show (2 : Fin 5).succAbove 2 = 3 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 2 (Fin.insertNth 3 true (w2Vert4 5)) = some (Sum.inl 5) by decide]
      have hy0 : (fun a : Fin 4 ↦ starEtaC (K := K) 2 ![0, 0, 0, 1, 0, 1] ![0, 1, 0, 1]
            (miss2Vert (((2 : Fin 5).succAbove 2).succAbove 0) ((((2 : Fin 5).succAbove 2).succAbove 0).succAbove a))) =
          ![1, 0, 0, 1] := by
        rw [show ((2 : Fin 5).succAbove 2).succAbove 0 = 0 by decide]
        funext a; unfold starEtaC
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fin4_cases a
        rcases ha with rfl | rfl | rfl | rfl
        · rw [show (0 : Fin 5).succAbove 0 = 1 by decide]; simp [show starIdxC 2 (miss2Vert 0 1) = some (Sum.inl 5) by decide]
        · rw [show (0 : Fin 5).succAbove 1 = 2 by decide]; simp [show starIdxC 2 (miss2Vert 0 2) = some (Sum.inr 0) by decide]
        · rw [show (0 : Fin 5).succAbove 2 = 3 by decide]; simp [show starIdxC 2 (miss2Vert 0 3) = some (Sum.inl 4) by decide]
        · rw [show (0 : Fin 5).succAbove 3 = 4 by decide]; simp [show starIdxC 2 (miss2Vert 0 4) = some (Sum.inl 3) by decide]
      have hy3 : (fun a : Fin 4 ↦ starEtaC (K := K) 2 ![0, 0, 0, 1, 0, 1] ![0, 1, 0, 1]
            (miss2Vert (((2 : Fin 5).succAbove 2).succAbove 3) ((((2 : Fin 5).succAbove 2).succAbove 3).succAbove a))) =
          ![1, 0, 1, 0] := by
        rw [show ((2 : Fin 5).succAbove 2).succAbove 3 = 4 by decide]
        funext a; unfold starEtaC
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fin4_cases a
        rcases ha with rfl | rfl | rfl | rfl
        · rw [show (4 : Fin 5).succAbove 0 = 0 by decide]; simp [show starIdxC 2 (miss2Vert 4 0) = some (Sum.inl 3) by decide]
        · rw [show (4 : Fin 5).succAbove 1 = 1 by decide]; simp [show starIdxC 2 (miss2Vert 4 1) = some (Sum.inl 1) by decide]
        · rw [show (4 : Fin 5).succAbove 2 = 2 by decide]; simp [show starIdxC 2 (miss2Vert 4 2) = some (Sum.inr 3) by decide]
        · rw [show (4 : Fin 5).succAbove 3 = 3 by decide]; simp [show starIdxC 2 (miss2Vert 4 3) = some (Sum.inl 0) by decide]
      rw [h0, h1, h4, h5, hy0, hy3]; simp [topBForm]
      exact ⟨hlam, hc₁, hs⟩
    · refine ⟨![0, 0, 0, 0, 0, 1], ![1, 0, 1, 0], by simp [nullPlane], ?_⟩
      dsimp only; rw [hval]
      have h0 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 0, 0, 1] ![1, 0, 1, 0]) ((2 : Fin 5).succAbove 3) 0 = 1 := by
        rw [show (2 : Fin 5).succAbove 3 = 4 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 2 (Fin.insertNth 4 true (w2Vert4 0)) = some (Sum.inr 2) by decide]
      have h1 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 0, 0, 1] ![1, 0, 1, 0]) ((2 : Fin 5).succAbove 3) 1 = 0 := by
        rw [show (2 : Fin 5).succAbove 3 = 4 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 2 (Fin.insertNth 4 true (w2Vert4 1)) = some (Sum.inl 2) by decide]
      have h4 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 0, 0, 1] ![1, 0, 1, 0]) ((2 : Fin 5).succAbove 3) 4 = 1 := by
        rw [show (2 : Fin 5).succAbove 3 = 4 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 2 (Fin.insertNth 4 true (w2Vert4 4)) = some (Sum.inr 0) by decide]
      have h5 : faceW2 (starEtaC (K := K) 2 ![0, 0, 0, 0, 0, 1] ![1, 0, 1, 0]) ((2 : Fin 5).succAbove 3) 5 = 1 := by
        rw [show (2 : Fin 5).succAbove 3 = 4 by decide]; unfold faceW2 starEtaC; simp [show starIdxC 2 (Fin.insertNth 4 true (w2Vert4 5)) = some (Sum.inl 5) by decide]
      have hy0 : (fun a : Fin 4 ↦ starEtaC (K := K) 2 ![0, 0, 0, 0, 0, 1] ![1, 0, 1, 0]
            (miss2Vert (((2 : Fin 5).succAbove 3).succAbove 0) ((((2 : Fin 5).succAbove 3).succAbove 0).succAbove a))) =
          ![1, 1, 0, 0] := by
        rw [show ((2 : Fin 5).succAbove 3).succAbove 0 = 0 by decide]
        funext a; unfold starEtaC
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fin4_cases a
        rcases ha with rfl | rfl | rfl | rfl
        · rw [show (0 : Fin 5).succAbove 0 = 1 by decide]; simp [show starIdxC 2 (miss2Vert 0 1) = some (Sum.inl 5) by decide]
        · rw [show (0 : Fin 5).succAbove 1 = 2 by decide]; simp [show starIdxC 2 (miss2Vert 0 2) = some (Sum.inr 0) by decide]
        · rw [show (0 : Fin 5).succAbove 2 = 3 by decide]; simp [show starIdxC 2 (miss2Vert 0 3) = some (Sum.inl 4) by decide]
        · rw [show (0 : Fin 5).succAbove 3 = 4 by decide]; simp [show starIdxC 2 (miss2Vert 0 4) = some (Sum.inl 3) by decide]
      rw [h0, h1, h4, h5, hy0]; simp [topBForm]
      exact ⟨hlam, hc₁, hs⟩
  let openE : MvPolynomial (Fin 6) K := (X 0 - X 1) * (X 4 - X 5) * ∏ q : Fin 4, starLPolyC 2 c₁ 0 q
  have hopenE_ne : openE ≠ 0 := by
    intro h0
    have hev := congrArg (eval ![0, 1, 2, 0, 1, 0]) h0
    simp [openE, Fin.prod_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide] at hev
    exact hc₁ hev
  have hspan := span_two_of_sub4_lin (Or.inr (Or.inl rfl)) hc₁ hs hWB_ma hWR_ma hcross hH1
    (Or.inr ⟨rfl, rfl⟩) hopenE_ne
    (fun e he q ↦ by
      simp only [openE, map_mul, map_prod] at he
      exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he) q (Finset.mem_univ _))
    (fun e he ↦ by
      simp only [openE, map_mul, map_sub, eval_X] at he
      have h01 : e 0 - e 1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul he)
      have h45 : e 4 - e 5 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul he)
      refine ⟨lam * (c₁ / s) * (e 0 - e 1) * (e 4 - e 5),
        mul_ne_zero (mul_ne_zero (mul_ne_zero hlam (div_ne_zero hc₁ hs)) h01) h45, fun t ↦ ?_⟩
      rw [hWB_eq, map_mul, eval_C, eval_vec23_E2Poly]
      simp only [starLPolyC, starCPolyC, show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte,
        map_sub, map_add, map_mul, map_neg, eval_C, eval_X]
      ring)
  exact ratio_indep_y_of_span_two_w3_le1 (Or.inr (Or.inl rfl)) (Or.inl hc₁) hs hWB_ma hWR_ma hB_y2_zero hopenE_ne hspan

/-! ### Section 2. Weighted-Degree-3 Decomposition & Universal Missing-`e` `H1`-Failure Lemma -/

/-- The `(k, r)` coefficient `a_{k, r}` of `e_k * y_r` in `W_B`. -/
def yCoeff3 (W_B : MvPolynomial (Vertex 4) K) (k : Fin 6) (r : Fin 4) : K :=
  W_B.coeff (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 r) 1)

/-- Decomposition of any multiaffine homogeneous weighted-degree-3 polynomial `W_B` on `vec23 e y`:
`W_B(e, y) = W_B(e, 0) + ∑_{k : Fin 6} ∑_{r : Fin 4} yCoeff3 W_B k r * e k * y r`. -/
theorem eval_vec23_wDeg3 {W_B : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 3)
    (e : Fin 6 → K) (y : Fin 4 → K) :
    eval (vec23 e y) W_B =
      eval (vec23 e 0) W_B + ∑ k : Fin 6, ∑ r : Fin 4, yCoeff3 W_B k r * e k * y r := by
  have hdisj (d : Vertex 4 →₀ ℕ) (hd : d ∈ W_B.support) :
      w3Deg d = 0 ∨ (∃ k : Fin 6, ∃ r : Fin 4, d = Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 r) 1) := by
    have hdeg3 := (hWB_supp d hd).2
    have h23 := (hWB_supp d hd).1
    unfold wDeg23 at hdeg3
    by_cases hw3 : w3Deg d = 0
    · exact Or.inl hw3
    · right
      have hw3_eq1 : w3Deg d = 1 := by omega
      have hw2_eq1 : w2Deg d = 1 := by omega
      have hdv1 (v : Vertex 4) (hv : v ∈ d.support) : d v = 1 := by
        have hle := (monomial_le_degreeOf v hd).trans (hWB_ma v)
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega
      have hex2 : ∃ v₂ ∈ d.support, Cube.weight v₂ = 2 := by
        by_contra hnone; push Not at hnone
        have : w2Deg d = 0 := Finset.sum_eq_zero fun v hv ↦ by
          by_contra hne; exact hnone v (Finsupp.mem_support_iff.mpr hne) (Finset.mem_filter.mp hv).2
        omega
      have hex3 : ∃ v₃ ∈ d.support, Cube.weight v₃ = 3 := by
        by_contra hnone; push Not at hnone
        have : w3Deg d = 0 := Finset.sum_eq_zero fun v hv ↦ by
          by_contra hne; exact hnone v (Finsupp.mem_support_iff.mpr hne) (Finset.mem_filter.mp hv).2
        omega
      obtain ⟨v₂, hv2m, hv2w⟩ := hex2
      obtain ⟨v₃, hv3m, hv3w⟩ := hex3
      refine ⟨w2Idx4 v₂, lagW3Idx v₃, ?_⟩
      rw [w2Vert4_w2Idx4_kw v₂ hv2w, lagW3_lagW3Idx_kw v₃ hv3w]
      have hne23 : v₂ ≠ v₃ := fun h ↦ by rw [h, hv3w] at hv2w; omega
      ext w
      by_cases hw2 : w = v₂
      · subst hw2; rw [hdv1 _ hv2m, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne23, add_zero]
      · by_cases hw3' : w = v₃
        · subst hw3'; rw [hdv1 _ hv3m, Finsupp.add_apply, Finsupp.single_eq_of_ne hne23.symm, Finsupp.single_eq_same, zero_add]
        · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hw2, Finsupp.single_eq_of_ne hw3', add_zero]
          by_contra hdw
          have hwm : w ∈ d.support := Finsupp.mem_support_iff.mpr hdw
          rcases h23 w hwm with hww2 | hww3
          · have hsum2 : d v₂ + d w ≤ w2Deg d := by
              unfold w2Deg
              have hsub : ({v₂, w} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun v ↦ Cube.weight v = 2) := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
              calc d v₂ + d w = ∑ x ∈ ({v₂, w} : Finset (Vertex 4)), d x := by rw [Finset.sum_pair (Ne.symm hw2)]
                _ ≤ ∑ x ∈ Finset.univ.filter (fun v ↦ Cube.weight v = 2), d x :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
            rw [hdv1 v₂ hv2m, hdv1 w hwm] at hsum2; omega
          · have hsum3 : d v₃ + d w ≤ w3Deg d := by
              unfold w3Deg
              have hsub : ({v₃, w} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun v ↦ Cube.weight v = 3) := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
              calc d v₃ + d w = ∑ x ∈ ({v₃, w} : Finset (Vertex 4)), d x := by rw [Finset.sum_pair (Ne.symm hw3')]
                _ ≤ ∑ x ∈ Finset.univ.filter (fun v ↦ Cube.weight v = 3), d x :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
            rw [hdv1 v₃ hv3m, hdv1 w hwm] at hsum3; omega
  have hev_diff : eval (vec23 e y) W_B - eval (vec23 e 0) W_B =
      ∑ d ∈ W_B.support, (eval (vec23 e y) (monomial d (W_B.coeff d)) - eval (vec23 e 0) (monomial d (W_B.coeff d))) := by
    conv_lhs => rw [W_B.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  have hterm (d : Vertex 4 →₀ ℕ) (hd : d ∈ W_B.support) :
      eval (vec23 e y) (monomial d (W_B.coeff d)) - eval (vec23 e 0) (monomial d (W_B.coeff d)) =
        if ∃ p : Fin 6 × Fin 4, d = Finsupp.single (w2Vert4 p.1) 1 + Finsupp.single (lagW3 p.2) 1
        then eval (vec23 e y) (monomial d (W_B.coeff d)) else 0 := by
    rcases hdisj d hd with hw3_0 | ⟨k, r, rfl⟩
    · have hno : ¬ ∃ p : Fin 6 × Fin 4, d = Finsupp.single (w2Vert4 p.1) 1 + Finsupp.single (lagW3 p.2) 1 := by
        rintro ⟨⟨k, r⟩, rfl⟩
        let m : Vertex 4 →₀ ℕ := Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 r) 1
        have h1 : 1 ≤ w3Deg m := by
          unfold w3Deg
          calc 1 ≤ m (lagW3 r) := by simp [m]
            _ ≤ _ := Finset.single_le_sum (f := fun v ↦ m v)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, wt_lagW3_kw r⟩)
        change w3Deg m = 0 at hw3_0; omega
      rw [ite_eq_right hno]
      have heq_m : eval (vec23 e y) (monomial d (W_B.coeff d)) = eval (vec23 e 0) (monomial d (W_B.coeff d)) := by
        rw [eval_monomial, eval_monomial]; congr 1
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hv2 : Cube.weight v = 2 := by
          rcases (hWB_supp d hd).1 v hv with h2 | h3
          · exact h2
          · exfalso
            have hle : d v ≤ w3Deg d := Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
            have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega
        simp [vec23, hv2]
      rw [heq_m, sub_self]
    · rw [ite_eq_left ⟨(k, r), rfl⟩]
      have hne23 : w2Vert4 k ≠ lagW3 r := fun h ↦ by
        have := congrArg Cube.weight h; rw [wt_w2Vert4_kw, wt_lagW3_kw] at this; omega
      have h0_ev : eval (vec23 e 0) (monomial (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 r) 1)
          (W_B.coeff (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 r) 1))) = 0 := by
        rw [eval_monomial, Finsupp.prod]
        have hmem : lagW3 r ∈ (Finsupp.single (w2Vert4 k) 1 + Finsupp.single (lagW3 r) 1).support := by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
        rw [Finset.prod_eq_zero hmem]
        · simp
        · simp [vec23, wt_lagW3_kw, show (3 : ℕ) ≠ 2 by omega]
      rw [h0_ev, sub_zero]
  have hphi_inj : Function.Injective (fun p : Fin 6 × Fin 4 ↦ Finsupp.single (w2Vert4 p.1) 1 + Finsupp.single (lagW3 p.2) 1) := by
    rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ h
    have hne (k : Fin 6) (r : Fin 4) : w2Vert4 k ≠ lagW3 r := fun h0 ↦ by
      have := congrArg Cube.weight h0; rw [wt_w2Vert4_kw, wt_lagW3_kw] at this; omega
    have hk : k₁ = k₂ := by
      have h1 := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (w2Vert4 k₁)) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (hne k₁ r₁),
        Finsupp.single_eq_of_ne (hne k₁ r₂), add_zero] at h1
      by_contra hne_k
      have hne_v : w2Vert4 k₁ ≠ w2Vert4 k₂ := fun hv ↦ hne_k (by
        have := congrArg w2Idx4 hv; rwa [w2Idx4_w2Vert4_kw, w2Idx4_w2Vert4_kw] at this)
      rw [Finsupp.single_eq_of_ne hne_v] at h1; omega
    have hr : r₁ = r₂ := by
      have h1 := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (lagW3 r₁)) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (hne k₁ r₁).symm,
        Finsupp.single_eq_of_ne (hne k₂ r₁).symm, zero_add] at h1
      by_contra hne_r
      have hne_v : lagW3 r₁ ≠ lagW3 r₂ := fun hv ↦ hne_r (by
        have := congrArg lagW3Idx hv; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this)
      rw [Finsupp.single_eq_of_ne hne_v] at h1; omega
    exact Prod.ext hk hr
  have hprod_eval (p : Fin 6 × Fin 4) :
      eval (vec23 e y) (monomial (Finsupp.single (w2Vert4 p.1) 1 + Finsupp.single (lagW3 p.2) 1)
        (W_B.coeff (Finsupp.single (w2Vert4 p.1) 1 + Finsupp.single (lagW3 p.2) 1))) =
      yCoeff3 W_B p.1 p.2 * e p.1 * y p.2 := by
    have hne23 : w2Vert4 p.1 ≠ lagW3 p.2 := fun h ↦ by
      have := congrArg Cube.weight h; rw [wt_w2Vert4_kw, wt_lagW3_kw] at this; omega
    rw [eval_monomial, Finsupp.prod]
    have hsup : (Finsupp.single (w2Vert4 p.1) 1 + Finsupp.single (lagW3 p.2) 1).support =
        {w2Vert4 p.1, lagW3 p.2} := by
      ext v; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : v = w2Vert4 p.1
      · subst h1; simp [Finsupp.single_eq_of_ne hne23]
      · by_cases h2 : v = lagW3 p.2
        · subst h2; simp [Finsupp.single_eq_of_ne hne23.symm]
        · simp [h1, h2]
    rw [hsup, Finset.prod_pair hne23]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne23,
      Finsupp.single_eq_of_ne hne23.symm, add_zero, zero_add, pow_one, vec23, wt_w2Vert4_kw,
      wt_lagW3_kw, w2Idx4_w2Vert4_kw, lagW3Idx_lagW3_kw, ↓reduceIte, show (3 : ℕ) ≠ 2 by omega, yCoeff3]
    ring
  have hsum_eq :
      eval (vec23 e y) W_B - eval (vec23 e 0) W_B =
        ∑ k : Fin 6, ∑ r : Fin 4, yCoeff3 W_B k r * e k * y r := by
    rw [hev_diff, Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    let φ : Fin 6 × Fin 4 → (Vertex 4 →₀ ℕ) := fun p ↦ Finsupp.single (w2Vert4 p.1) 1 + Finsupp.single (lagW3 p.2) 1
    have hsub : W_B.support.filter (fun d ↦ ∃ p : Fin 6 × Fin 4, d = φ p) ⊆ Finset.univ.image φ := by
      intro d hd; obtain ⟨_, p, rfl⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
    rw [Finset.sum_subset hsub (fun d hd_im hnot ↦ by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd_im
      by_cases hm : φ p ∈ W_B.support
      · exact absurd (Finset.mem_filter.mpr ⟨hm, p, rfl⟩) hnot
      · have h0 : W_B.coeff (φ p) = 0 := notMem_support_iff.mp hm
        rw [h0, monomial_zero, map_zero])]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hphi_inj h), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ hprod_eval (k, r)
  linear_combination hsum_eq

/-- If `W_B` is multiaffine homogeneous of weighted degree 3 and `e` vanishes outside `{i, j}`,
then the pure-`e` cubic part `eval (vec23 e 0) W_B = 0`! -/
theorem eval_vec23_zero_of_two_support {W_B : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 3)
    {i j : Fin 6} {e : Fin 6 → K} (he : ∀ k : Fin 6, k ≠ i → k ≠ j → e k = 0) :
    eval (vec23 e 0) W_B = 0 := by
  rw [W_B.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [eval_monomial, Finsupp.prod]
  by_cases hw3 : ∃ v ∈ d.support, Cube.weight v = 3
  · obtain ⟨v, hv, hv3⟩ := hw3
    rw [Finset.prod_eq_zero hv]
    · simp
    · simp [vec23, hv3, show (3 : ℕ) ≠ 2 by omega, zero_pow (Finsupp.mem_support_iff.mp hv)]
  · push Not at hw3
    have hall2 : ∀ v ∈ d.support, Cube.weight v = 2 := fun v hv ↦ (hWB_supp d hd).1 v hv |>.resolve_right (hw3 v hv)
    have hw3_0 : w3Deg d = 0 := Finset.sum_eq_zero fun v hv ↦ by
      by_contra hne; exact hw3 v (Finsupp.mem_support_iff.mpr hne) (Finset.mem_filter.mp hv).2
    have hw2_3 : w2Deg d = 3 := by have := (hWB_supp d hd).2; unfold wDeg23 at this; omega
    have hdv1 (v : Vertex 4) (hv : v ∈ d.support) : d v = 1 := by
      have hle := (monomial_le_degreeOf v hd).trans (hWB_ma v)
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega
    have hcard3 : d.support.card = 3 := by
      have hsum : ∑ v ∈ d.support, d v = 3 := by
        rw [← hw2_3]; unfold w2Deg
        exact Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall2 v hv⟩)
          (fun v _ hnot ↦ Finsupp.notMem_support_iff.mp hnot)
      rw [Finset.sum_congr rfl hdv1, Finset.sum_const, smul_eq_mul, mul_one] at hsum; exact hsum
    have hex_out : ∃ v ∈ d.support, v ≠ w2Vert4 i ∧ v ≠ w2Vert4 j := by
      by_contra hall; push Not at hall
      have hsub : d.support ⊆ {w2Vert4 i, w2Vert4 j} := by
        intro v hv; by_cases h1 : v = w2Vert4 i
        · simp [h1]
        · simp [hall v hv h1]
      have hle := (Finset.card_le_card hsub).trans (Finset.card_le_two)
      omega
    obtain ⟨v, hv, hvi, hvj⟩ := hex_out
    have hki : w2Idx4 v ≠ i := fun h ↦ hvi (by rw [← h, w2Vert4_w2Idx4_kw v (hall2 v hv)])
    have hkj : w2Idx4 v ≠ j := fun h ↦ hvj (by rw [← h, w2Vert4_w2Idx4_kw v (hall2 v hv)])
    rw [Finset.prod_eq_zero hv]
    · simp
    · simp [vec23, hall2 v hv, he (w2Idx4 v) hki hkj, zero_pow (Finsupp.mem_support_iff.mp hv)]

/-- `yCoeff3 W_B = 0` iff every `lagW3` partial derivative of `W_B` vanishes. -/
theorem exists_yCoeff3_ne_zero_of_pderiv_ne [Infinite K] {W_B : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 3)
    (hhy : ∃ q : Fin 4, pderiv (lagW3 q) W_B ≠ 0) :
    ∃ (k : Fin 6) (r : Fin 4), yCoeff3 W_B k r ≠ 0 := by
  by_contra hall; push Not at hall
  obtain ⟨q, hq⟩ := hhy
  apply hq
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_zero]
  have hpd_ev : eval x (pderiv (lagW3 q) W_B) =
      eval (update x (lagW3 q) 1) W_B - eval (update x (lagW3 q) 0) W_B := by
    have h1 := eval_update_linear_kw (hWB_ma (lagW3 q)) x 1; linear_combination -h1
  have hev_vec (z : Vertex 4 → K) :
      eval z W_B = eval (vec23 (fun k ↦ z (w2Vert4 k)) (fun r ↦ z (lagW3 r))) W_B := by
    rw [W_B.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    dsimp only; congr 1; unfold vec23
    rcases (hWB_supp d hd).1 v hv with h2 | h3
    · rw [ite_eq_left h2]; dsimp only; rw [w2Vert4_w2Idx4_kw v h2]
    · rw [ite_eq_right (by omega : Cube.weight v ≠ 2), ite_eq_left h3]; dsimp only; rw [lagW3_lagW3Idx_kw v h3]
  have he_eq : (fun k : Fin 6 ↦ update x (lagW3 q) 1 (w2Vert4 k)) =
      (fun k : Fin 6 ↦ update x (lagW3 q) 0 (w2Vert4 k)) := by
    funext k
    have hne : w2Vert4 k ≠ lagW3 q := fun h ↦ by
      have := congrArg Cube.weight h; rw [wt_w2Vert4_kw, wt_lagW3_kw] at this; omega
    rw [update_of_ne hne, update_of_ne hne]
  rw [hpd_ev, hev_vec (update x (lagW3 q) 1), hev_vec (update x (lagW3 q) 0), he_eq]
  have h1 := eval_vec23_wDeg3 hWB_ma hWB_supp (fun k ↦ update x (lagW3 q) 0 (w2Vert4 k)) (fun r ↦ update x (lagW3 q) 1 (lagW3 r))
  have h0 := eval_vec23_wDeg3 hWB_ma hWB_supp (fun k ↦ update x (lagW3 q) 0 (w2Vert4 k)) (fun r ↦ update x (lagW3 q) 0 (lagW3 r))
  rw [h1, h0]; simp [hall]

/-- Clean division-free proportionality of a 3-vector `(x, y, z)` to `(v₀, v₁, v₂)`. -/
def _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 (v₀ v₁ v₂ x y z : K) : Prop :=
  v₁ * x = v₀ * y ∧ v₂ * x = v₀ * z ∧ v₂ * y = v₁ * z

private theorem prop3_of_ortho {v₀ v₁ v₂ x y z : K}
    (h : ∀ a b c : K, v₀ * a + v₁ * b + v₂ * c = 0 → x * a + y * b + z * c = 0) :
    _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 v₀ v₁ v₂ x y z := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := h v₁ (-v₀) 0 (by ring); linear_combination h1
  · have h2 := h v₂ 0 (-v₀) (by ring); linear_combination h2
  · have h3 := h 0 v₂ (-v₁) (by ring); linear_combination h3

/-- If `a₀ u₀ + a₁ u₁ + a₂ u₂ + b` times `α₀ u₀ + α₁ u₁ + α₂ u₂ + β` vanishes for all `u : Fin 3 → K`
over an infinite field and `(α₀, α₁, α₂) ≠ (0, 0, 0)`, then `a₀ = a₁ = a₂ = b = 0`! -/
private theorem lin3_eq_zero_of_mul_lin3_eq_zero [Infinite K]
    {a₀ a₁ a₂ b α₀ α₁ α₂ β : K}
    (hα : α₀ ≠ 0 ∨ α₁ ≠ 0 ∨ α₂ ≠ 0)
    (hmul : ∀ u₀ u₁ u₂ : K, (a₀ * u₀ + a₁ * u₁ + a₂ * u₂ + b) * (α₀ * u₀ + α₁ * u₁ + α₂ * u₂ + β) = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ b = 0 := by
  let P : MvPolynomial (Fin 3) K := C a₀ * X 0 + C a₁ * X 1 + C a₂ * X 2 + C b
  let Q : MvPolynomial (Fin 3) K := C α₀ * X 0 + C α₁ * X 1 + C α₂ * X 2 + C β
  have hPQ : P * Q = 0 := MvPolynomial.funext fun u ↦ by
    simp only [P, Q, map_mul, map_add, eval_C, eval_X, map_zero]
    exact hmul (u 0) (u 1) (u 2)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have ev0 := congrArg (eval ![0, 0, 0]) h0
    have ev1 := congrArg (eval ![1, 0, 0]) h0
    have ev2 := congrArg (eval ![0, 1, 0]) h0
    have ev3 := congrArg (eval ![0, 0, 1]) h0
    simp [Q] at ev0 ev1 ev2 ev3
    rcases hα with h | h | h
    · exact h (by linear_combination ev1 - ev0)
    · exact h (by linear_combination ev2 - ev0)
    · exact h (by linear_combination ev3 - ev0)
  have hP0 : P = 0 := (mul_eq_zero.mp hPQ).resolve_right hQ_ne
  have ev0 := congrArg (eval ![0, 0, 0]) hP0
  have ev1 := congrArg (eval ![1, 0, 0]) hP0
  have ev2 := congrArg (eval ![0, 1, 0]) hP0
  have ev3 := congrArg (eval ![0, 0, 1]) hP0
  simp [P] at ev0 ev1 ev2 ev3
  exact ⟨by linear_combination ev1 - ev0, by linear_combination ev2 - ev0,
    by linear_combination ev3 - ev0, by linear_combination ev0⟩

/-- Exact linear consequences on `a = yCoeff3 W_B` of `H1(ic, q)` failure for `ic ∈ {0, 2, 4}`! -/
def H1Conseq0 (c₁ c₂ : K) (q : Fin 4) (a : Fin 6 → Fin 4 → K) : Prop :=
  ∀ r : Fin 4, r ≠ 0 →
    a 0 r = 0 ∧ a 1 r = 0 ∧ a 2 r = 0 ∧
    match q with
    | 0 => _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 (-(c₁ + c₂)) c₂ c₁ (a 3 r) (a 4 r) (a 5 r)
    | 1 => _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₂ (-(c₁ + c₂)) c₁ (a 3 r) (a 4 r) (a 5 r)
    | 2 => _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₁ (-(c₁ + c₂)) c₂ (a 3 r) (a 4 r) (a 5 r)
    | 3 => _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₁ c₂ (-(c₁ + c₂)) (a 3 r) (a 4 r) (a 5 r)

def H1Conseq2 (c₁ c₂ : K) (q : Fin 4) (a : Fin 6 → Fin 4 → K) : Prop :=
  match q with
  | 0 => ∀ r : Fin 4, r ≠ 1 → a 0 r = 0 ∧ a 3 r = 0 ∧ a 4 r = 0 ∧
      _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 (-(c₁ + c₂)) c₂ c₁ (a 1 r) (a 2 r) (a 5 r)
  | 1 => ∀ r : Fin 4, r ≠ 1 → a 0 r = 0 ∧ a 3 r = 0 ∧ a 4 r = 0 ∧
      _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₂ (-(c₁ + c₂)) c₁ (a 1 r) (a 2 r) (a 5 r)
  | 2 => ∀ r : Fin 4, r ≠ 2 → a 1 r = 0 ∧ a 3 r = 0 ∧ a 5 r = 0 ∧
      _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₁ (-(c₁ + c₂)) c₂ (a 0 r) (a 2 r) (a 4 r)
  | 3 => ∀ r : Fin 4, r ≠ 2 → a 1 r = 0 ∧ a 3 r = 0 ∧ a 5 r = 0 ∧
      _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₁ c₂ (-(c₁ + c₂)) (a 0 r) (a 2 r) (a 4 r)

def H1Conseq4 (c₁ c₂ : K) (q : Fin 4) (a : Fin 6 → Fin 4 → K) : Prop :=
  ∀ r : Fin 4, r ≠ 3 →
    a 2 r = 0 ∧ a 4 r = 0 ∧ a 5 r = 0 ∧
    match q with
    | 0 => _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 (-(c₁ + c₂)) c₂ c₁ (a 0 r) (a 1 r) (a 3 r)
    | 1 => _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₂ (-(c₁ + c₂)) c₁ (a 0 r) (a 1 r) (a 3 r)
    | 2 => _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₁ (-(c₁ + c₂)) c₂ (a 0 r) (a 1 r) (a 3 r)
    | 3 => _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₁ c₂ (-(c₁ + c₂)) (a 0 r) (a 1 r) (a 3 r)

/-- Master missing-`e` subtraction lemma: given a face `ic.succAbove q` where `m : Fin 6` is absent from
`faceW2` and appears only in slot `r` of `ζ` with nonzero linear dependence on the 3 present `e`-slots,
`H1(ic, q)` failure forces the 3 present-slot coefficients of `a · r` to vanish AND the 3 `t`-slot
coefficients to annihilate `nullPlane c₁ c₂ q`! -/
private theorem h1_missing_e_extract [Infinite K]
    {ic : Fin 5} {q r : Fin 4} {m : Fin 6}
    {c₁ c₂ s : K} (hs : s ≠ 0)
    {W_B : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 3)
    (hH1_fail : ∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
      eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
        (fun r' ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t
          (miss2Vert ((ic.succAbove q).succAbove r') (((ic.succAbove q).succAbove r').succAbove a))) / s)) W_B = 0)
    {s₀ s₁ s₂ u₀ u₁ u₂ : Fin 6} {p₀ p₁ p₂ : Fin 6} {t₀ t₁ t₂ : Fin 4}
    (hface : ∀ (e : Fin 6 → K) (t : Fin 4 → K),
      ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC ic e t) (ic.succAbove q) k =
        yCoeff3 W_B s₀ r * e p₀ + yCoeff3 W_B s₁ r * e p₁ + yCoeff3 W_B s₂ r * e p₂ +
        (yCoeff3 W_B u₀ r * t t₀ + yCoeff3 W_B u₁ r * t t₁ + yCoeff3 W_B u₂ r * t t₂))
    (hface_indep : ∀ (e : Fin 6 → K) (t : Fin 4 → K),
      faceW2 (starEtaC ic (update e m 1) t) (ic.succAbove q) =
      faceW2 (starEtaC ic (update e m 0) t) (ic.succAbove q))
    (hother_indep : ∀ (e : Fin 6 → K) (t : Fin 4 → K) (r' : Fin 4), r' ≠ r →
      (fun a : Fin 4 ↦ starEtaC ic (update e m 1) t
        (miss2Vert ((ic.succAbove q).succAbove r') (((ic.succAbove q).succAbove r').succAbove a))) =
      (fun a : Fin 4 ↦ starEtaC ic (update e m 0) t
        (miss2Vert ((ic.succAbove q).succAbove r') (((ic.succAbove q).succAbove r').succAbove a))))
    (hp_ne_m : p₀ ≠ m ∧ p₁ ≠ m ∧ p₂ ≠ m)
    (hp_dist : p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂)
    {α₀ α₁ α₂ : K} (hα : α₀ ≠ 0 ∨ α₁ ≠ 0 ∨ α₂ ≠ 0)
    (hdiff : ∀ (t : Fin 4 → K), ∃ β : K, ∀ (e : Fin 6 → K),
      (-topBForm c₁ c₂ (fun a ↦ starEtaC ic (update e m 1) t
          (miss2Vert ((ic.succAbove q).succAbove r) (((ic.succAbove q).succAbove r).succAbove a))) -
       -topBForm c₁ c₂ (fun a ↦ starEtaC ic (update e m 0) t
          (miss2Vert ((ic.succAbove q).succAbove r) (((ic.succAbove q).succAbove r).succAbove a)))) =
        α₀ * e p₀ + α₁ * e p₁ + α₂ * e p₂ + β) :
    yCoeff3 W_B s₀ r = 0 ∧ yCoeff3 W_B s₁ r = 0 ∧ yCoeff3 W_B s₂ r = 0 ∧
    (∀ t : Fin 4 → K, nullPlane c₁ c₂ q t →
      yCoeff3 W_B u₀ r * t t₀ + yCoeff3 W_B u₁ r * t t₁ + yCoeff3 W_B u₂ r * t t₂ = 0) := by
  have hmain (t : Fin 4 → K) (ht : nullPlane c₁ c₂ q t) :
      yCoeff3 W_B s₀ r = 0 ∧ yCoeff3 W_B s₁ r = 0 ∧ yCoeff3 W_B s₂ r = 0 ∧
      yCoeff3 W_B u₀ r * t t₀ + yCoeff3 W_B u₁ r * t t₁ + yCoeff3 W_B u₂ r * t t₂ = 0 := by
    obtain ⟨β, hβ⟩ := hdiff t
    refine lin3_eq_zero_of_mul_lin3_eq_zero (β := β) hα fun v₀ v₁ v₂ ↦ ?_
    let e : Fin 6 → K := fun k ↦ if k = p₀ then v₀ else if k = p₁ then v₁ else if k = p₂ then v₂ else 0
    have he0 : e p₀ = v₀ := by simp [e]
    have he1 : e p₁ = v₁ := by simp [e, hp_dist.1.symm]
    have he2 : e p₂ = v₂ := by simp [e, hp_dist.2.1.symm, hp_dist.2.2.symm]
    have h1 := hH1_fail (update e m 1) t ht
    have h0 := hH1_fail (update e m 0) t ht
    rw [eval_vec23_wDeg3 hWB_ma hWB_supp] at h1 h0
    rw [hface_indep e t] at h1
    have hsub : ∑ k : Fin 6, ∑ r' : Fin 4, yCoeff3 W_B k r' *
        faceW2 (starEtaC ic (update e m 0) t) (ic.succAbove q) k *
        ((-topBForm c₁ c₂ (fun a ↦ starEtaC ic (update e m 1) t
            (miss2Vert ((ic.succAbove q).succAbove r') (((ic.succAbove q).succAbove r').succAbove a))) / s) -
         (-topBForm c₁ c₂ (fun a ↦ starEtaC ic (update e m 0) t
            (miss2Vert ((ic.succAbove q).succAbove r') (((ic.succAbove q).succAbove r').succAbove a))) / s)) = 0 := by
      have h10 : (∑ k : Fin 6, ∑ r' : Fin 4, yCoeff3 W_B k r' *
            faceW2 (starEtaC ic (update e m 0) t) (ic.succAbove q) k *
            (-topBForm c₁ c₂ (fun a ↦ starEtaC ic (update e m 1) t
              (miss2Vert ((ic.succAbove q).succAbove r') (((ic.succAbove q).succAbove r').succAbove a))) / s)) -
          (∑ k : Fin 6, ∑ r' : Fin 4, yCoeff3 W_B k r' *
            faceW2 (starEtaC ic (update e m 0) t) (ic.succAbove q) k *
            (-topBForm c₁ c₂ (fun a ↦ starEtaC ic (update e m 0) t
              (miss2Vert ((ic.succAbove q).succAbove r') (((ic.succAbove q).succAbove r').succAbove a))) / s)) = 0 := by
        linear_combination h1 - h0
      refine Eq.trans ?_ h10
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r' _ ↦ by rw [mul_sub]
    have hcollapse : ∑ k : Fin 6, ∑ r' : Fin 4, yCoeff3 W_B k r' *
        faceW2 (starEtaC ic (update e m 0) t) (ic.succAbove q) k *
        ((-topBForm c₁ c₂ (fun a ↦ starEtaC ic (update e m 1) t
            (miss2Vert ((ic.succAbove q).succAbove r') (((ic.succAbove q).succAbove r').succAbove a))) / s) -
         (-topBForm c₁ c₂ (fun a ↦ starEtaC ic (update e m 0) t
            (miss2Vert ((ic.succAbove q).succAbove r') (((ic.succAbove q).succAbove r').succAbove a))) / s)) =
        (∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC ic (update e m 0) t) (ic.succAbove q) k) *
        ((α₀ * v₀ + α₁ * v₁ + α₂ * v₂ + β) / s) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · have hβe := hβ e; rw [he0, he1, he2] at hβe
        congr 1; rw [← sub_div, hβe]
      · intro r' _ hr'; rw [hother_indep e t r' hr', sub_self, mul_zero]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hcollapse, hface (update e m 0) t] at hsub
    rw [update_of_ne hp_ne_m.1, update_of_ne hp_ne_m.2.1, update_of_ne hp_ne_m.2.2, he0, he1, he2] at hsub
    have hmul' : ((yCoeff3 W_B s₀ r * v₀ + yCoeff3 W_B s₁ r * v₁ + yCoeff3 W_B s₂ r * v₂ +
        (yCoeff3 W_B u₀ r * t t₀ + yCoeff3 W_B u₁ r * t t₁ + yCoeff3 W_B u₂ r * t t₂)) *
        (α₀ * v₀ + α₁ * v₁ + α₂ * v₂ + β)) / s = 0 := by
      linear_combination hsub
    exact (div_eq_zero_iff.mp hmul').resolve_right hs
  have h0 := hmain 0 (nullPlane_const c₁ c₂ 0 q)
  exact ⟨h0.1, h0.2.1, h0.2.2.1, fun t ht ↦ (hmain t ht).2.2.2⟩

private theorem nondeg_pair_ne {c₁ c₂ : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    (-c₂ ≠ 0 ∨ c₁ + c₂ ≠ 0) ∧ (-c₁ ≠ 0 ∨ c₁ + c₂ ≠ 0) ∧ (-c₁ ≠ 0 ∨ -c₂ ≠ 0) ∧
    (c₁ + c₂ ≠ 0 ∨ -c₂ ≠ 0) ∧ (c₁ + c₂ ≠ 0 ∨ -c₁ ≠ 0) ∧ (-c₂ ≠ 0 ∨ -c₁ ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : c₂ = 0
    · right; rw [h, add_zero]; exact hc.resolve_right (not_not.mpr h)
    · left; exact neg_ne_zero.mpr h
  · by_cases h : c₁ = 0
    · right; rw [h, zero_add]; exact hc.resolve_left (not_not.mpr h)
    · left; exact neg_ne_zero.mpr h
  · exact hc.imp neg_ne_zero.mpr neg_ne_zero.mpr
  · by_cases h : c₂ = 0
    · left; rw [h, add_zero]; exact hc.resolve_right (not_not.mpr h)
    · right; exact neg_ne_zero.mpr h
  · by_cases h : c₁ = 0
    · left; rw [h, zero_add]; exact hc.resolve_left (not_not.mpr h)
    · right; exact neg_ne_zero.mpr h
  · exact hc.symm.imp neg_ne_zero.mpr neg_ne_zero.mpr

-- Fast decidable helper for `faceW2` and `starIdxC` missing-`e` independence across all 12 `(ic, q)`!
private theorem faceW2_update_eq_of_starIdxC {ic face : Fin 5} {m : Fin 6}
    (h : ∀ k : Fin 6, starIdxC ic (Fin.insertNth face true (w2Vert4 k)) ≠ some (Sum.inl m))
    (e : Fin 6 → K) (t : Fin 4 → K) :
    faceW2 (starEtaC ic (update e m 1) t) face = faceW2 (starEtaC ic (update e m 0) t) face := by
  funext k; unfold faceW2 starEtaC
  have hk := h k
  cases hidx : starIdxC ic (Fin.insertNth face true (w2Vert4 k)) with
  | none => rfl
  | some x => cases x with
    | inl k' =>
      have hne : k' ≠ m := fun heq ↦ hk (by rw [hidx, heq])
      simp [update_of_ne hne]
    | inr q' => rfl

private theorem lower_update_eq_of_starIdxC {ic face : Fin 5} {r' : Fin 4} {m : Fin 6}
    (h : ∀ a : Fin 4, starIdxC ic (miss2Vert (face.succAbove r') ((face.succAbove r').succAbove a)) ≠ some (Sum.inl m))
    (e : Fin 6 → K) (t : Fin 4 → K) :
    (fun a : Fin 4 ↦ starEtaC ic (update e m 1) t (miss2Vert (face.succAbove r') ((face.succAbove r').succAbove a))) =
    (fun a : Fin 4 ↦ starEtaC ic (update e m 0) t (miss2Vert (face.succAbove r') ((face.succAbove r').succAbove a))) := by
  funext a; unfold starEtaC
  have ha := h a
  cases hidx : starIdxC ic (miss2Vert (face.succAbove r') ((face.succAbove r').succAbove a)) with
  | none => rfl
  | some x => cases x with
    | inl k' =>
      have hne : k' ≠ m := fun heq ↦ ha (by rw [hidx, heq])
      simp [update_of_ne hne]
    | inr q' => rfl

private theorem starEtaC_lower4_eq (ic face : Fin 5) (r : Fin 4) (e : Fin 6 → K) (t : Fin 4 → K)
    (f : Fin 4 → Option (Sum (Fin 6) (Fin 4)))
    (hf : ∀ a : Fin 4, starIdxC ic (miss2Vert (face.succAbove r) ((face.succAbove r).succAbove a)) = f a) :
    (fun a : Fin 4 ↦ starEtaC ic e t (miss2Vert (face.succAbove r) ((face.succAbove r).succAbove a))) =
      fun a ↦ match f a with | some (Sum.inl k) => e k | some (Sum.inr q) => t q | none => 0 := by
  funext a; unfold starEtaC; rw [hf a]; cases f a with | none => rfl | some x => cases x <;> rfl

private theorem starEtaC_faceW2_eq (ic face : Fin 5) (e : Fin 6 → K) (t : Fin 4 → K)
    (f : Fin 6 → Option (Sum (Fin 6) (Fin 4)))
    (hf : ∀ k : Fin 6, starIdxC ic (Fin.insertNth face true (w2Vert4 k)) = f k) :
    faceW2 (starEtaC ic e t) face =
      fun k ↦ match f k with | some (Sum.inl k') => e k' | some (Sum.inr q) => t q | none => 0 := by
  funext k; unfold faceW2 starEtaC; rw [hf k]; cases f k with | none => rfl | some x => cases x <;> rfl

/-- `H1(0, q)` failure implies `H1Conseq0 c₁ c₂ q (yCoeff3 W_B)` for EVERY `(c₁, c₂) ≠ (0, 0)`. -/
theorem h1_fail_ic0 [Infinite K] {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 3)
    {q : Fin 4}
    (hfail : ∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
      eval (vec23 (faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove q))
        (fun r' ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 0 e t
          (miss2Vert (((0 : Fin 5).succAbove q).succAbove r') ((((0 : Fin 5).succAbove q).succAbove r').succAbove a))) / s)) W_B = 0) :
    H1Conseq0 c₁ c₂ q (yCoeff3 W_B) := by
  have hnp := nondeg_pair_ne hc
  intro r hr
  have h123 : r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp_all
  -- Helper: convert `nullPlane c₁ c₂ q` vanishing into `_p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3`!
  have htoProp (x y z : K) :
      match q with
      | 0 => (∀ t : Fin 4 → K, nullPlane c₁ c₂ 0 t → x * t 3 + y * t 2 + z * t 1 = 0) →
          _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 (-(c₁ + c₂)) c₂ c₁ x y z
      | 1 => (∀ t : Fin 4 → K, nullPlane c₁ c₂ 1 t → x * t 3 + y * t 2 + z * t 0 = 0) →
          _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₂ (-(c₁ + c₂)) c₁ x y z
      | 2 => (∀ t : Fin 4 → K, nullPlane c₁ c₂ 2 t → x * t 3 + y * t 1 + z * t 0 = 0) →
          _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₁ (-(c₁ + c₂)) c₂ x y z
      | 3 => (∀ t : Fin 4 → K, nullPlane c₁ c₂ 3 t → x * t 2 + y * t 1 + z * t 0 = 0) →
          _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₁ c₂ (-(c₁ + c₂)) x y z := by
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := fin4_cases q
    rcases hq with rfl | rfl | rfl | rfl
    · exact fun h ↦ prop3_of_ortho fun a b c habc ↦ h ![0, c, b, a] (by simp [nullPlane]; linear_combination habc)
    · exact fun h ↦ prop3_of_ortho fun a b c habc ↦ h ![c, 0, b, a] (by simp [nullPlane]; linear_combination habc)
    · exact fun h ↦ prop3_of_ortho fun a b c habc ↦ h ![c, b, 0, a] (by simp [nullPlane]; linear_combination habc)
    · exact fun h ↦ prop3_of_ortho fun a b c habc ↦ h ![c, b, a, 0] (by simp [nullPlane]; linear_combination habc)
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := fin4_cases q
  rcases hq with rfl | rfl | rfl | rfl
  · have hfw (e : Fin 6 → K) (t : Fin 4 → K) :
        ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove 0) k =
          yCoeff3 W_B 0 r * e 0 + yCoeff3 W_B 1 r * e 1 + yCoeff3 W_B 2 r * e 2 +
          (yCoeff3 W_B 3 r * t 3 + yCoeff3 W_B 4 r * t 2 + yCoeff3 W_B 5 r * t 1) := by
      rw [show (0 : Fin 5).succAbove 0 = 1 by decide, starEtaC_faceW2_eq 0 1 e t ![some (Sum.inl 0), some (Sum.inl 1), some (Sum.inl 2),
        some (Sum.inr 3), some (Sum.inr 2), some (Sum.inr 1)] (by decide), Fin.sum_univ_six]; simp; ring
    rcases h123 with rfl | rfl | rfl
    · have hex := h1_missing_e_extract (ic := 0) (q := 0) (r := 1) (m := 5) (p₀ := 0) (p₁ := 1) (p₂ := 2)
        (s₀ := 0) (s₁ := 1) (s₂ := 2) (u₀ := 3) (u₁ := 4) (u₂ := 5) (t₀ := 3) (t₁ := 2) (t₂ := 1)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₀ := 0) (Or.inr hnp.1) fun t ↦ ⟨-c₁ * t 1, fun e ↦ by
          rw [show (0 : Fin 5).succAbove 0 = 1 by decide, starEtaC_lower4_eq 0 1 1 (update e 5 1) t ![some (Sum.inr 1), some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1)] (by decide),
            starEtaC_lower4_eq 0 1 1 (update e 5 0) t ![some (Sum.inr 1), some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 0) (q := 0) (r := 2) (m := 4) (p₀ := 0) (p₁ := 1) (p₂ := 2)
        (s₀ := 0) (s₁ := 1) (s₂ := 2) (u₀ := 3) (u₁ := 4) (u₂ := 5) (t₀ := 3) (t₁ := 2) (t₂ := 1)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₁ := 0) (hnp.1.imp id Or.inr) fun t ↦ ⟨-c₁ * t 2, fun e ↦ by
          rw [show (0 : Fin 5).succAbove 0 = 1 by decide, starEtaC_lower4_eq 0 1 2 (update e 4 1) t ![some (Sum.inr 2), some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0)] (by decide),
            starEtaC_lower4_eq 0 1 2 (update e 4 0) t ![some (Sum.inr 2), some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 0) (q := 0) (r := 3) (m := 3) (p₀ := 0) (p₁ := 1) (p₂ := 2)
        (s₀ := 0) (s₁ := 1) (s₂ := 2) (u₀ := 3) (u₁ := 4) (u₂ := 5) (t₀ := 3) (t₁ := 2) (t₂ := 1)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₂ := 0) (hnp.1.imp id Or.inl) fun t ↦ ⟨-c₁ * t 3, fun e ↦ by
          rw [show (0 : Fin 5).succAbove 0 = 1 by decide, starEtaC_lower4_eq 0 1 3 (update e 3 1) t ![some (Sum.inr 3), some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0)] (by decide),
            starEtaC_lower4_eq 0 1 3 (update e 3 0) t ![some (Sum.inr 3), some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
  · have hfw (e : Fin 6 → K) (t : Fin 4 → K) :
        ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove 1) k =
          yCoeff3 W_B 0 r * e 0 + yCoeff3 W_B 1 r * e 3 + yCoeff3 W_B 2 r * e 4 +
          (yCoeff3 W_B 3 r * t 3 + yCoeff3 W_B 4 r * t 2 + yCoeff3 W_B 5 r * t 0) := by
      rw [show (0 : Fin 5).succAbove 1 = 2 by decide, starEtaC_faceW2_eq 0 2 e t ![some (Sum.inl 0), some (Sum.inl 3), some (Sum.inl 4),
        some (Sum.inr 3), some (Sum.inr 2), some (Sum.inr 0)] (by decide), Fin.sum_univ_six]; simp; ring
    rcases h123 with rfl | rfl | rfl
    · have hex := h1_missing_e_extract (ic := 0) (q := 1) (r := 1) (m := 5) (p₀ := 0) (p₁ := 3) (p₂ := 4)
        (s₀ := 0) (s₁ := 1) (s₂ := 2) (u₀ := 3) (u₁ := 4) (u₂ := 5) (t₀ := 3) (t₁ := 2) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₀ := 0) (Or.inr hnp.1) fun t ↦ ⟨-c₁ * t 0, fun e ↦ by
          rw [show (0 : Fin 5).succAbove 1 = 2 by decide, starEtaC_lower4_eq 0 2 1 (update e 5 1) t ![some (Sum.inr 0), some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3)] (by decide),
            starEtaC_lower4_eq 0 2 1 (update e 5 0) t ![some (Sum.inr 0), some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 0) (q := 1) (r := 2) (m := 2) (p₀ := 0) (p₁ := 3) (p₂ := 4)
        (s₀ := 0) (s₁ := 1) (s₂ := 2) (u₀ := 3) (u₁ := 4) (u₂ := 5) (t₀ := 3) (t₁ := 2) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₁ := 0) (hnp.2.1.imp id Or.inr) fun t ↦ ⟨-c₂ * t 2, fun e ↦ by
          rw [show (0 : Fin 5).succAbove 1 = 2 by decide, starEtaC_lower4_eq 0 2 2 (update e 2 1) t ![some (Sum.inr 2), some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0)] (by decide),
            starEtaC_lower4_eq 0 2 2 (update e 2 0) t ![some (Sum.inr 2), some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 0) (q := 1) (r := 3) (m := 1) (p₀ := 0) (p₁ := 3) (p₂ := 4)
        (s₀ := 0) (s₁ := 1) (s₂ := 2) (u₀ := 3) (u₁ := 4) (u₂ := 5) (t₀ := 3) (t₁ := 2) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₂ := 0) (hnp.2.1.imp id Or.inl) fun t ↦ ⟨-c₂ * t 3, fun e ↦ by
          rw [show (0 : Fin 5).succAbove 1 = 2 by decide, starEtaC_lower4_eq 0 2 3 (update e 1 1) t ![some (Sum.inr 3), some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0)] (by decide),
            starEtaC_lower4_eq 0 2 3 (update e 1 0) t ![some (Sum.inr 3), some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
  · have hfw (e : Fin 6 → K) (t : Fin 4 → K) :
        ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove 2) k =
          yCoeff3 W_B 0 r * e 1 + yCoeff3 W_B 1 r * e 3 + yCoeff3 W_B 2 r * e 5 +
          (yCoeff3 W_B 3 r * t 3 + yCoeff3 W_B 4 r * t 1 + yCoeff3 W_B 5 r * t 0) := by
      rw [show (0 : Fin 5).succAbove 2 = 3 by decide, starEtaC_faceW2_eq 0 3 e t ![some (Sum.inl 1), some (Sum.inl 3), some (Sum.inl 5),
        some (Sum.inr 3), some (Sum.inr 1), some (Sum.inr 0)] (by decide), Fin.sum_univ_six]; simp; ring
    rcases h123 with rfl | rfl | rfl
    · have hex := h1_missing_e_extract (ic := 0) (q := 2) (r := 1) (m := 4) (p₀ := 1) (p₁ := 3) (p₂ := 5)
        (s₀ := 0) (s₁ := 1) (s₂ := 2) (u₀ := 3) (u₁ := 4) (u₂ := 5) (t₀ := 3) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₀ := 0) (Or.inr hnp.2.1) fun t ↦ ⟨-c₂ * t 0, fun e ↦ by
          rw [show (0 : Fin 5).succAbove 2 = 3 by decide, starEtaC_lower4_eq 0 3 1 (update e 4 1) t ![some (Sum.inr 0), some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3)] (by decide),
            starEtaC_lower4_eq 0 3 1 (update e 4 0) t ![some (Sum.inr 0), some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 0) (q := 2) (r := 2) (m := 2) (p₀ := 1) (p₁ := 3) (p₂ := 5)
        (s₀ := 0) (s₁ := 1) (s₂ := 2) (u₀ := 3) (u₁ := 4) (u₂ := 5) (t₀ := 3) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₁ := 0) (hnp.2.1.imp id Or.inr) fun t ↦ ⟨-c₂ * t 1, fun e ↦ by
          rw [show (0 : Fin 5).succAbove 2 = 3 by decide, starEtaC_lower4_eq 0 3 2 (update e 2 1) t ![some (Sum.inr 1), some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1)] (by decide),
            starEtaC_lower4_eq 0 3 2 (update e 2 0) t ![some (Sum.inr 1), some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 0) (q := 2) (r := 3) (m := 0) (p₀ := 1) (p₁ := 3) (p₂ := 5)
        (s₀ := 0) (s₁ := 1) (s₂ := 2) (u₀ := 3) (u₁ := 4) (u₂ := 5) (t₀ := 3) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₂ := 0) (hnp.2.2.1.imp id Or.inl) fun t ↦ ⟨(c₁ + c₂) * t 3, fun e ↦ by
          rw [show (0 : Fin 5).succAbove 2 = 3 by decide, starEtaC_lower4_eq 0 3 3 (update e 0 1) t ![some (Sum.inr 3), some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0)] (by decide),
            starEtaC_lower4_eq 0 3 3 (update e 0 0) t ![some (Sum.inr 3), some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
  · have hfw (e : Fin 6 → K) (t : Fin 4 → K) :
        ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC 0 e t) ((0 : Fin 5).succAbove 3) k =
          yCoeff3 W_B 0 r * e 2 + yCoeff3 W_B 1 r * e 4 + yCoeff3 W_B 2 r * e 5 +
          (yCoeff3 W_B 3 r * t 2 + yCoeff3 W_B 4 r * t 1 + yCoeff3 W_B 5 r * t 0) := by
      rw [show (0 : Fin 5).succAbove 3 = 4 by decide, starEtaC_faceW2_eq 0 4 e t ![some (Sum.inl 2), some (Sum.inl 4), some (Sum.inl 5),
        some (Sum.inr 2), some (Sum.inr 1), some (Sum.inr 0)] (by decide), Fin.sum_univ_six]; simp; ring
    rcases h123 with rfl | rfl | rfl
    · have hex := h1_missing_e_extract (ic := 0) (q := 3) (r := 1) (m := 3) (p₀ := 2) (p₁ := 4) (p₂ := 5)
        (s₀ := 0) (s₁ := 1) (s₂ := 2) (u₀ := 3) (u₁ := 4) (u₂ := 5) (t₀ := 2) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₀ := 0) (Or.inr hnp.2.2.1) fun t ↦ ⟨(c₁ + c₂) * t 0, fun e ↦ by
          rw [show (0 : Fin 5).succAbove 3 = 4 by decide, starEtaC_lower4_eq 0 4 1 (update e 3 1) t ![some (Sum.inr 0), some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3)] (by decide),
            starEtaC_lower4_eq 0 4 1 (update e 3 0) t ![some (Sum.inr 0), some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 0) (q := 3) (r := 2) (m := 1) (p₀ := 2) (p₁ := 4) (p₂ := 5)
        (s₀ := 0) (s₁ := 1) (s₂ := 2) (u₀ := 3) (u₁ := 4) (u₂ := 5) (t₀ := 2) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₁ := 0) (hnp.2.2.1.imp id Or.inr) fun t ↦ ⟨(c₁ + c₂) * t 1, fun e ↦ by
          rw [show (0 : Fin 5).succAbove 3 = 4 by decide, starEtaC_lower4_eq 0 4 2 (update e 1 1) t ![some (Sum.inr 1), some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1)] (by decide),
            starEtaC_lower4_eq 0 4 2 (update e 1 0) t ![some (Sum.inr 1), some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 0) (q := 3) (r := 3) (m := 0) (p₀ := 2) (p₁ := 4) (p₂ := 5)
        (s₀ := 0) (s₁ := 1) (s₂ := 2) (u₀ := 3) (u₁ := 4) (u₂ := 5) (t₀ := 2) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₂ := 0) (hnp.2.2.1.imp id Or.inl) fun t ↦ ⟨(c₁ + c₂) * t 2, fun e ↦ by
          rw [show (0 : Fin 5).succAbove 3 = 4 by decide, starEtaC_lower4_eq 0 4 3 (update e 0 1) t ![some (Sum.inr 2), some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0)] (by decide),
            starEtaC_lower4_eq 0 4 3 (update e 0 0) t ![some (Sum.inr 2), some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩

/-- `H1(2, q)` failure implies `H1Conseq2 c₁ c₂ q (yCoeff3 W_B)` for EVERY `(c₁, c₂) ≠ (0, 0)`. -/
theorem h1_fail_ic2 [Infinite K] {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 3)
    {q : Fin 4}
    (hfail : ∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
      eval (vec23 (faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove q))
        (fun r' ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 2 e t
          (miss2Vert (((2 : Fin 5).succAbove q).succAbove r') ((((2 : Fin 5).succAbove q).succAbove r').succAbove a))) / s)) W_B = 0) :
    H1Conseq2 c₁ c₂ q (yCoeff3 W_B) := by
  have hnp := nondeg_pair_ne hc
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := fin4_cases q
  rcases hq with rfl | rfl | rfl | rfl
  · intro r hr
    have hr023 : r = 0 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp_all
    have hfw (e : Fin 6 → K) (t : Fin 4 → K) :
        ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove 0) k =
          yCoeff3 W_B 0 r * e 0 + yCoeff3 W_B 3 r * e 1 + yCoeff3 W_B 4 r * e 2 +
          (yCoeff3 W_B 1 r * t 3 + yCoeff3 W_B 2 r * t 2 + yCoeff3 W_B 5 r * t 1) := by
      rw [show (2 : Fin 5).succAbove 0 = 0 by decide, starEtaC_faceW2_eq 2 0 e t ![some (Sum.inl 0), some (Sum.inr 3), some (Sum.inr 2),
        some (Sum.inl 1), some (Sum.inl 2), some (Sum.inr 1)] (by decide), Fin.sum_univ_six]; simp; ring
    have hto (x y z : K) (h : ∀ t, nullPlane c₁ c₂ 0 t → x * t 3 + y * t 2 + z * t 1 = 0) :
        _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 (-(c₁ + c₂)) c₂ c₁ x y z :=
      prop3_of_ortho fun a b c habc ↦ h ![0, c, b, a] (by simp [nullPlane]; linear_combination habc)
    rcases hr023 with rfl | rfl | rfl
    · have hex := h1_missing_e_extract (ic := 2) (q := 0) (r := 0) (m := 5) (p₀ := 0) (p₁ := 1) (p₂ := 2)
        (s₀ := 0) (s₁ := 3) (s₂ := 4) (u₀ := 1) (u₁ := 2) (u₂ := 5) (t₀ := 3) (t₁ := 2) (t₂ := 1)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₀ := 0) (Or.inr hnp.2.2.2.1) fun t ↦ ⟨-c₁ * t 1, fun e ↦ by
          rw [show (2 : Fin 5).succAbove 0 = 0 by decide, starEtaC_lower4_eq 2 0 0 (update e 5 1) t ![some (Sum.inl 5), some (Sum.inr 1), some (Sum.inl 2), some (Sum.inl 1)] (by decide),
            starEtaC_lower4_eq 2 0 0 (update e 5 0) t ![some (Sum.inl 5), some (Sum.inr 1), some (Sum.inl 2), some (Sum.inl 1)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hto _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 2) (q := 0) (r := 2) (m := 4) (p₀ := 0) (p₁ := 1) (p₂ := 2)
        (s₀ := 0) (s₁ := 3) (s₂ := 4) (u₀ := 1) (u₁ := 2) (u₂ := 5) (t₀ := 3) (t₁ := 2) (t₂ := 1)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₁ := 0) (hnp.2.2.2.2.1.imp id Or.inr) fun t ↦ ⟨-c₂ * t 2, fun e ↦ by
          rw [show (2 : Fin 5).succAbove 0 = 0 by decide, starEtaC_lower4_eq 2 0 2 (update e 4 1) t ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inr 2), some (Sum.inl 0)] (by decide),
            starEtaC_lower4_eq 2 0 2 (update e 4 0) t ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inr 2), some (Sum.inl 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hto _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 2) (q := 0) (r := 3) (m := 3) (p₀ := 0) (p₁ := 1) (p₂ := 2)
        (s₀ := 0) (s₁ := 3) (s₂ := 4) (u₀ := 1) (u₁ := 2) (u₂ := 5) (t₀ := 3) (t₁ := 2) (t₂ := 1)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₂ := 0) (hnp.2.2.2.2.1.imp id Or.inl) fun t ↦ ⟨-c₂ * t 3, fun e ↦ by
          rw [show (2 : Fin 5).succAbove 0 = 0 by decide, starEtaC_lower4_eq 2 0 3 (update e 3 1) t ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inr 3), some (Sum.inl 0)] (by decide),
            starEtaC_lower4_eq 2 0 3 (update e 3 0) t ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inr 3), some (Sum.inl 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hto _ _ _ hex.2.2.2⟩
  · intro r hr
    have hr023 : r = 0 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp_all
    have hfw (e : Fin 6 → K) (t : Fin 4 → K) :
        ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove 1) k =
          yCoeff3 W_B 0 r * e 0 + yCoeff3 W_B 3 r * e 3 + yCoeff3 W_B 4 r * e 4 +
          (yCoeff3 W_B 1 r * t 3 + yCoeff3 W_B 2 r * t 2 + yCoeff3 W_B 5 r * t 0) := by
      rw [show (2 : Fin 5).succAbove 1 = 1 by decide, starEtaC_faceW2_eq 2 1 e t ![some (Sum.inl 0), some (Sum.inr 3), some (Sum.inr 2),
        some (Sum.inl 3), some (Sum.inl 4), some (Sum.inr 0)] (by decide), Fin.sum_univ_six]; simp; ring
    have hto (x y z : K) (h : ∀ t, nullPlane c₁ c₂ 1 t → x * t 3 + y * t 2 + z * t 0 = 0) :
        _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₂ (-(c₁ + c₂)) c₁ x y z :=
      prop3_of_ortho fun a b c habc ↦ h ![c, 0, b, a] (by simp [nullPlane]; linear_combination habc)
    rcases hr023 with rfl | rfl | rfl
    · have hex := h1_missing_e_extract (ic := 2) (q := 1) (r := 0) (m := 5) (p₀ := 0) (p₁ := 3) (p₂ := 4)
        (s₀ := 0) (s₁ := 3) (s₂ := 4) (u₀ := 1) (u₁ := 2) (u₂ := 5) (t₀ := 3) (t₁ := 2) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₀ := 0) (Or.inr hnp.2.2.2.1) fun t ↦ ⟨-c₁ * t 0, fun e ↦ by
          rw [show (2 : Fin 5).succAbove 1 = 1 by decide, starEtaC_lower4_eq 2 1 0 (update e 5 1) t ![some (Sum.inl 5), some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 3)] (by decide),
            starEtaC_lower4_eq 2 1 0 (update e 5 0) t ![some (Sum.inl 5), some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 3)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hto _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 2) (q := 1) (r := 2) (m := 2) (p₀ := 0) (p₁ := 3) (p₂ := 4)
        (s₀ := 0) (s₁ := 3) (s₂ := 4) (u₀ := 1) (u₁ := 2) (u₂ := 5) (t₀ := 3) (t₁ := 2) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₁ := 0) (hnp.2.2.2.2.2.imp id Or.inr) fun t ↦ ⟨(c₁ + c₂) * t 2, fun e ↦ by
          rw [show (2 : Fin 5).succAbove 1 = 1 by decide, starEtaC_lower4_eq 2 1 2 (update e 2 1) t ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inr 2), some (Sum.inl 0)] (by decide),
            starEtaC_lower4_eq 2 1 2 (update e 2 0) t ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inr 2), some (Sum.inl 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hto _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 2) (q := 1) (r := 3) (m := 1) (p₀ := 0) (p₁ := 3) (p₂ := 4)
        (s₀ := 0) (s₁ := 3) (s₂ := 4) (u₀ := 1) (u₁ := 2) (u₂ := 5) (t₀ := 3) (t₁ := 2) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₂ := 0) (hnp.2.2.2.2.2.imp id Or.inl) fun t ↦ ⟨(c₁ + c₂) * t 3, fun e ↦ by
          rw [show (2 : Fin 5).succAbove 1 = 1 by decide, starEtaC_lower4_eq 2 1 3 (update e 1 1) t ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inr 3), some (Sum.inl 0)] (by decide),
            starEtaC_lower4_eq 2 1 3 (update e 1 0) t ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inr 3), some (Sum.inl 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hto _ _ _ hex.2.2.2⟩
  · intro r hr
    have hr013 : r = 0 ∨ r = 1 ∨ r = 3 := by fin_cases r <;> simp_all
    have hfw (e : Fin 6 → K) (t : Fin 4 → K) :
        ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove 2) k =
          yCoeff3 W_B 1 r * e 1 + yCoeff3 W_B 3 r * e 3 + yCoeff3 W_B 5 r * e 5 +
          (yCoeff3 W_B 0 r * t 3 + yCoeff3 W_B 2 r * t 1 + yCoeff3 W_B 4 r * t 0) := by
      rw [show (2 : Fin 5).succAbove 2 = 3 by decide, starEtaC_faceW2_eq 2 3 e t ![some (Sum.inr 3), some (Sum.inl 1), some (Sum.inr 1),
        some (Sum.inl 3), some (Sum.inr 0), some (Sum.inl 5)] (by decide), Fin.sum_univ_six]; simp; ring
    have hto (x y z : K) (h : ∀ t, nullPlane c₁ c₂ 2 t → x * t 3 + y * t 1 + z * t 0 = 0) :
        _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₁ (-(c₁ + c₂)) c₂ x y z :=
      prop3_of_ortho fun a b c habc ↦ h ![c, b, 0, a] (by simp [nullPlane]; linear_combination habc)
    rcases hr013 with rfl | rfl | rfl
    · have hex := h1_missing_e_extract (ic := 2) (q := 2) (r := 0) (m := 4) (p₀ := 1) (p₁ := 3) (p₂ := 5)
        (s₀ := 1) (s₁ := 3) (s₂ := 5) (u₀ := 0) (u₁ := 2) (u₂ := 4) (t₀ := 3) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₀ := 0) (Or.inr hnp.2.2.1) fun t ↦ ⟨(c₁ + c₂) * t 0, fun e ↦ by
          rw [show (2 : Fin 5).succAbove 2 = 3 by decide, starEtaC_lower4_eq 2 3 0 (update e 4 1) t ![some (Sum.inl 5), some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 3)] (by decide),
            starEtaC_lower4_eq 2 3 0 (update e 4 0) t ![some (Sum.inl 5), some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 3)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hto _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 2) (q := 2) (r := 1) (m := 2) (p₀ := 1) (p₁ := 3) (p₂ := 5)
        (s₀ := 1) (s₁ := 3) (s₂ := 5) (u₀ := 0) (u₁ := 2) (u₂ := 4) (t₀ := 3) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₁ := 0) (hnp.2.2.1.imp id Or.inr) fun t ↦ ⟨(c₁ + c₂) * t 1, fun e ↦ by
          rw [show (2 : Fin 5).succAbove 2 = 3 by decide, starEtaC_lower4_eq 2 3 1 (update e 2 1) t ![some (Sum.inl 5), some (Sum.inr 1), some (Sum.inl 2), some (Sum.inl 1)] (by decide),
            starEtaC_lower4_eq 2 3 1 (update e 2 0) t ![some (Sum.inl 5), some (Sum.inr 1), some (Sum.inl 2), some (Sum.inl 1)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hto _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 2) (q := 2) (r := 3) (m := 0) (p₀ := 1) (p₁ := 3) (p₂ := 5)
        (s₀ := 1) (s₁ := 3) (s₂ := 5) (u₀ := 0) (u₁ := 2) (u₂ := 4) (t₀ := 3) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₂ := 0) (hnp.1.imp id Or.inl) fun t ↦ ⟨-c₁ * t 3, fun e ↦ by
          rw [show (2 : Fin 5).succAbove 2 = 3 by decide, starEtaC_lower4_eq 2 3 3 (update e 0 1) t ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inr 3), some (Sum.inl 0)] (by decide),
            starEtaC_lower4_eq 2 3 3 (update e 0 0) t ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inr 3), some (Sum.inl 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hto _ _ _ hex.2.2.2⟩
  · intro r hr
    have hr013 : r = 0 ∨ r = 1 ∨ r = 3 := by fin_cases r <;> simp_all
    have hfw (e : Fin 6 → K) (t : Fin 4 → K) :
        ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC 2 e t) ((2 : Fin 5).succAbove 3) k =
          yCoeff3 W_B 1 r * e 2 + yCoeff3 W_B 3 r * e 4 + yCoeff3 W_B 5 r * e 5 +
          (yCoeff3 W_B 0 r * t 2 + yCoeff3 W_B 2 r * t 1 + yCoeff3 W_B 4 r * t 0) := by
      rw [show (2 : Fin 5).succAbove 3 = 4 by decide, starEtaC_faceW2_eq 2 4 e t ![some (Sum.inr 2), some (Sum.inl 2), some (Sum.inr 1),
        some (Sum.inl 4), some (Sum.inr 0), some (Sum.inl 5)] (by decide), Fin.sum_univ_six]; simp; ring
    have hto (x y z : K) (h : ∀ t, nullPlane c₁ c₂ 3 t → x * t 2 + y * t 1 + z * t 0 = 0) :
        _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₁ c₂ (-(c₁ + c₂)) x y z :=
      prop3_of_ortho fun a b c habc ↦ h ![c, b, a, 0] (by simp [nullPlane]; linear_combination habc)
    rcases hr013 with rfl | rfl | rfl
    · have hex := h1_missing_e_extract (ic := 2) (q := 3) (r := 0) (m := 3) (p₀ := 2) (p₁ := 4) (p₂ := 5)
        (s₀ := 1) (s₁ := 3) (s₂ := 5) (u₀ := 0) (u₁ := 2) (u₂ := 4) (t₀ := 2) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₀ := 0) (Or.inr hnp.2.1) fun t ↦ ⟨-c₂ * t 0, fun e ↦ by
          rw [show (2 : Fin 5).succAbove 3 = 4 by decide, starEtaC_lower4_eq 2 4 0 (update e 3 1) t ![some (Sum.inl 5), some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 3)] (by decide),
            starEtaC_lower4_eq 2 4 0 (update e 3 0) t ![some (Sum.inl 5), some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 3)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hto _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 2) (q := 3) (r := 1) (m := 1) (p₀ := 2) (p₁ := 4) (p₂ := 5)
        (s₀ := 1) (s₁ := 3) (s₂ := 5) (u₀ := 0) (u₁ := 2) (u₂ := 4) (t₀ := 2) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₁ := 0) (hnp.2.1.imp id Or.inr) fun t ↦ ⟨-c₂ * t 1, fun e ↦ by
          rw [show (2 : Fin 5).succAbove 3 = 4 by decide, starEtaC_lower4_eq 2 4 1 (update e 1 1) t ![some (Sum.inl 5), some (Sum.inr 1), some (Sum.inl 2), some (Sum.inl 1)] (by decide),
            starEtaC_lower4_eq 2 4 1 (update e 1 0) t ![some (Sum.inl 5), some (Sum.inr 1), some (Sum.inl 2), some (Sum.inl 1)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hto _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 2) (q := 3) (r := 3) (m := 0) (p₀ := 2) (p₁ := 4) (p₂ := 5)
        (s₀ := 1) (s₁ := 3) (s₂ := 5) (u₀ := 0) (u₁ := 2) (u₂ := 4) (t₀ := 2) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₂ := 0) (hnp.1.imp id Or.inl) fun t ↦ ⟨-c₁ * t 2, fun e ↦ by
          rw [show (2 : Fin 5).succAbove 3 = 4 by decide, starEtaC_lower4_eq 2 4 3 (update e 0 1) t ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inr 2), some (Sum.inl 0)] (by decide),
            starEtaC_lower4_eq 2 4 3 (update e 0 0) t ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inr 2), some (Sum.inl 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, hto _ _ _ hex.2.2.2⟩

/-- `H1(4, q)` failure implies `H1Conseq4 c₁ c₂ q (yCoeff3 W_B)` for EVERY `(c₁, c₂) ≠ (0, 0)`. -/
theorem h1_fail_ic4 [Infinite K] {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 3)
    {q : Fin 4}
    (hfail : ∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
      eval (vec23 (faceW2 (starEtaC 4 e t) ((4 : Fin 5).succAbove q))
        (fun r' ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC 4 e t
          (miss2Vert (((4 : Fin 5).succAbove q).succAbove r') ((((4 : Fin 5).succAbove q).succAbove r').succAbove a))) / s)) W_B = 0) :
    H1Conseq4 c₁ c₂ q (yCoeff3 W_B) := by
  have hnp := nondeg_pair_ne hc
  intro r hr
  have h012 : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp_all
  have htoProp (x y z : K) :
      match q with
      | 0 => (∀ t : Fin 4 → K, nullPlane c₁ c₂ 0 t → x * t 3 + y * t 2 + z * t 1 = 0) →
          _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 (-(c₁ + c₂)) c₂ c₁ x y z
      | 1 => (∀ t : Fin 4 → K, nullPlane c₁ c₂ 1 t → x * t 3 + y * t 2 + z * t 0 = 0) →
          _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₂ (-(c₁ + c₂)) c₁ x y z
      | 2 => (∀ t : Fin 4 → K, nullPlane c₁ c₂ 2 t → x * t 3 + y * t 1 + z * t 0 = 0) →
          _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₁ (-(c₁ + c₂)) c₂ x y z
      | 3 => (∀ t : Fin 4 → K, nullPlane c₁ c₂ 3 t → x * t 2 + y * t 1 + z * t 0 = 0) →
          _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 c₁ c₂ (-(c₁ + c₂)) x y z := by
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := fin4_cases q
    rcases hq with rfl | rfl | rfl | rfl
    · exact fun h ↦ prop3_of_ortho fun a b c habc ↦ h ![0, c, b, a] (by simp [nullPlane]; linear_combination habc)
    · exact fun h ↦ prop3_of_ortho fun a b c habc ↦ h ![c, 0, b, a] (by simp [nullPlane]; linear_combination habc)
    · exact fun h ↦ prop3_of_ortho fun a b c habc ↦ h ![c, b, 0, a] (by simp [nullPlane]; linear_combination habc)
    · exact fun h ↦ prop3_of_ortho fun a b c habc ↦ h ![c, b, a, 0] (by simp [nullPlane]; linear_combination habc)
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := fin4_cases q
  rcases hq with rfl | rfl | rfl | rfl
  · have hfw (e : Fin 6 → K) (t : Fin 4 → K) :
        ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC 4 e t) ((4 : Fin 5).succAbove 0) k =
          yCoeff3 W_B 2 r * e 0 + yCoeff3 W_B 4 r * e 1 + yCoeff3 W_B 5 r * e 2 +
          (yCoeff3 W_B 0 r * t 3 + yCoeff3 W_B 1 r * t 2 + yCoeff3 W_B 3 r * t 1) := by
      rw [show (4 : Fin 5).succAbove 0 = 0 by decide, starEtaC_faceW2_eq 4 0 e t ![some (Sum.inr 3), some (Sum.inr 2), some (Sum.inl 0),
        some (Sum.inr 1), some (Sum.inl 1), some (Sum.inl 2)] (by decide), Fin.sum_univ_six]; simp; ring
    rcases h012 with rfl | rfl | rfl
    · have hex := h1_missing_e_extract (ic := 4) (q := 0) (r := 0) (m := 5) (p₀ := 0) (p₁ := 1) (p₂ := 2)
        (s₀ := 2) (s₁ := 4) (s₂ := 5) (u₀ := 0) (u₁ := 1) (u₂ := 3) (t₀ := 3) (t₁ := 2) (t₂ := 1)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₀ := 0) (Or.inr hnp.2.2.2.2.2) fun t ↦ ⟨(c₁ + c₂) * t 1, fun e ↦ by
          rw [show (4 : Fin 5).succAbove 0 = 0 by decide, starEtaC_lower4_eq 4 0 0 (update e 5 1) t ![some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1), some (Sum.inr 1)] (by decide),
            starEtaC_lower4_eq 4 0 0 (update e 5 0) t ![some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1), some (Sum.inr 1)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 4) (q := 0) (r := 1) (m := 4) (p₀ := 0) (p₁ := 1) (p₂ := 2)
        (s₀ := 2) (s₁ := 4) (s₂ := 5) (u₀ := 0) (u₁ := 1) (u₂ := 3) (t₀ := 3) (t₁ := 2) (t₂ := 1)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₁ := 0) (hnp.2.2.2.2.2.imp id Or.inr) fun t ↦ ⟨(c₁ + c₂) * t 2, fun e ↦ by
          rw [show (4 : Fin 5).succAbove 0 = 0 by decide, starEtaC_lower4_eq 4 0 1 (update e 4 1) t ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0), some (Sum.inr 2)] (by decide),
            starEtaC_lower4_eq 4 0 1 (update e 4 0) t ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0), some (Sum.inr 2)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 4) (q := 0) (r := 2) (m := 3) (p₀ := 0) (p₁ := 1) (p₂ := 2)
        (s₀ := 2) (s₁ := 4) (s₂ := 5) (u₀ := 0) (u₁ := 1) (u₂ := 3) (t₀ := 3) (t₁ := 2) (t₂ := 1)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₂ := 0) (hnp.2.2.2.2.2.imp id Or.inl) fun t ↦ ⟨(c₁ + c₂) * t 3, fun e ↦ by
          rw [show (4 : Fin 5).succAbove 0 = 0 by decide, starEtaC_lower4_eq 4 0 2 (update e 3 1) t ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0), some (Sum.inr 3)] (by decide),
            starEtaC_lower4_eq 4 0 2 (update e 3 0) t ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0), some (Sum.inr 3)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
  · have hfw (e : Fin 6 → K) (t : Fin 4 → K) :
        ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC 4 e t) ((4 : Fin 5).succAbove 1) k =
          yCoeff3 W_B 2 r * e 0 + yCoeff3 W_B 4 r * e 3 + yCoeff3 W_B 5 r * e 4 +
          (yCoeff3 W_B 0 r * t 3 + yCoeff3 W_B 1 r * t 2 + yCoeff3 W_B 3 r * t 0) := by
      rw [show (4 : Fin 5).succAbove 1 = 1 by decide, starEtaC_faceW2_eq 4 1 e t ![some (Sum.inr 3), some (Sum.inr 2), some (Sum.inl 0),
        some (Sum.inr 0), some (Sum.inl 3), some (Sum.inl 4)] (by decide), Fin.sum_univ_six]; simp; ring
    rcases h012 with rfl | rfl | rfl
    · have hex := h1_missing_e_extract (ic := 4) (q := 1) (r := 0) (m := 5) (p₀ := 0) (p₁ := 3) (p₂ := 4)
        (s₀ := 2) (s₁ := 4) (s₂ := 5) (u₀ := 0) (u₁ := 1) (u₂ := 3) (t₀ := 3) (t₁ := 2) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₀ := 0) (Or.inr hnp.2.2.2.2.2) fun t ↦ ⟨(c₁ + c₂) * t 0, fun e ↦ by
          rw [show (4 : Fin 5).succAbove 1 = 1 by decide, starEtaC_lower4_eq 4 1 0 (update e 5 1) t ![some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3), some (Sum.inr 0)] (by decide),
            starEtaC_lower4_eq 4 1 0 (update e 5 0) t ![some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3), some (Sum.inr 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 4) (q := 1) (r := 1) (m := 2) (p₀ := 0) (p₁ := 3) (p₂ := 4)
        (s₀ := 2) (s₁ := 4) (s₂ := 5) (u₀ := 0) (u₁ := 1) (u₂ := 3) (t₀ := 3) (t₁ := 2) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₁ := 0) (hnp.2.2.2.2.1.imp id Or.inr) fun t ↦ ⟨-c₂ * t 2, fun e ↦ by
          rw [show (4 : Fin 5).succAbove 1 = 1 by decide, starEtaC_lower4_eq 4 1 1 (update e 2 1) t ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0), some (Sum.inr 2)] (by decide),
            starEtaC_lower4_eq 4 1 1 (update e 2 0) t ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0), some (Sum.inr 2)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 4) (q := 1) (r := 2) (m := 1) (p₀ := 0) (p₁ := 3) (p₂ := 4)
        (s₀ := 2) (s₁ := 4) (s₂ := 5) (u₀ := 0) (u₁ := 1) (u₂ := 3) (t₀ := 3) (t₁ := 2) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₂ := 0) (hnp.2.2.2.2.1.imp id Or.inl) fun t ↦ ⟨-c₂ * t 3, fun e ↦ by
          rw [show (4 : Fin 5).succAbove 1 = 1 by decide, starEtaC_lower4_eq 4 1 2 (update e 1 1) t ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0), some (Sum.inr 3)] (by decide),
            starEtaC_lower4_eq 4 1 2 (update e 1 0) t ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0), some (Sum.inr 3)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
  · have hfw (e : Fin 6 → K) (t : Fin 4 → K) :
        ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC 4 e t) ((4 : Fin 5).succAbove 2) k =
          yCoeff3 W_B 2 r * e 1 + yCoeff3 W_B 4 r * e 3 + yCoeff3 W_B 5 r * e 5 +
          (yCoeff3 W_B 0 r * t 3 + yCoeff3 W_B 1 r * t 1 + yCoeff3 W_B 3 r * t 0) := by
      rw [show (4 : Fin 5).succAbove 2 = 2 by decide, starEtaC_faceW2_eq 4 2 e t ![some (Sum.inr 3), some (Sum.inr 1), some (Sum.inl 1),
        some (Sum.inr 0), some (Sum.inl 3), some (Sum.inl 5)] (by decide), Fin.sum_univ_six]; simp; ring
    rcases h012 with rfl | rfl | rfl
    · have hex := h1_missing_e_extract (ic := 4) (q := 2) (r := 0) (m := 4) (p₀ := 1) (p₁ := 3) (p₂ := 5)
        (s₀ := 2) (s₁ := 4) (s₂ := 5) (u₀ := 0) (u₁ := 1) (u₂ := 3) (t₀ := 3) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₀ := 0) (Or.inr hnp.2.2.2.2.1) fun t ↦ ⟨-c₂ * t 0, fun e ↦ by
          rw [show (4 : Fin 5).succAbove 2 = 2 by decide, starEtaC_lower4_eq 4 2 0 (update e 4 1) t ![some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3), some (Sum.inr 0)] (by decide),
            starEtaC_lower4_eq 4 2 0 (update e 4 0) t ![some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3), some (Sum.inr 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 4) (q := 2) (r := 1) (m := 2) (p₀ := 1) (p₁ := 3) (p₂ := 5)
        (s₀ := 2) (s₁ := 4) (s₂ := 5) (u₀ := 0) (u₁ := 1) (u₂ := 3) (t₀ := 3) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₁ := 0) (hnp.2.2.2.2.1.imp id Or.inr) fun t ↦ ⟨-c₂ * t 1, fun e ↦ by
          rw [show (4 : Fin 5).succAbove 2 = 2 by decide, starEtaC_lower4_eq 4 2 1 (update e 2 1) t ![some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1), some (Sum.inr 1)] (by decide),
            starEtaC_lower4_eq 4 2 1 (update e 2 0) t ![some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1), some (Sum.inr 1)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 4) (q := 2) (r := 2) (m := 0) (p₀ := 1) (p₁ := 3) (p₂ := 5)
        (s₀ := 2) (s₁ := 4) (s₂ := 5) (u₀ := 0) (u₁ := 1) (u₂ := 3) (t₀ := 3) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₂ := 0) (hnp.2.2.2.1.imp id Or.inl) fun t ↦ ⟨-c₁ * t 3, fun e ↦ by
          rw [show (4 : Fin 5).succAbove 2 = 2 by decide, starEtaC_lower4_eq 4 2 2 (update e 0 1) t ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0), some (Sum.inr 3)] (by decide),
            starEtaC_lower4_eq 4 2 2 (update e 0 0) t ![some (Sum.inl 3), some (Sum.inl 1), some (Sum.inl 0), some (Sum.inr 3)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
  · have hfw (e : Fin 6 → K) (t : Fin 4 → K) :
        ∑ k : Fin 6, yCoeff3 W_B k r * faceW2 (starEtaC 4 e t) ((4 : Fin 5).succAbove 3) k =
          yCoeff3 W_B 2 r * e 2 + yCoeff3 W_B 4 r * e 4 + yCoeff3 W_B 5 r * e 5 +
          (yCoeff3 W_B 0 r * t 2 + yCoeff3 W_B 1 r * t 1 + yCoeff3 W_B 3 r * t 0) := by
      rw [show (4 : Fin 5).succAbove 3 = 3 by decide, starEtaC_faceW2_eq 4 3 e t ![some (Sum.inr 2), some (Sum.inr 1), some (Sum.inl 2),
        some (Sum.inr 0), some (Sum.inl 4), some (Sum.inl 5)] (by decide), Fin.sum_univ_six]; simp; ring
    rcases h012 with rfl | rfl | rfl
    · have hex := h1_missing_e_extract (ic := 4) (q := 3) (r := 0) (m := 3) (p₀ := 2) (p₁ := 4) (p₂ := 5)
        (s₀ := 2) (s₁ := 4) (s₂ := 5) (u₀ := 0) (u₁ := 1) (u₂ := 3) (t₀ := 2) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₀ := 0) (Or.inr hnp.2.2.2.1) fun t ↦ ⟨-c₁ * t 0, fun e ↦ by
          rw [show (4 : Fin 5).succAbove 3 = 3 by decide, starEtaC_lower4_eq 4 3 0 (update e 3 1) t ![some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3), some (Sum.inr 0)] (by decide),
            starEtaC_lower4_eq 4 3 0 (update e 3 0) t ![some (Sum.inl 5), some (Sum.inl 4), some (Sum.inl 3), some (Sum.inr 0)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 4) (q := 3) (r := 1) (m := 1) (p₀ := 2) (p₁ := 4) (p₂ := 5)
        (s₀ := 2) (s₁ := 4) (s₂ := 5) (u₀ := 0) (u₁ := 1) (u₂ := 3) (t₀ := 2) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₁ := 0) (hnp.2.2.2.1.imp id Or.inr) fun t ↦ ⟨-c₁ * t 1, fun e ↦ by
          rw [show (4 : Fin 5).succAbove 3 = 3 by decide, starEtaC_lower4_eq 4 3 1 (update e 1 1) t ![some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1), some (Sum.inr 1)] (by decide),
            starEtaC_lower4_eq 4 3 1 (update e 1 0) t ![some (Sum.inl 5), some (Sum.inl 2), some (Sum.inl 1), some (Sum.inr 1)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩
    · have hex := h1_missing_e_extract (ic := 4) (q := 3) (r := 2) (m := 0) (p₀ := 2) (p₁ := 4) (p₂ := 5)
        (s₀ := 2) (s₁ := 4) (s₂ := 5) (u₀ := 0) (u₁ := 1) (u₂ := 3) (t₀ := 2) (t₁ := 1) (t₂ := 0)
        hs hWB_ma hWB_supp hfail hfw (faceW2_update_eq_of_starIdxC (by decide))
        (fun e t r' hr' ↦ lower_update_eq_of_starIdxC (by revert r' hr'; decide) e t)
        (by decide) (by decide) (α₂ := 0) (hnp.2.2.2.1.imp id Or.inl) fun t ↦ ⟨-c₁ * t 2, fun e ↦ by
          rw [show (4 : Fin 5).succAbove 3 = 3 by decide, starEtaC_lower4_eq 4 3 2 (update e 0 1) t ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0), some (Sum.inr 2)] (by decide),
            starEtaC_lower4_eq 4 3 2 (update e 0 0) t ![some (Sum.inl 4), some (Sum.inl 2), some (Sum.inl 0), some (Sum.inr 2)] (by decide)]
          simp [topBForm, update]; ring⟩
      exact ⟨hex.1, hex.2.1, hex.2.2.1, htoProp _ _ _ hex.2.2.2⟩

private theorem prop3_kill_first {v₀ v₁ v₂ x : K} (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) (hp : _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 v₀ v₁ v₂ x 0 0) :
    x = 0 := by
  rcases hv with h1 | h2
  · have := hp.1; rw [mul_zero] at this; exact (mul_eq_zero.mp this).resolve_left h1
  · have := hp.2.1; rw [mul_zero] at this; exact (mul_eq_zero.mp this).resolve_left h2

private theorem prop3_kill_third {v₀ v₁ v₂ z : K} (hv : v₀ ≠ 0 ∨ v₁ ≠ 0) (hp : _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 v₀ v₁ v₂ 0 0 z) :
    z = 0 := by
  rcases hv with h0 | h1
  · have := hp.2.1; rw [mul_zero] at this; exact (mul_eq_zero.mp this.symm).resolve_left h0
  · have := hp.2.2; rw [mul_zero] at this; exact (mul_eq_zero.mp this.symm).resolve_left h1

private theorem prop3_kill_second {v₀ v₁ v₂ y : K} (hv : v₀ ≠ 0 ∨ v₂ ≠ 0) (hp : _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3 v₀ v₁ v₂ 0 y 0) :
    y = 0 := by
  rcases hv with h0 | h2
  · have := hp.1; rw [mul_zero] at this; exact (mul_eq_zero.mp this.symm).resolve_left h0
  · have := hp.2.2; rw [mul_zero] at this; exact (mul_eq_zero.mp this).resolve_left h2

/-- Helper: `H1Conseq0` and `H1Conseq4` ALWAYS kill columns `r = 1` and `r = 2` completely! -/
theorem h1_04_kills_r12 {c₁ c₂ : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) {q₀ q₄ : Fin 4} {a : Fin 6 → Fin 4 → K}
    (h0 : H1Conseq0 c₁ c₂ q₀ a) (h4 : H1Conseq4 c₁ c₂ q₄ a) :
    ∀ k : Fin 6, a k 1 = 0 ∧ a k 2 = 0 := by
  have hcol (r : Fin 4) (hr0 : r ≠ 0) (hr3 : r ≠ 3) : ∀ k : Fin 6, a k r = 0 := by
    obtain ⟨ha0, ha1, ha2, hp0⟩ := h0 r hr0
    obtain ⟨_, ha4, ha5, _⟩ := h4 r hr3
    have ha3 : a 3 r = 0 := by
      have hne : ∀ q : Fin 4,
          match q with
          | 0 => c₂ ≠ 0 ∨ c₁ ≠ 0
          | 1 => -(c₁ + c₂) ≠ 0 ∨ c₁ ≠ 0
          | 2 => -(c₁ + c₂) ≠ 0 ∨ c₂ ≠ 0
          | 3 => c₂ ≠ 0 ∨ -(c₁ + c₂) ≠ 0 := by
        intro q; fin_cases q
        · exact hc.symm
        · by_cases h1 : c₁ = 0
          · left; rw [h1, zero_add]; exact neg_ne_zero.mpr (hc.resolve_left (not_not.mpr h1))
          · exact Or.inr h1
        · by_cases h2 : c₂ = 0
          · left; rw [h2, add_zero]; exact neg_ne_zero.mpr (hc.resolve_right (not_not.mpr h2))
          · exact Or.inr h2
        · by_cases h2 : c₂ = 0
          · right; rw [h2, add_zero]; exact neg_ne_zero.mpr (hc.resolve_right (not_not.mpr h2))
          · exact Or.inl h2
      rcases fin4_cases q₀ with rfl | rfl | rfl | rfl
      · rw [ha4, ha5] at hp0; exact prop3_kill_first (hne 0) hp0
      · rw [ha4, ha5] at hp0; exact prop3_kill_first (hne 1) hp0
      · rw [ha4, ha5] at hp0; exact prop3_kill_first (hne 2) hp0
      · rw [ha4, ha5] at hp0; exact prop3_kill_first (hne 3) hp0
    intro k; fin_cases k <;> assumption
  intro k; exact ⟨hcol 1 (by decide) (by decide) k, hcol 2 (by decide) (by decide) k⟩

/-- **Universal 3-Center `H1` Theorem (ALL `(c₁, c₂) ≠ (0, 0)`, ZERO EXCEPTIONS!):**
If `H1` fails at centers `0`, `2`, and `4`, then ALL 24 `a k r = 0`! -/
theorem three_center_h1_kills_all_y {c₁ c₂ : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    {q₀ q₂ q₄ : Fin 4} {a : Fin 6 → Fin 4 → K}
    (h0 : H1Conseq0 c₁ c₂ q₀ a) (h2 : H1Conseq2 c₁ c₂ q₂ a) (h4 : H1Conseq4 c₁ c₂ q₄ a) :
    ∀ (k : Fin 6) (r : Fin 4), a k r = 0 := by
  have h12 := h1_04_kills_r12 hc h0 h4
  have hne_pair : (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ (-(c₁ + c₂) ≠ 0 ∨ c₁ ≠ 0) ∧ (-(c₁ + c₂) ≠ 0 ∨ c₂ ≠ 0) := by
    refine ⟨hc, ?_, ?_⟩
    · by_cases h1 : c₁ = 0
      · left; rw [h1, zero_add]; exact neg_ne_zero.mpr (hc.resolve_left (not_not.mpr h1))
      · exact Or.inr h1
    · by_cases h2' : c₂ = 0
      · left; rw [h2', add_zero]; exact neg_ne_zero.mpr (hc.resolve_right (not_not.mpr h2'))
      · exact Or.inr h2'
  have hr0 : ∀ k : Fin 6, a k 0 = 0 := by
    obtain ⟨ha2, ha4, ha5, _⟩ := h4 0 (by decide)
    rcases fin4_cases q₂ with rfl | rfl | rfl | rfl
    · obtain ⟨ha0, ha3, _, hp2⟩ := h2 0 (by decide)
      rw [ha2, ha5] at hp2
      have ha1 : a 1 0 = 0 := prop3_kill_first hne_pair.1.symm hp2
      intro k; fin_cases k <;> assumption
    · obtain ⟨ha0, ha3, _, hp2⟩ := h2 0 (by decide)
      rw [ha2, ha5] at hp2
      have ha1 : a 1 0 = 0 := prop3_kill_first hne_pair.2.1 hp2
      intro k; fin_cases k <;> assumption
    · obtain ⟨ha1, ha3, _, hp2⟩ := h2 0 (by decide)
      rw [ha2, ha4] at hp2
      have ha0 : a 0 0 = 0 := prop3_kill_first hne_pair.2.2 hp2
      intro k; fin_cases k <;> assumption
    · obtain ⟨ha1, ha3, _, hp2⟩ := h2 0 (by decide)
      rw [ha2, ha4] at hp2
      have ha0 : a 0 0 = 0 := prop3_kill_first hne_pair.2.2.symm hp2
      intro k; fin_cases k <;> assumption
  have hr3 : ∀ k : Fin 6, a k 3 = 0 := by
    obtain ⟨ha0, ha1, ha2, _⟩ := h0 3 (by decide)
    rcases fin4_cases q₂ with rfl | rfl | rfl | rfl
    · obtain ⟨_, ha3, ha4, hp2⟩ := h2 3 (by decide)
      rw [ha1, ha2] at hp2
      have ha5 : a 5 3 = 0 := prop3_kill_third hne_pair.2.2 hp2
      intro k; fin_cases k <;> assumption
    · obtain ⟨_, ha3, ha4, hp2⟩ := h2 3 (by decide)
      rw [ha1, ha2] at hp2
      have ha5 : a 5 3 = 0 := prop3_kill_third hne_pair.2.2.symm hp2
      intro k; fin_cases k <;> assumption
    · obtain ⟨_, ha3, ha5, hp2⟩ := h2 3 (by decide)
      rw [ha0, ha2] at hp2
      have ha4 : a 4 3 = 0 := prop3_kill_third hne_pair.2.1.symm hp2
      intro k; fin_cases k <;> assumption
    · obtain ⟨_, ha3, ha5, hp2⟩ := h2 3 (by decide)
      rw [ha0, ha2] at hp2
      have ha4 : a 4 3 = 0 := prop3_kill_third hne_pair.1 hp2
      intro k; fin_cases k <;> assumption
  intro k r; fin_cases r
  · exact hr0 k
  · exact (h12 k).1
  · exact (h12 k).2
  · exact hr3 k

/-! ### Section 3. `H2`-Failure Extraction & Complete Case Classification -/

/-- Extract the `u¹`-equation and the 2-variable `u⁰`-equation from `H2` failure at center `ic`. -/
private theorem h2_fail_extract_u1_u0 {ic : Fin 5} {c₁ c₂ s : K} (hs : s ≠ 0)
    {W_B : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 3)
    (hH2_fail : ∀ (e : Fin 6 → K) (u : K),
      eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * u + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B = 0) :
    (∀ e : Fin 6 → K, ∑ k : Fin 6, ∑ r : Fin 4, yCoeff3 W_B k r * e k * eval e (starLPolyC ic c₁ c₂ r) = 0) ∧
    (∀ (i j : Fin 6) (e : Fin 6 → K), (∀ k : Fin 6, k ≠ i → k ≠ j → e k = 0) →
      ∑ k : Fin 6, ∑ r : Fin 4, yCoeff3 W_B k r * e k * eval e (starCPolyC ic c₁ c₂ r) = 0) := by
  constructor
  · intro e
    have h1 := hH2_fail e 1
    have h0 := hH2_fail e 0
    rw [eval_vec23_wDeg3 hWB_ma hWB_supp] at h1 h0
    have hdiff : (∑ k : Fin 6, ∑ r : Fin 4, yCoeff3 W_B k r * e k * eval e (starLPolyC ic c₁ c₂ r)) / s = 0 := by
      have hsub : (∑ k : Fin 6, ∑ r : Fin 4, yCoeff3 W_B k r * e k *
            ((eval e (starLPolyC ic c₁ c₂ r) * 1 + eval e (starCPolyC ic c₁ c₂ r)) / s)) -
          (∑ k : Fin 6, ∑ r : Fin 4, yCoeff3 W_B k r * e k *
            ((eval e (starLPolyC ic c₁ c₂ r) * 0 + eval e (starCPolyC ic c₁ c₂ r)) / s)) = 0 := by
        linear_combination h1 - h0
      rw [← hsub, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    exact (div_eq_zero_iff.mp hdiff).resolve_right hs
  · intro i j e he
    have h0 := hH2_fail e 0
    rw [eval_vec23_wDeg3 hWB_ma hWB_supp, eval_vec23_zero_of_two_support hWB_ma hWB_supp he, zero_add] at h0
    have hdiv : (∑ k : Fin 6, ∑ r : Fin 4, yCoeff3 W_B k r * e k * eval e (starCPolyC ic c₁ c₂ r)) / s = 0 := by
      rw [← h0, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    exact (div_eq_zero_iff.mp hdiv).resolve_right hs

/-- Extract the `e_i² * e_j` coefficient from `hu0` using `(e_i, e_j) = (1, 1)` plus `(-1, 1)`. -/
private theorem h2_sq_coeff [CharZero K] {ic : Fin 5} {c₁ c₂ : K} {a : Fin 6 → Fin 4 → K}
    (hu0 : ∀ (i j : Fin 6) (e : Fin 6 → K), (∀ k : Fin 6, k ≠ i → k ≠ j → e k = 0) →
      ∑ k : Fin 6, ∑ r : Fin 4, a k r * e k * eval e (starCPolyC ic c₁ c₂ r) = 0)
    (i j : Fin 6) :
    let ep : Fin 6 → K := fun k ↦ if k = i then 1 else if k = j then 1 else 0
    let em : Fin 6 → K := fun k ↦ if k = i then -1 else if k = j then 1 else 0
    (∑ k : Fin 6, ∑ r : Fin 4, a k r * ep k * eval ep (starCPolyC ic c₁ c₂ r)) +
    (∑ k : Fin 6, ∑ r : Fin 4, a k r * em k * eval em (starCPolyC ic c₁ c₂ r)) = 0 := by
  have hp := hu0 i j (fun k ↦ if k = i then 1 else if k = j then 1 else 0) (fun k hi hj ↦ by simp [hi, hj])
  have hm := hu0 i j (fun k ↦ if k = i then -1 else if k = j then 1 else 0) (fun k hi hj ↦ by simp [hi, hj])
  linear_combination hp + hm

/-- Predicate stating that the 12 universal dead entries of `a` vanish. -/
def Dead12 (a : Fin 6 → Fin 4 → K) : Prop :=
  a 0 2 = 0 ∧ a 0 3 = 0 ∧ a 1 1 = 0 ∧ a 1 3 = 0 ∧ a 2 1 = 0 ∧ a 2 2 = 0 ∧
  a 3 0 = 0 ∧ a 3 3 = 0 ∧ a 4 0 = 0 ∧ a 4 2 = 0 ∧ a 5 0 = 0 ∧ a 5 1 = 0

private theorem eq_zero_of_two_mul {α β x : K} (hαβ : α ≠ 0 ∨ β ≠ 0) (h1 : α * x = 0) (h2 : β * x = 0) : x = 0 :=
  hαβ.elim (fun h ↦ (mul_eq_zero.mp h1).resolve_left h) (fun h ↦ (mul_eq_zero.mp h2).resolve_left h)

set_option maxHeartbeats 800000 in
/-- For EVERY `ic ∈ {0, 2, 4}` and EVERY `(c₁, c₂) ≠ (0, 0)`, `H2` failure kills all 12 `Dead12` entries! -/
private theorem h2_fail_dead12 [CharZero K] {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ c₂ : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) {a : Fin 6 → Fin 4 → K}
    (hu0 : ∀ (i j : Fin 6) (e : Fin 6 → K), (∀ k : Fin 6, k ≠ i → k ≠ j → e k = 0) →
      ∑ k : Fin 6, ∑ r : Fin 4, a k r * e k * eval e (starCPolyC ic c₁ c₂ r) = 0) :
    Dead12 a := by
  have h12_ne : (c₁ ≠ 0 ∨ c₁ + c₂ ≠ 0) ∧ (c₂ ≠ 0 ∨ c₁ + c₂ ≠ 0) := by
    constructor
    · by_cases h : c₁ = 0
      · right; rw [h, zero_add]; exact hc.resolve_left (not_not.mpr h)
      · exact Or.inl h
    · by_cases h : c₂ = 0
      · right; rw [h, add_zero]; exact hc.resolve_right (not_not.mpr h)
      · exact Or.inl h
  have hkill (α β x : K) (hαβ : α ≠ 0 ∨ β ≠ 0) (h1 : 2 * α * x = 0) (h2 : 2 * β * x = 0) : x = 0 := by
    have h1' : α * x = 0 := (mul_eq_zero.mp (by linear_combination h1 : (2 : K) * (α * x) = 0)).resolve_left (by norm_num)
    have h2' : β * x = 0 := (mul_eq_zero.mp (by linear_combination h2 : (2 : K) * (β * x) = 0)).resolve_left (by norm_num)
    exact eq_zero_of_two_mul hαβ h1' h2'
  rcases hic with rfl | rfl | rfl
  · have hsq (i j : Fin 6) := h2_sq_coeff hu0 i j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hkill c₁ c₂ _ hc
        (by have h := hsq 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
        (by have h := hsq 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
    · exact hkill c₁ c₂ _ hc
        (by have h := hsq 0 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
        (by have h := hsq 0 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
    · exact hkill c₁ c₂ _ hc
        (by have h := hsq 1 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
        (by have h := hsq 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
    · exact hkill c₁ (c₁ + c₂) _ h12_ne.1
        (by have h := hsq 1 0; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
        (by have h := hsq 1 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination h)
    · exact hkill c₁ (c₁ + c₂) _ h12_ne.1
        (by have h := hsq 2 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
        (by have h := hsq 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination h)
    · exact hkill c₁ (c₁ + c₂) _ h12_ne.1
        (by have h := hsq 2 0; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
        (by have h := hsq 2 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination h)
    · exact hkill c₁ c₂ _ hc
        (by have h := hsq 3 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
        (by have h := hsq 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
    · exact hkill c₂ (c₁ + c₂) _ h12_ne.2
        (by have h := hsq 3 0; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
        (by have h := hsq 3 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination h)
    · exact hkill c₁ (c₁ + c₂) _ h12_ne.1
        (by have h := hsq 4 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
        (by have h := hsq 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination h)
    · exact hkill c₂ (c₁ + c₂) _ h12_ne.2
        (by have h := hsq 4 0; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
        (by have h := hsq 4 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination h)
    · exact hkill c₂ (c₁ + c₂) _ h12_ne.2
        (by have h := hsq 5 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
        (by have h := hsq 5 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination h)
    · exact hkill c₂ (c₁ + c₂) _ h12_ne.2
        (by have h := hsq 5 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination -h)
        (by have h := hsq 5 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC] at h; linear_combination h)
  · have hsq (i j : Fin 6) := h2_sq_coeff hu0 i j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hkill c₂ (c₁ + c₂) _ h12_ne.2
        (by have h := hsq 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
        (by have h := hsq 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination h)
    · exact hkill c₂ (c₁ + c₂) _ h12_ne.2
        (by have h := hsq 0 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
        (by have h := hsq 0 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination h)
    · exact hkill c₁ (c₁ + c₂) _ h12_ne.1
        (by have h := hsq 1 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
        (by have h := hsq 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination h)
    · exact hkill c₂ c₁ _ hc.symm
        (by have h := hsq 1 0; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
        (by have h := hsq 1 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
    · exact hkill c₁ c₂ _ hc
        (by have h := hsq 2 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
        (by have h := hsq 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
    · exact hkill c₂ c₁ _ hc.symm
        (by have h := hsq 2 0; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
        (by have h := hsq 2 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
    · exact hkill c₁ (c₁ + c₂) _ h12_ne.1
        (by have h := hsq 3 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
        (by have h := hsq 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination h)
    · exact hkill (c₁ + c₂) c₁ _ h12_ne.1.symm
        (by have h := hsq 3 0; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination h)
        (by have h := hsq 3 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
    · exact hkill c₁ c₂ _ hc
        (by have h := hsq 4 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
        (by have h := hsq 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
    · exact hkill (c₁ + c₂) c₁ _ h12_ne.1.symm
        (by have h := hsq 4 0; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination h)
        (by have h := hsq 4 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
    · exact hkill (c₁ + c₂) c₂ _ h12_ne.2.symm
        (by have h := hsq 5 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination h)
        (by have h := hsq 5 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
    · exact hkill (c₁ + c₂) c₂ _ h12_ne.2.symm
        (by have h := hsq 5 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination h)
        (by have h := hsq 5 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (2 : Fin 5) ≠ 0 by decide] at h; linear_combination -h)
  · have hsq (i j : Fin 6) := h2_sq_coeff hu0 i j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hkill (c₁ + c₂) c₂ _ h12_ne.2.symm
        (by have h := hsq 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination h)
        (by have h := hsq 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
    · exact hkill (c₁ + c₂) c₂ _ h12_ne.2.symm
        (by have h := hsq 0 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination h)
        (by have h := hsq 0 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
    · exact hkill (c₁ + c₂) c₂ _ h12_ne.2.symm
        (by have h := hsq 1 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination h)
        (by have h := hsq 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
    · exact hkill (c₁ + c₂) c₁ _ h12_ne.1.symm
        (by have h := hsq 1 0; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination h)
        (by have h := hsq 1 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
    · exact hkill (c₁ + c₂) c₁ _ h12_ne.1.symm
        (by have h := hsq 2 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination h)
        (by have h := hsq 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
    · exact hkill (c₁ + c₂) c₁ _ h12_ne.1.symm
        (by have h := hsq 2 0; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination h)
        (by have h := hsq 2 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
    · exact hkill (c₁ + c₂) c₂ _ h12_ne.2.symm
        (by have h := hsq 3 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination h)
        (by have h := hsq 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
    · exact hkill c₂ c₁ _ hc.symm
        (by have h := hsq 3 0; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
        (by have h := hsq 3 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
    · exact hkill (c₁ + c₂) c₁ _ h12_ne.1.symm
        (by have h := hsq 4 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination h)
        (by have h := hsq 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
    · exact hkill c₂ c₁ _ hc.symm
        (by have h := hsq 4 0; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
        (by have h := hsq 4 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
    · exact hkill c₂ c₁ _ hc.symm
        (by have h := hsq 5 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
        (by have h := hsq 5 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
    · exact hkill c₂ c₁ _ hc.symm
        (by have h := hsq 5 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)
        (by have h := hsq 5 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starCPolyC, show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 2 by decide] at h; linear_combination -h)

/-- Helper: extract the `e_i * e_j` (`i ≠ j`) coefficient from `hu1` using `δ_i + δ_j - δ_i - δ_j`. -/
private theorem h2_u1_pair {ic : Fin 5} {c₁ c₂ : K} {a : Fin 6 → Fin 4 → K}
    (hu1 : ∀ e : Fin 6 → K, ∑ k : Fin 6, ∑ r : Fin 4, a k r * e k * eval e (starLPolyC ic c₁ c₂ r) = 0)
    (i j : Fin 6) :
    let eij : Fin 6 → K := fun k ↦ if k = i then 1 else if k = j then 1 else 0
    let ei : Fin 6 → K := fun k ↦ if k = i then 1 else 0
    let ej : Fin 6 → K := fun k ↦ if k = j then 1 else 0
    (∑ k : Fin 6, ∑ r : Fin 4, a k r * eij k * eval eij (starLPolyC ic c₁ c₂ r)) -
    (∑ k : Fin 6, ∑ r : Fin 4, a k r * ei k * eval ei (starLPolyC ic c₁ c₂ r)) -
    (∑ k : Fin 6, ∑ r : Fin 4, a k r * ej k * eval ej (starLPolyC ic c₁ c₂ r)) = 0 := by
  have h1 := hu1 (fun k ↦ if k = i then 1 else if k = j then 1 else 0)
  have h2 := hu1 (fun k ↦ if k = i then 1 else 0)
  have h3 := hu1 (fun k ↦ if k = j then 1 else 0)
  linear_combination h1 - h2 - h3

/-- Helper to conclude `∀ k r, a k r = 0` from `Dead12 a` plus vanishing of the 12 alive entries. -/
private theorem all_zero_of_dead12_alive12 {a : Fin 6 → Fin 4 → K} (hd : Dead12 a)
    (h00 : a 0 0 = 0) (h01 : a 0 1 = 0) (h10 : a 1 0 = 0) (h12 : a 1 2 = 0)
    (h20 : a 2 0 = 0) (h23 : a 2 3 = 0) (h31 : a 3 1 = 0) (h32 : a 3 2 = 0)
    (h41 : a 4 1 = 0) (h43 : a 4 3 = 0) (h52 : a 5 2 = 0) (h53 : a 5 3 = 0) :
    ∀ k : Fin 6, ∀ r : Fin 4, a k r = 0 := by
  obtain ⟨h02, h03, h11, h13, h21, h22, h30, h33, h40, h42, h50, h51⟩ := hd
  intro k r; fin_cases k <;> fin_cases r <;> assumption

set_option maxHeartbeats 800000 in
/-- **Nondegenerate `H2` Kill:** When `c₁ ≠ 0`, `c₂ ≠ 0`, `c₁ + c₂ ≠ 0`, a SINGLE `H2` failure at
any `ic ∈ {0, 2, 4}` kills ALL 24 `a k r`! -/
theorem h2_fail_kills_all_y_of_nondeg [CharZero K] {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₁₂ : c₁ + c₂ ≠ 0) {a : Fin 6 → Fin 4 → K}
    (hd : Dead12 a)
    (hu1 : ∀ e : Fin 6 → K, ∑ k : Fin 6, ∑ r : Fin 4, a k r * e k * eval e (starLPolyC ic c₁ c₂ r) = 0) :
    ∀ k : Fin 6, ∀ r : Fin 4, a k r = 0 := by
  have ⟨h02, h03, h11, h13, h21, h22, h30, h33, h40, h42, h50, h51⟩ := hd
  have hp (i j : Fin 6) := h2_u1_pair hu1 i j
  rcases hic with rfl | rfl | rfl
  · have e45 : -c₁ * (a 4 1 + a 5 2) = 0 := by
      have h := hp 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h40, h42, h50, h51] at h; linear_combination h
    have e35 : -c₁ * (a 3 1 + a 5 3) = 0 := by
      have h := hp 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h30, h33, h50, h51] at h; linear_combination h
    have e34 : -c₁ * (a 3 2 + a 4 3) = 0 := by
      have h := hp 3 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h30, h33, h40, h42] at h; linear_combination h
    have e25 : -c₁ * a 2 0 - c₂ * a 5 2 = 0 := by
      have h := hp 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h21, h22, h50, h51] at h; linear_combination h
    have e24 : -c₂ * (a 2 0 + a 4 1) = 0 := by
      have h := hp 2 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h21, h22, h40, h42] at h; linear_combination h
    have e15 : -c₁ * a 1 0 - c₂ * a 5 3 = 0 := by
      have h := hp 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h11, h13, h50, h51] at h; linear_combination h
    have e13 : (c₁ + c₂) * (a 1 0 + a 3 1) = 0 := by
      have h := hp 1 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h11, h13, h30, h33] at h; linear_combination h
    have e12 : -c₂ * (a 1 2 + a 2 3) = 0 := by
      have h := hp 1 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h11, h13, h21, h22] at h; linear_combination h
    have e04 : (c₁ + c₂) * a 4 3 - c₂ * a 0 0 = 0 := by
      have h := hp 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h03, h40, h42] at h; linear_combination h
    have e03 : (c₁ + c₂) * (a 0 0 + a 3 2) = 0 := by
      have h := hp 0 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h03, h30, h33] at h; linear_combination h
    have e02 : (c₁ + c₂) * a 2 3 - c₂ * a 0 1 = 0 := by
      have h := hp 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h03, h21, h22] at h; linear_combination h
    have e01 : (c₁ + c₂) * (a 0 1 + a 1 2) = 0 := by
      have h := hp 0 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h03, h11, h13] at h; linear_combination h
    have h41_52 : a 4 1 + a 5 2 = 0 := (mul_eq_zero.mp e45).resolve_left (neg_ne_zero.mpr hc₁)
    have h20_41 : a 2 0 + a 4 1 = 0 := (mul_eq_zero.mp e24).resolve_left (neg_ne_zero.mpr hc₂)
    have h52 : a 5 2 = 0 := (mul_eq_zero.mp (show (c₁ + c₂) * a 5 2 = 0 by linear_combination -e25 - c₁ * h20_41 + c₁ * h41_52)).resolve_left hc₁₂
    have h41 : a 4 1 = 0 := by linear_combination h41_52 - h52
    have h20 : a 2 0 = 0 := by linear_combination h20_41 - h41
    have h31_53 : a 3 1 + a 5 3 = 0 := (mul_eq_zero.mp e35).resolve_left (neg_ne_zero.mpr hc₁)
    have h10_31 : a 1 0 + a 3 1 = 0 := (mul_eq_zero.mp e13).resolve_left hc₁₂
    have h53 : a 5 3 = 0 := (mul_eq_zero.mp (show (c₁ + c₂) * a 5 3 = 0 by linear_combination -e15 - c₁ * h10_31 + c₁ * h31_53)).resolve_left hc₁₂
    have h31 : a 3 1 = 0 := by linear_combination h31_53 - h53
    have h10 : a 1 0 = 0 := by linear_combination h10_31 - h31
    have h32_43 : a 3 2 + a 4 3 = 0 := (mul_eq_zero.mp e34).resolve_left (neg_ne_zero.mpr hc₁)
    have h00_32 : a 0 0 + a 3 2 = 0 := (mul_eq_zero.mp e03).resolve_left hc₁₂
    have h43 : a 4 3 = 0 := (mul_eq_zero.mp (show c₁ * a 4 3 = 0 by linear_combination e04 + c₂ * h00_32 - c₂ * h32_43)).resolve_left hc₁
    have h32 : a 3 2 = 0 := by linear_combination h32_43 - h43
    have h00 : a 0 0 = 0 := by linear_combination h00_32 - h32
    have h12_23 : a 1 2 + a 2 3 = 0 := (mul_eq_zero.mp e12).resolve_left (neg_ne_zero.mpr hc₂)
    have h01_12 : a 0 1 + a 1 2 = 0 := (mul_eq_zero.mp e01).resolve_left hc₁₂
    have h23 : a 2 3 = 0 := (mul_eq_zero.mp (show c₁ * a 2 3 = 0 by linear_combination e02 + c₂ * h01_12 - c₂ * h12_23)).resolve_left hc₁
    have h12 : a 1 2 = 0 := by linear_combination h12_23 - h23
    have h01 : a 0 1 = 0 := by linear_combination h01_12 - h12
    exact all_zero_of_dead12_alive12 hd h00 h01 h10 h12 h20 h23 h31 h32 h41 h43 h52 h53
  · have e45 : -c₁ * a 4 1 - c₂ * a 5 2 = 0 := by
      have h := hp 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h40, h42, h50, h51] at h; linear_combination h
    have e35 : -c₁ * a 3 1 - c₂ * a 5 3 = 0 := by
      have h := hp 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h30, h33, h50, h51] at h; linear_combination h
    have e34 : -c₂ * (a 3 2 + a 4 3) = 0 := by
      have h := hp 3 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h30, h33, h40, h42] at h; linear_combination h
    have e25 : (c₁ + c₂) * a 5 2 - c₁ * a 2 0 = 0 := by
      have h := hp 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h21, h22, h50, h51] at h; linear_combination h
    have e24 : (c₁ + c₂) * (a 2 0 + a 4 1) = 0 := by
      have h := hp 2 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h21, h22, h40, h42] at h; linear_combination h
    have e15 : (c₁ + c₂) * a 5 3 - c₁ * a 1 0 = 0 := by
      have h := hp 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h11, h13, h50, h51] at h; linear_combination h
    have e13 : -c₂ * (a 1 0 + a 3 1) = 0 := by
      have h := hp 1 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h11, h13, h30, h33] at h; linear_combination h
    have e12 : (c₁ + c₂) * (a 1 2 + a 2 3) = 0 := by
      have h := hp 1 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h11, h13, h21, h22] at h; linear_combination h
    have e04 : (c₁ + c₂) * a 0 0 - c₁ * a 4 3 = 0 := by
      have h := hp 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h40, h42] at h; linear_combination h
    have e03 : -c₂ * a 0 0 - c₁ * a 3 2 = 0 := by
      have h := hp 0 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h30, h33] at h; linear_combination h
    have e02 : (c₁ + c₂) * a 0 1 - c₁ * a 2 3 = 0 := by
      have h := hp 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h21, h22] at h; linear_combination h
    have e01 : -c₂ * a 0 1 - c₁ * a 1 2 = 0 := by
      have h := hp 0 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h11, h13] at h; linear_combination h
    have h20_41 : a 2 0 + a 4 1 = 0 := (mul_eq_zero.mp e24).resolve_left hc₁₂
    have h52 : a 5 2 = 0 := (mul_eq_zero.mp (show c₁ * a 5 2 = 0 by linear_combination e25 + e45 + c₁ * h20_41)).resolve_left hc₁
    have h41 : a 4 1 = 0 := (mul_eq_zero.mp (show c₁ * a 4 1 = 0 by linear_combination -e45 - c₂ * h52)).resolve_left hc₁
    have h20 : a 2 0 = 0 := by linear_combination h20_41 - h41
    have h10_31 : a 1 0 + a 3 1 = 0 := (mul_eq_zero.mp e13).resolve_left (neg_ne_zero.mpr hc₂)
    have h53 : a 5 3 = 0 := (mul_eq_zero.mp (show c₁ * a 5 3 = 0 by linear_combination e15 + e35 + c₁ * h10_31)).resolve_left hc₁
    have h31 : a 3 1 = 0 := (mul_eq_zero.mp (show c₁ * a 3 1 = 0 by linear_combination -e35 - c₂ * h53)).resolve_left hc₁
    have h10 : a 1 0 = 0 := by linear_combination h10_31 - h31
    have h32_43 : a 3 2 + a 4 3 = 0 := (mul_eq_zero.mp e34).resolve_left (neg_ne_zero.mpr hc₂)
    have h00 : a 0 0 = 0 := (mul_eq_zero.mp (show c₁ * a 0 0 = 0 by linear_combination e04 + e03 + c₁ * h32_43)).resolve_left hc₁
    have h43 : a 4 3 = 0 := (mul_eq_zero.mp (show c₁ * a 4 3 = 0 by linear_combination -e04 + (c₁ + c₂) * h00)).resolve_left hc₁
    have h32 : a 3 2 = 0 := by linear_combination h32_43 - h43
    have h12_23 : a 1 2 + a 2 3 = 0 := (mul_eq_zero.mp e12).resolve_left hc₁₂
    have h01 : a 0 1 = 0 := (mul_eq_zero.mp (show c₁ * a 0 1 = 0 by linear_combination e02 + e01 + c₁ * h12_23)).resolve_left hc₁
    have h23 : a 2 3 = 0 := (mul_eq_zero.mp (show c₁ * a 2 3 = 0 by linear_combination -e02 + (c₁ + c₂) * h01)).resolve_left hc₁
    have h12 : a 1 2 = 0 := by linear_combination h12_23 - h23
    exact all_zero_of_dead12_alive12 hd h00 h01 h10 h12 h20 h23 h31 h32 h41 h43 h52 h53
  · have hne4 : (4 : Fin 5) ≠ 0 ∧ (4 : Fin 5) ≠ 2 := by decide
    have e45 : (c₁ + c₂) * (a 4 1 + a 5 2) = 0 := by
      have h := hp 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h40, h42, h50, h51] at h; linear_combination h
    have e35 : (c₁ + c₂) * (a 3 1 + a 5 3) = 0 := by
      have h := hp 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h30, h33, h50, h51] at h; linear_combination h
    have e34 : (c₁ + c₂) * (a 3 2 + a 4 3) = 0 := by
      have h := hp 3 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h30, h33, h40, h42] at h; linear_combination h
    have e25 : (c₁ + c₂) * a 2 0 - c₂ * a 5 2 = 0 := by
      have h := hp 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h21, h22, h50, h51] at h; linear_combination h
    have e24 : -c₂ * (a 2 0 + a 4 1) = 0 := by
      have h := hp 2 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h21, h22, h40, h42] at h; linear_combination h
    have e15 : (c₁ + c₂) * a 1 0 - c₂ * a 5 3 = 0 := by
      have h := hp 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h11, h13, h50, h51] at h; linear_combination h
    have e13 : -c₁ * (a 1 0 + a 3 1) = 0 := by
      have h := hp 1 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h11, h13, h30, h33] at h; linear_combination h
    have e12 : -c₂ * (a 1 2 + a 2 3) = 0 := by
      have h := hp 1 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h11, h13, h21, h22] at h; linear_combination h
    have e04 : -c₂ * a 0 0 - c₁ * a 4 3 = 0 := by
      have h := hp 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h03, h40, h42] at h; linear_combination h
    have e03 : -c₁ * (a 0 0 + a 3 2) = 0 := by
      have h := hp 0 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h03, h30, h33] at h; linear_combination h
    have e02 : -c₂ * a 0 1 - c₁ * a 2 3 = 0 := by
      have h := hp 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h03, h21, h22] at h; linear_combination h
    have e01 : -c₁ * (a 0 1 + a 1 2) = 0 := by
      have h := hp 0 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h03, h11, h13] at h; linear_combination h
    have h41_52 : a 4 1 + a 5 2 = 0 := (mul_eq_zero.mp e45).resolve_left hc₁₂
    have h20_41 : a 2 0 + a 4 1 = 0 := (mul_eq_zero.mp e24).resolve_left (neg_ne_zero.mpr hc₂)
    have h52 : a 5 2 = 0 := (mul_eq_zero.mp (show c₁ * a 5 2 = 0 by linear_combination e25 - (c₁ + c₂) * h20_41 + (c₁ + c₂) * h41_52)).resolve_left hc₁
    have h41 : a 4 1 = 0 := by linear_combination h41_52 - h52
    have h20 : a 2 0 = 0 := by linear_combination h20_41 - h41
    have h31_53 : a 3 1 + a 5 3 = 0 := (mul_eq_zero.mp e35).resolve_left hc₁₂
    have h10_31 : a 1 0 + a 3 1 = 0 := (mul_eq_zero.mp e13).resolve_left (neg_ne_zero.mpr hc₁)
    have h53 : a 5 3 = 0 := (mul_eq_zero.mp (show c₁ * a 5 3 = 0 by linear_combination e15 - (c₁ + c₂) * h10_31 + (c₁ + c₂) * h31_53)).resolve_left hc₁
    have h31 : a 3 1 = 0 := by linear_combination h31_53 - h53
    have h10 : a 1 0 = 0 := by linear_combination h10_31 - h31
    have h32_43 : a 3 2 + a 4 3 = 0 := (mul_eq_zero.mp e34).resolve_left hc₁₂
    have h00_32 : a 0 0 + a 3 2 = 0 := (mul_eq_zero.mp e03).resolve_left (neg_ne_zero.mpr hc₁)
    have h43 : a 4 3 = 0 := (mul_eq_zero.mp (show (c₁ + c₂) * a 4 3 = 0 by linear_combination -e04 - c₂ * h00_32 + c₂ * h32_43)).resolve_left hc₁₂
    have h32 : a 3 2 = 0 := by linear_combination h32_43 - h43
    have h00 : a 0 0 = 0 := by linear_combination h00_32 - h32
    have h12_23 : a 1 2 + a 2 3 = 0 := (mul_eq_zero.mp e12).resolve_left (neg_ne_zero.mpr hc₂)
    have h01_12 : a 0 1 + a 1 2 = 0 := (mul_eq_zero.mp e01).resolve_left (neg_ne_zero.mpr hc₁)
    have h23 : a 2 3 = 0 := (mul_eq_zero.mp (show (c₁ + c₂) * a 2 3 = 0 by linear_combination -e02 - c₂ * h01_12 + c₂ * h12_23)).resolve_left hc₁₂
    have h12 : a 1 2 = 0 := by linear_combination h12_23 - h23
    have h01 : a 0 1 = 0 := by linear_combination h01_12 - h12
    exact all_zero_of_dead12_alive12 hd h00 h01 h10 h12 h20 h23 h31 h32 h41 h43 h52 h53

set_option maxHeartbeats 800000 in
/-- **`c₂ = 0` `H2` Classification:**
At `c₂ = 0, c₁ ≠ 0`, `H2` failure at `ic = 0` or `ic = 4` forces `W_B = C (a 5 2) * E1Poly`,
and `H2` failure at `ic = 2` forces `W_B = C (-a 5 3) * E2Poly`! -/
theorem h2_fail_c2_zero [CharZero K] {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ s : K} (hc₁ : c₁ ≠ 0) (hs : s ≠ 0)
    {W_B : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 3)
    (hH2_fail : ∀ (e : Fin 6 → K) (u : K),
      eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ 0 r) * u + eval e (starCPolyC ic c₁ 0 r)) / s)) W_B = 0) :
    (∃ lam : K, W_B = C lam * E1Poly) ∨ (∃ lam : K, W_B = C lam * E2Poly) := by
  obtain ⟨hu1, hu0⟩ := h2_fail_extract_u1_u0 hs hWB_ma hWB_supp hH2_fail
  have hd : Dead12 (yCoeff3 W_B) := h2_fail_dead12 hic (Or.inl hc₁) hu0
  obtain ⟨h02, h03, h11, h13, h21, h22, h30, h33, h40, h42, h50, h51⟩ := hd
  set a := yCoeff3 W_B
  have hp (i j : Fin 6) := h2_u1_pair hu1 i j
  have hrecon (F : MvPolynomial (Vertex 4) K) (hF_eq : ∀ e y, eval (vec23 e y) W_B = eval (vec23 e y) F)
      (hF_supp : ∀ d ∈ F.support, ∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) : W_B = F := by
    refine MvPolynomial.funext fun x ↦ ?_
    have hev (P : MvPolynomial (Vertex 4) K)
        (hP : ∀ d ∈ P.support, ∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) :
        eval x P = eval (vec23 (fun k ↦ x (w2Vert4 k)) (fun r ↦ x (lagW3 r))) P := by
      rw [P.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      dsimp only; congr 1; unfold vec23
      rcases hP d hd v hv with h2 | h3
      · rw [ite_eq_left h2]; dsimp only; rw [w2Vert4_w2Idx4_kw v h2]
      · rw [ite_eq_right (by omega : Cube.weight v ≠ 2), ite_eq_left h3]; dsimp only; rw [lagW3_lagW3Idx_kw v h3]
    rw [hev W_B (fun d hd ↦ (hWB_supp d hd).1), hev F hF_supp, hF_eq]
  have hE1_supp (lam : K) : ∀ d ∈ (C lam * E1Poly : MvPolynomial (Vertex 4) K).support,
      ∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3 := by
    intro d hd v hv
    by_contra hnot; push Not at hnot
    have hdv : d v ≠ 0 := Finsupp.mem_support_iff.mp hv
    have hdeg : (C lam * E1Poly : MvPolynomial (Vertex 4) K).degreeOf v = 0 := by
      unfold E1Poly
      have hne (w : Vertex 4) (hw : Cube.weight w = 2 ∨ Cube.weight w = 3) : w ≠ v := fun h ↦ by
        subst h; exact hw.elim hnot.1 hnot.2
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans ?_)
      rw [degreeOf_C, zero_add]
      refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans (by
          have h1 := degreeOf_sub_le v (X (w2Vert4 0) : MvPolynomial (Vertex 4) K) (X (w2Vert4 4))
          simp only [degreeOf_X, ite_eq_right (hne _ (Or.inl (wt_w2Vert4_kw 0))).symm,
            ite_eq_right (hne _ (Or.inl (wt_w2Vert4_kw 4))).symm,
            ite_eq_right (hne _ (Or.inr (wt_lagW3_kw 1))).symm] at h1 ⊢; omega)
      · refine (degreeOf_mul_le v _ _).trans (by
          have h1 := degreeOf_sub_le v (X (w2Vert4 1) : MvPolynomial (Vertex 4) K) (X (w2Vert4 5))
          simp only [degreeOf_X, ite_eq_right (hne _ (Or.inl (wt_w2Vert4_kw 1))).symm,
            ite_eq_right (hne _ (Or.inl (wt_w2Vert4_kw 5))).symm,
            ite_eq_right (hne _ (Or.inr (wt_lagW3_kw 2))).symm] at h1 ⊢; omega)
    have := monomial_le_degreeOf v hd; omega
  have hE2_supp (lam : K) : ∀ d ∈ (C lam * E2Poly : MvPolynomial (Vertex 4) K).support,
      ∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3 := by
    intro d hd v hv
    by_contra hnot; push Not at hnot
    have hdv : d v ≠ 0 := Finsupp.mem_support_iff.mp hv
    have hdeg : (C lam * E2Poly : MvPolynomial (Vertex 4) K).degreeOf v = 0 := by
      unfold E2Poly
      have hne (w : Vertex 4) (hw : Cube.weight w = 2 ∨ Cube.weight w = 3) : w ≠ v := fun h ↦ by
        subst h; exact hw.elim hnot.1 hnot.2
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans ?_)
      rw [degreeOf_C, zero_add]
      refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans (by
          have h1 := degreeOf_sub_le v (X (w2Vert4 0) : MvPolynomial (Vertex 4) K) (X (w2Vert4 1))
          simp only [degreeOf_X, ite_eq_right (hne _ (Or.inl (wt_w2Vert4_kw 0))).symm,
            ite_eq_right (hne _ (Or.inl (wt_w2Vert4_kw 1))).symm,
            ite_eq_right (hne _ (Or.inr (wt_lagW3_kw 0))).symm] at h1 ⊢; omega)
      · refine (degreeOf_mul_le v _ _).trans (by
          have h1 := degreeOf_sub_le v (X (w2Vert4 4) : MvPolynomial (Vertex 4) K) (X (w2Vert4 5))
          simp only [degreeOf_X, ite_eq_right (hne _ (Or.inl (wt_w2Vert4_kw 4))).symm,
            ite_eq_right (hne _ (Or.inl (wt_w2Vert4_kw 5))).symm,
            ite_eq_right (hne _ (Or.inr (wt_lagW3_kw 3))).symm] at h1 ⊢; omega)
    have := monomial_le_degreeOf v hd; omega
  rcases hic with rfl | rfl | rfl
  · left; refine ⟨a 5 2, ?_⟩
    have h41_52 : a 4 1 + a 5 2 = 0 := (mul_eq_zero.mp (show -c₁ * (a 4 1 + a 5 2) = 0 by
      have h := hp 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h40, h42, h50, h51] at h; linear_combination h)).resolve_left (neg_ne_zero.mpr hc₁)
    have h31_53 : a 3 1 + a 5 3 = 0 := (mul_eq_zero.mp (show -c₁ * (a 3 1 + a 5 3) = 0 by
      have h := hp 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h30, h33, h50, h51] at h; linear_combination h)).resolve_left (neg_ne_zero.mpr hc₁)
    have h32_43 : a 3 2 + a 4 3 = 0 := (mul_eq_zero.mp (show -c₁ * (a 3 2 + a 4 3) = 0 by
      have h := hp 3 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h30, h33, h40, h42] at h; linear_combination h)).resolve_left (neg_ne_zero.mpr hc₁)
    have h20 : a 2 0 = 0 := by
      have h := hp 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h21, h50, h51] at h; exact h.resolve_right hc₁
    have h10 : a 1 0 = 0 := by
      have h := hp 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h11, h50, h51] at h; exact h.resolve_right hc₁
    have h31 : a 3 1 = 0 := (mul_eq_zero.mp (show c₁ * (a 1 0 + a 3 1) = 0 by
      have h := hp 1 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h11, h13, h30, h33] at h; linear_combination h)).resolve_left hc₁ |> fun h ↦ by linear_combination h - h10
    have h53 : a 5 3 = 0 := by linear_combination h31_53 - h31
    have h43 : a 4 3 = 0 := by
      have h := hp 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h03, h42] at h; exact h.resolve_right hc₁
    have h32 : a 3 2 = 0 := by linear_combination h32_43 - h43
    have h00 : a 0 0 = 0 := (mul_eq_zero.mp (show c₁ * (a 0 0 + a 3 2) = 0 by
      have h := hp 0 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h03, h30, h33] at h; linear_combination h)).resolve_left hc₁ |> fun h ↦ by linear_combination h - h32
    have h23 : a 2 3 = 0 := by
      have h := hp 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h03, h22] at h; exact h.resolve_right hc₁
    have h12_41 : a 1 2 = a 4 1 := by
      have h := (mul_eq_zero.mp (show c₁ * (-a 1 2 + a 4 1) = 0 by
        have h' := hp 1 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h11, h42] at h'; linear_combination h')).resolve_left hc₁
      linear_combination -h
    have h01_12 : a 0 1 + a 1 2 = 0 := (mul_eq_zero.mp (show c₁ * (a 0 1 + a 1 2) = 0 by
      have h := hp 0 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h03, h11, h13] at h; linear_combination h)).resolve_left hc₁
    have h41 : a 4 1 = -a 5 2 := by linear_combination h41_52
    have h12 : a 1 2 = -a 5 2 := by rw [h12_41, h41]
    have h01 : a 0 1 = a 5 2 := by linear_combination h01_12 - h12
    refine hrecon (C (a 5 2) * E1Poly) (fun e y ↦ ?_) (hE1_supp _)
    have hPe0 : eval (vec23 e 0) W_B = 0 := by
      have h0 := hH2_fail e 0
      rw [eval_vec23_wDeg3 hWB_ma hWB_supp] at h0
      simp only [Fin.sum_univ_six, Fin.sum_univ_four, a, h00, h01, h02, h03, h10, h11, h12, h13,
        h20, h21, h22, h23, h30, h31, h32, h33, h40, h41, h42, h43, h50, h51, h53,
        starLPolyC, starCPolyC, ↓reduceIte, map_sub, map_add, map_mul, map_neg, eval_C, eval_X] at h0
      linear_combination h0
    rw [eval_vec23_wDeg3 hWB_ma hWB_supp, hPe0, zero_add, map_mul, eval_C, eval_vec23_E1Poly]
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, a, h00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33, h40, h41, h42, h43, h50, h51, h53]; ring
  · right; refine ⟨-a 5 3, ?_⟩
    have h41 : a 4 1 = 0 := by
      have h := hp 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h40, h50, h51] at h; exact h.resolve_right hc₁
    have h31 : a 3 1 = 0 := by
      have h := hp 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h30, h50, h51] at h; exact h.resolve_right hc₁
    have h20 : a 2 0 = 0 := (mul_eq_zero.mp (show c₁ * (a 2 0 + a 4 1) = 0 by
      have h := hp 2 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h21, h22, h40, h42] at h; linear_combination h)).resolve_left hc₁ |> fun h ↦ by linear_combination h - h41
    have h52 : a 5 2 = 0 := (mul_eq_zero.mp (show c₁ * (-a 2 0 + a 5 2) = 0 by
      have h := hp 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h21, h22, h50, h51] at h; linear_combination h)).resolve_left hc₁ |> fun h ↦ by linear_combination h + h20
    have h32 : a 3 2 = 0 := by
      have h := hp 0 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h33] at h; exact h.resolve_right hc₁
    have h12 : a 1 2 = 0 := by
      have h := hp 0 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h13] at h; exact h.resolve_right hc₁
    have h23 : a 2 3 = 0 := (mul_eq_zero.mp (show c₁ * (a 1 2 + a 2 3) = 0 by
      have h := hp 1 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h11, h13, h21, h22] at h; linear_combination h)).resolve_left hc₁ |> fun h ↦ by linear_combination h - h12
    have h01 : a 0 1 = 0 := (mul_eq_zero.mp (show c₁ * (a 0 1 - a 2 3) = 0 by
      have h := hp 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h21, h22] at h; linear_combination h)).resolve_left hc₁ |> fun h ↦ by linear_combination h + h23
    have h10 : a 1 0 = a 5 3 := by
      have h := (mul_eq_zero.mp (show c₁ * (-a 1 0 + a 5 3) = 0 by
        have h' := hp 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h11, h13, h50, h51] at h'; linear_combination h')).resolve_left hc₁
      linear_combination -h
    have h43 : a 4 3 = -a 5 3 := by
      have h := (mul_eq_zero.mp (show c₁ * (a 1 0 + a 4 3) = 0 by
        have h' := hp 1 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h13, h40] at h'; linear_combination h')).resolve_left hc₁
      linear_combination h - h10
    have h00 : a 0 0 = -a 5 3 := by
      have h := (mul_eq_zero.mp (show c₁ * (a 0 0 - a 4 3) = 0 by
        have h' := hp 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h40, h42] at h'; linear_combination h')).resolve_left hc₁
      linear_combination h + h43
    refine hrecon (C (-a 5 3) * E2Poly) (fun e y ↦ ?_) (hE2_supp _)
    have hPe0 : eval (vec23 e 0) W_B = 0 := by
      have h0 := hH2_fail e 0
      rw [eval_vec23_wDeg3 hWB_ma hWB_supp] at h0
      simp only [Fin.sum_univ_six, Fin.sum_univ_four, a, h00, h01, h02, h03, h10, h11, h12, h13,
        h20, h21, h22, h23, h30, h31, h32, h33, h40, h41, h42, h43, h50, h51, h52,
        starLPolyC, starCPolyC, show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte,
        map_sub, map_add, map_mul, map_neg, eval_C, eval_X] at h0
      linear_combination h0
    rw [eval_vec23_wDeg3 hWB_ma hWB_supp, hPe0, zero_add, map_mul, eval_C, eval_vec23_E2Poly]
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, a, h00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33, h40, h41, h42, h43, h50, h51, h52]; ring
  · left; refine ⟨a 5 2, ?_⟩
    have hne4 : (4 : Fin 5) ≠ 0 ∧ (4 : Fin 5) ≠ 2 := by decide
    have h41_52 : a 4 1 + a 5 2 = 0 := (mul_eq_zero.mp (show c₁ * (a 4 1 + a 5 2) = 0 by
      have h := hp 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h40, h42, h50, h51] at h; linear_combination h)).resolve_left hc₁
    have h31_53 : a 3 1 + a 5 3 = 0 := (mul_eq_zero.mp (show c₁ * (a 3 1 + a 5 3) = 0 by
      have h := hp 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h30, h33, h50, h51] at h; linear_combination h)).resolve_left hc₁
    have h32_43 : a 3 2 + a 4 3 = 0 := (mul_eq_zero.mp (show c₁ * (a 3 2 + a 4 3) = 0 by
      have h := hp 3 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h30, h33, h40, h42] at h; linear_combination h)).resolve_left hc₁
    have h20 : a 2 0 = 0 := by
      have h := hp 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h21, h50, h51] at h; exact h.resolve_right hc₁
    have h10 : a 1 0 = 0 := by
      have h := hp 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h11, h50, h51] at h; exact h.resolve_right hc₁
    have h31 : a 3 1 = 0 := (mul_eq_zero.mp (show -c₁ * (a 1 0 + a 3 1) = 0 by
      have h := hp 1 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h11, h13, h30, h33] at h; linear_combination h)).resolve_left (neg_ne_zero.mpr hc₁) |> fun h ↦ by linear_combination h - h10
    have h53 : a 5 3 = 0 := by linear_combination h31_53 - h31
    have h43 : a 4 3 = 0 := by
      have h := hp 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h03, h42] at h; exact h.resolve_right hc₁
    have h32 : a 3 2 = 0 := by linear_combination h32_43 - h43
    have h00 : a 0 0 = 0 := (mul_eq_zero.mp (show -c₁ * (a 0 0 + a 3 2) = 0 by
      have h := hp 0 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h03, h30, h33] at h; linear_combination h)).resolve_left (neg_ne_zero.mpr hc₁) |> fun h ↦ by linear_combination h - h32
    have h23 : a 2 3 = 0 := by
      have h := hp 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h03, h22] at h; exact h.resolve_right hc₁
    have h12_41 : a 1 2 = a 4 1 := by
      have h := (mul_eq_zero.mp (show c₁ * (a 1 2 - a 4 1) = 0 by
        have h' := hp 1 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h11, h42] at h'; linear_combination h')).resolve_left hc₁
      linear_combination h
    have h01_12 : a 0 1 + a 1 2 = 0 := (mul_eq_zero.mp (show -c₁ * (a 0 1 + a 1 2) = 0 by
      have h := hp 0 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h03, h11, h13] at h; linear_combination h)).resolve_left (neg_ne_zero.mpr hc₁)
    have h41 : a 4 1 = -a 5 2 := by linear_combination h41_52
    have h12 : a 1 2 = -a 5 2 := by rw [h12_41, h41]
    have h01 : a 0 1 = a 5 2 := by linear_combination h01_12 - h12
    refine hrecon (C (a 5 2) * E1Poly) (fun e y ↦ ?_) (hE1_supp _)
    have hPe0 : eval (vec23 e 0) W_B = 0 := by
      have h0 := hH2_fail e 0
      rw [eval_vec23_wDeg3 hWB_ma hWB_supp] at h0
      simp only [Fin.sum_univ_six, Fin.sum_univ_four, a, h00, h01, h02, h03, h10, h11, h12, h13,
        h20, h21, h22, h23, h30, h31, h32, h33, h40, h41, h42, h43, h50, h51, h53,
        starLPolyC, starCPolyC, hne4.1, hne4.2, ↓reduceIte,
        map_sub, map_add, map_mul, map_neg, eval_C, eval_X] at h0
      linear_combination h0
    rw [eval_vec23_wDeg3 hWB_ma hWB_supp, hPe0, zero_add, map_mul, eval_C, eval_vec23_E1Poly]
    simp only [Fin.sum_univ_six, Fin.sum_univ_four, a, h00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33, h40, h41, h42, h43, h50, h51, h53]; ring

set_option maxHeartbeats 600000 in
/-- Parametrization of `H2(ic)` nullspace at `c₁ + c₂ = 0` (`c₁ ≠ 0`). -/
private theorem h2_c1_add_c2_zero_param {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₁ : K} (hc₁ : c₁ ≠ 0) {a : Fin 6 → Fin 4 → K} (hd : Dead12 a)
    (hu1 : ∀ e : Fin 6 → K, ∑ k : Fin 6, ∑ r : Fin 4, a k r * e k * eval e (starLPolyC ic c₁ (-c₁) r) = 0) :
    (ic = 0 → a 0 0 = 0 ∧ a 0 1 = 0 ∧ a 1 0 = a 5 3 ∧ a 1 2 = a 4 3 + a 5 3 ∧ a 2 0 = a 5 2 ∧
      a 2 3 = -(a 4 3 + a 5 3) ∧ a 3 1 = -a 5 3 ∧ a 3 2 = -a 4 3 ∧ a 4 1 = -a 5 2) ∧
    (ic = 2 → a 0 0 = 0 ∧ a 0 1 = -a 5 2 ∧ a 1 0 = 0 ∧ a 1 2 = -a 5 2 ∧ a 2 0 = 0 ∧
      a 2 3 = 0 ∧ a 3 1 = 0 ∧ a 3 2 = 0 ∧ a 4 1 = a 5 2 ∧ a 4 3 = 0 ∧ a 5 3 = 0) ∧
    (ic = 4 → a 5 2 = 0 ∧ a 5 3 = 0 ∧ a 0 0 = a 4 3 ∧ a 0 1 = a 2 3 ∧ a 1 0 = a 4 1 - a 4 3 ∧
      a 1 2 = -a 2 3 ∧ a 2 0 = -a 4 1 ∧ a 3 1 = -(a 4 1 - a 4 3) ∧ a 3 2 = -a 4 3) := by
  obtain ⟨h02, h03, h11, h13, h21, h22, h30, h33, h40, h42, h50, h51⟩ := hd
  have hp (i j : Fin 6) := h2_u1_pair hu1 i j
  rcases hic with rfl | rfl | rfl
  · refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    have h41 : a 4 1 = -a 5 2 := by
      have h := (mul_eq_zero.mp (show -c₁ * (a 4 1 + a 5 2) = 0 by
        have h' := hp 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h40, h42, h50, h51] at h'; linear_combination h')).resolve_left (neg_ne_zero.mpr hc₁)
      linear_combination h
    have h31 : a 3 1 = -a 5 3 := by
      have h := (mul_eq_zero.mp (show -c₁ * (a 3 1 + a 5 3) = 0 by
        have h' := hp 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h30, h33, h50, h51] at h'; linear_combination h')).resolve_left (neg_ne_zero.mpr hc₁)
      linear_combination h
    have h32 : a 3 2 = -a 4 3 := by
      have h := (mul_eq_zero.mp (show -c₁ * (a 3 2 + a 4 3) = 0 by
        have h' := hp 3 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h30, h33, h40, h42] at h'; linear_combination h')).resolve_left (neg_ne_zero.mpr hc₁)
      linear_combination h
    have h20 : a 2 0 = a 5 2 := by
      have h := (mul_eq_zero.mp (show c₁ * (-a 2 0 + a 5 2) = 0 by
        have h' := hp 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h21, h22, h50, h51] at h'; linear_combination h')).resolve_left hc₁
      linear_combination -h
    have h10 : a 1 0 = a 5 3 := by
      have h := (mul_eq_zero.mp (show c₁ * (-a 1 0 + a 5 3) = 0 by
        have h' := hp 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h11, h13, h50, h51] at h'; linear_combination h')).resolve_left hc₁
      linear_combination -h
    have h00 : a 0 0 = 0 := by
      have h' := hp 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h40, h42] at h'; exact h'.resolve_right hc₁
    have h01 : a 0 1 = 0 := by
      have h' := hp 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h21, h22] at h'; exact h'.resolve_right hc₁
    have h12 : a 1 2 = a 4 3 + a 5 3 := by
      have h := (mul_eq_zero.mp (show c₁ * (-a 1 2 + a 1 0 + a 4 3) = 0 by
        have h' := hp 1 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h13, h40, h42] at h'; linear_combination h')).resolve_left hc₁
      linear_combination -h + h10
    have h23 : a 2 3 = -(a 4 3 + a 5 3) := by
      have h := (mul_eq_zero.mp (show c₁ * (a 1 2 + a 2 3) = 0 by
        have h' := hp 1 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h11, h13, h21, h22] at h'; linear_combination h')).resolve_left hc₁
      linear_combination h - h12
    exact ⟨h00, h01, h10, h12, h20, h23, h31, h32, h41⟩
  · refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
    have h20 : a 2 0 = 0 := by
      have h' := hp 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h21, h50, h51] at h'; exact h'.resolve_right hc₁
    have h10 : a 1 0 = 0 := by
      have h' := hp 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h11, h50, h51] at h'; exact h'.resolve_right hc₁
    have h31 : a 3 1 = 0 := (mul_eq_zero.mp (show c₁ * (a 1 0 + a 3 1) = 0 by
      have h' := hp 1 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h11, h13, h30, h33] at h'; linear_combination h')).resolve_left hc₁ |> fun h ↦ by linear_combination h - h10
    have h53 : a 5 3 = 0 := (mul_eq_zero.mp (show c₁ * (-a 3 1 + a 5 3) = 0 by
      have h' := hp 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h30, h33, h50, h51] at h'; linear_combination h')).resolve_left hc₁ |> fun h ↦ by linear_combination h + h31
    have h43 : a 4 3 = 0 := by
      have h' := hp 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h42] at h'; exact h'.resolve_right hc₁
    have h32 : a 3 2 = 0 := (mul_eq_zero.mp (show c₁ * (a 3 2 + a 4 3) = 0 by
      have h' := hp 3 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h30, h33, h40, h42] at h'; linear_combination h')).resolve_left hc₁ |> fun h ↦ by linear_combination h - h43
    have h00 : a 0 0 = 0 := (mul_eq_zero.mp (show c₁ * (a 0 0 - a 3 2) = 0 by
      have h' := hp 0 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h30, h33] at h'; linear_combination h')).resolve_left hc₁ |> fun h ↦ by linear_combination h + h32
    have h23 : a 2 3 = 0 := by
      have h' := hp 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h22] at h'; exact h'.resolve_right hc₁
    have h41 : a 4 1 = a 5 2 := by
      have h := (mul_eq_zero.mp (show c₁ * (-a 4 1 + a 5 2) = 0 by
        have h' := hp 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h40, h42, h50, h51] at h'; linear_combination h')).resolve_left hc₁
      linear_combination -h
    have h01 : a 0 1 = -a 5 2 := by
      have h := (mul_eq_zero.mp (show -c₁ * (a 0 0 + a 0 1 + a 5 2 + a 5 3) = 0 by
        have h' := hp 0 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h50, h51] at h'; linear_combination h')).resolve_left (neg_ne_zero.mpr hc₁)
      linear_combination h - h00 - h53
    have h12 : a 1 2 = -a 5 2 := by
      have h := (mul_eq_zero.mp (show c₁ * (a 0 1 - a 1 2) = 0 by
        have h' := hp 0 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h03, h11, h13] at h'; linear_combination h')).resolve_left hc₁
      linear_combination -h + h01
    exact ⟨h00, h01, h10, h12, h20, h23, h31, h32, h41, h43, h53⟩
  · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
    have hne4 : (4 : Fin 5) ≠ 0 ∧ (4 : Fin 5) ≠ 2 := by decide
    have h52 : a 5 2 = 0 := by
      have h' := hp 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h21, h22, h51] at h'; exact h'.resolve_right hc₁
    have h53 : a 5 3 = 0 := by
      have h' := hp 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h11, h13, h51] at h'; exact h'.resolve_right hc₁
    have h20 : a 2 0 = -a 4 1 := by
      have h := (mul_eq_zero.mp (show c₁ * (a 2 0 + a 4 1) = 0 by
        have h' := hp 2 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h21, h22, h40, h42] at h'; linear_combination h')).resolve_left hc₁
      linear_combination h
    have h00 : a 0 0 = a 4 3 := by
      have h := (mul_eq_zero.mp (show c₁ * (a 0 0 - a 4 3) = 0 by
        have h' := hp 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h03, h40, h42] at h'; linear_combination h')).resolve_left hc₁
      linear_combination h
    have h32 : a 3 2 = -a 4 3 := by
      have h := (mul_eq_zero.mp (show -c₁ * (a 0 0 + a 3 2) = 0 by
        have h' := hp 0 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h03, h30, h33] at h'; linear_combination h')).resolve_left (neg_ne_zero.mpr hc₁)
      linear_combination h - h00
    have h01 : a 0 1 = a 2 3 := by
      have h := (mul_eq_zero.mp (show c₁ * (a 0 1 - a 2 3) = 0 by
        have h' := hp 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h03, h21, h22] at h'; linear_combination h')).resolve_left hc₁
      linear_combination h
    have h12 : a 1 2 = -a 2 3 := by
      have h := (mul_eq_zero.mp (show -c₁ * (a 0 1 + a 1 2) = 0 by
        have h' := hp 0 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h03, h11, h13] at h'; linear_combination h')).resolve_left (neg_ne_zero.mpr hc₁)
      linear_combination h - h01
    have h10 : a 1 0 = a 4 1 - a 4 3 := by
      have h := (mul_eq_zero.mp (show c₁ * (a 1 0 - a 4 1 + a 4 3) = 0 by
        have h' := hp 1 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h11, h13, h40] at h'; linear_combination h')).resolve_left hc₁
      linear_combination h
    have h31 : a 3 1 = -(a 4 1 - a 4 3) := by
      have h := (mul_eq_zero.mp (show -c₁ * (a 1 0 + a 3 1) = 0 by
        have h' := hp 1 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h11, h13, h30, h33] at h'; linear_combination h')).resolve_left (neg_ne_zero.mpr hc₁)
      linear_combination h - h10
    exact ⟨h52, h53, h00, h01, h10, h12, h20, h31, h32⟩

set_option maxHeartbeats 600000 in
/-- Parametrization of `H2(ic)` nullspace at `c₁ = 0` (`c₂ ≠ 0`). -/
private theorem h2_c1_zero_param {ic : Fin 5} (hic : ic = 0 ∨ ic = 2 ∨ ic = 4)
    {c₂ : K} (hc₂ : c₂ ≠ 0) {a : Fin 6 → Fin 4 → K} (hd : Dead12 a)
    (hu1 : ∀ e : Fin 6 → K, ∑ k : Fin 6, ∑ r : Fin 4, a k r * e k * eval e (starLPolyC ic 0 c₂ r) = 0) :
    (ic = 0 → a 5 2 = 0 ∧ a 5 3 = 0 ∧ a 0 0 = a 4 3 ∧ a 0 1 = a 2 3 ∧ a 1 0 = a 4 1 - a 4 3 ∧
      a 1 2 = -a 2 3 ∧ a 2 0 = -a 4 1 ∧ a 3 1 = -(a 4 1 - a 4 3) ∧ a 3 2 = -a 4 3) ∧
    (ic = 2 → a 0 0 = 0 ∧ a 0 1 = 0 ∧ a 5 2 = 0 ∧ a 5 3 = 0 ∧ a 1 0 = -a 3 1 ∧
      a 1 2 = -a 3 1 - a 4 1 + a 4 3 ∧ a 2 0 = -a 4 1 ∧ a 2 3 = a 3 1 + a 4 1 - a 4 3 ∧ a 3 2 = -a 4 3) ∧
    (ic = 4 → a 0 0 = 0 ∧ a 0 1 = 0 ∧ a 1 0 = a 5 3 ∧ a 1 2 = a 4 3 + a 5 3 ∧ a 2 0 = a 5 2 ∧
      a 2 3 = -(a 4 3 + a 5 3) ∧ a 3 1 = -a 5 3 ∧ a 3 2 = -a 4 3 ∧ a 4 1 = -a 5 2) := by
  obtain ⟨h02, h03, h11, h13, h21, h22, h30, h33, h40, h42, h50, h51⟩ := hd
  have hp (i j : Fin 6) := h2_u1_pair hu1 i j
  rcases hic with rfl | rfl | rfl
  · refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
    have h52 : a 5 2 = 0 := by
      have h' := hp 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h21, h22, h51] at h'; exact h'.resolve_right hc₂
    have h53 : a 5 3 = 0 := by
      have h' := hp 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h11, h13, h51] at h'; exact h'.resolve_right hc₂
    have h20 : a 2 0 = -a 4 1 := by
      have h := (mul_eq_zero.mp (show -c₂ * (a 2 0 + a 4 1) = 0 by
        have h' := hp 2 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h21, h22, h40, h42] at h'; linear_combination h')).resolve_left (neg_ne_zero.mpr hc₂)
      linear_combination h
    have h00 : a 0 0 = a 4 3 := by
      have h := (mul_eq_zero.mp (show c₂ * (-a 0 0 + a 4 3) = 0 by
        have h' := hp 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h03, h40, h42] at h'; linear_combination h')).resolve_left hc₂
      linear_combination -h
    have h32 : a 3 2 = -a 4 3 := by
      have h := (mul_eq_zero.mp (show c₂ * (a 0 0 + a 3 2) = 0 by
        have h' := hp 0 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h03, h30, h33] at h'; linear_combination h')).resolve_left hc₂
      linear_combination h - h00
    have h01 : a 0 1 = a 2 3 := by
      have h := (mul_eq_zero.mp (show c₂ * (-a 0 1 + a 2 3) = 0 by
        have h' := hp 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h03, h21, h22] at h'; linear_combination h')).resolve_left hc₂
      linear_combination -h
    have h12 : a 1 2 = -a 2 3 := by
      have h := (mul_eq_zero.mp (show c₂ * (a 0 1 + a 1 2) = 0 by
        have h' := hp 0 1; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h02, h03, h11, h13] at h'; linear_combination h')).resolve_left hc₂
      linear_combination h - h01
    have h10 : a 1 0 = a 4 1 - a 4 3 := by
      have h := (mul_eq_zero.mp (show c₂ * (-a 1 0 + a 4 1 - a 4 3) = 0 by
        have h' := hp 1 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h11, h13, h40] at h'; linear_combination h')).resolve_left hc₂
      linear_combination -h
    have h31 : a 3 1 = -(a 4 1 - a 4 3) := by
      have h := (mul_eq_zero.mp (show c₂ * (a 1 0 + a 3 1) = 0 by
        have h' := hp 1 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, h11, h13, h30, h33] at h'; linear_combination h')).resolve_left hc₂
      linear_combination h - h10
    exact ⟨h52, h53, h00, h01, h10, h12, h20, h31, h32⟩
  · refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
    have h52 : a 5 2 = 0 := by
      have h' := hp 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h40, h42, h50] at h'; exact h'.resolve_right hc₂
    have h53 : a 5 3 = 0 := by
      have h' := hp 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h30, h33, h50] at h'; exact h'.resolve_right hc₂
    have h00 : a 0 0 = 0 := by
      have h' := hp 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h40, h42] at h'; exact h'.resolve_right hc₂
    have h01 : a 0 1 = 0 := by
      have h' := hp 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h02, h21, h22] at h'; exact h'.resolve_right hc₂
    have h32 : a 3 2 = -a 4 3 := by
      have h := (mul_eq_zero.mp (show -c₂ * (a 3 2 + a 4 3) = 0 by
        have h' := hp 3 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h30, h33, h40, h42] at h'; linear_combination h')).resolve_left (neg_ne_zero.mpr hc₂)
      linear_combination h
    have h20 : a 2 0 = -a 4 1 := by
      have h := (mul_eq_zero.mp (show c₂ * (a 2 0 + a 4 1) = 0 by
        have h' := hp 2 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h21, h22, h40, h42] at h'; linear_combination h')).resolve_left hc₂
      linear_combination h
    have h10 : a 1 0 = -a 3 1 := by
      have h := (mul_eq_zero.mp (show -c₂ * (a 1 0 + a 3 1) = 0 by
        have h' := hp 1 3; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h11, h13, h30, h33] at h'; linear_combination h')).resolve_left (neg_ne_zero.mpr hc₂)
      linear_combination h
    have h12 : a 1 2 = -a 3 1 - a 4 1 + a 4 3 := by
      have h := (mul_eq_zero.mp (show c₂ * (a 1 0 - a 1 2 - a 4 1 + a 4 3) = 0 by
        have h' := hp 1 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h13, h40] at h'; linear_combination h')).resolve_left hc₂
      linear_combination -h + h10
    have h23 : a 2 3 = a 3 1 + a 4 1 - a 4 3 := by
      have h := (mul_eq_zero.mp (show c₂ * (a 1 2 + a 2 3) = 0 by
        have h' := hp 1 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, show (2 : Fin 5) ≠ 0 by decide, h11, h13, h21, h22] at h'; linear_combination h')).resolve_left hc₂
      linear_combination h - h12
    exact ⟨h00, h01, h52, h53, h10, h12, h20, h23, h32⟩
  · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
    have hne4 : (4 : Fin 5) ≠ 0 ∧ (4 : Fin 5) ≠ 2 := by decide
    have h41 : a 4 1 = -a 5 2 := by
      have h := (mul_eq_zero.mp (show c₂ * (a 4 1 + a 5 2) = 0 by
        have h' := hp 4 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h40, h42, h50, h51] at h'; linear_combination h')).resolve_left hc₂
      linear_combination h
    have h31 : a 3 1 = -a 5 3 := by
      have h := (mul_eq_zero.mp (show c₂ * (a 3 1 + a 5 3) = 0 by
        have h' := hp 3 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h30, h33, h50, h51] at h'; linear_combination h')).resolve_left hc₂
      linear_combination h
    have h32 : a 3 2 = -a 4 3 := by
      have h := (mul_eq_zero.mp (show c₂ * (a 3 2 + a 4 3) = 0 by
        have h' := hp 3 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h30, h33, h40, h42] at h'; linear_combination h')).resolve_left hc₂
      linear_combination h
    have h20 : a 2 0 = a 5 2 := by
      have h := (mul_eq_zero.mp (show c₂ * (a 2 0 - a 5 2) = 0 by
        have h' := hp 2 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h21, h22, h50, h51] at h'; linear_combination h')).resolve_left hc₂
      linear_combination h
    have h10 : a 1 0 = a 5 3 := by
      have h := (mul_eq_zero.mp (show c₂ * (a 1 0 - a 5 3) = 0 by
        have h' := hp 1 5; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h11, h13, h50, h51] at h'; linear_combination h')).resolve_left hc₂
      linear_combination h
    have h00 : a 0 0 = 0 := by
      have h' := hp 0 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h40, h42] at h'; exact h'.resolve_right hc₂
    have h01 : a 0 1 = 0 := by
      have h' := hp 0 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h02, h21, h22] at h'; exact h'.resolve_right hc₂
    have h12 : a 1 2 = a 4 3 + a 5 3 := by
      have h := (mul_eq_zero.mp (show c₂ * (-a 1 0 + a 1 2 - a 4 3) = 0 by
        have h' := hp 1 4; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h42] at h'; linear_combination h')).resolve_left hc₂
      linear_combination h + h10
    have h23 : a 2 3 = -(a 4 3 + a 5 3) := by
      have h := (mul_eq_zero.mp (show -c₂ * (a 1 2 + a 2 3) = 0 by
        have h' := hp 1 2; simp [Fin.sum_univ_six, Fin.sum_univ_four, starLPolyC, hne4.1, hne4.2, h11, h13, h21, h22] at h'; linear_combination h')).resolve_left (neg_ne_zero.mpr hc₂)
      linear_combination h - h12
    exact ⟨h00, h01, h10, h12, h20, h23, h31, h32, h41⟩

/-! ### Section 4. Master General `k_B = 3` (`w3Deg = 1`) Cross-Kill Theorem -/

/-- **General `k_B = 3` with `w3Deg = 1` Cross-Kill (`ratio_indep_y_of_k3_with_y_general`):**
For ANY `(c₁, c₂) ≠ (0, 0)`, `s ≠ 0`, multiaffine `W_B, W_R` with `W_B` homogeneous of weighted
degree `3` and `∃ q, pderiv (lagW3 q) W_B ≠ 0` (NO `BVanishWlow23` sum identities assumed!),
the 5-face cross identity forces `W_R / W_B` to be independent of `y` on all of `K⁶ × K⁴`! -/
theorem ratio_indep_y_of_k3_with_y_general [CharZero K]
    {c₁ c₂ s : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) (hs : s ≠ 0)
    {W_B W_R : MvPolynomial (Vertex 4) K}
    (hWB_ma : IsMultiAffine W_B) (hWR_ma : IsMultiAffine W_R)
    (hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = 3)
    (hWB_y_ne : ∃ q : Fin 4, pderiv (lagW3 q) W_B ≠ 0)
    (hcross : ∀ (η : Vertex 5 → K), (∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) →
      ∀ i j : Fin 5,
        let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
          eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
          eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R) :
    ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R =
        eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
  have hB_y2_zero : ∀ a b : Fin 4, a ≠ b → ∀ x : Vertex 4 → K,
      eval x (pderiv (lagW3 a) (pderiv (lagW3 b) W_B)) = 0 := by
    intro a b hab x
    have hpd0 : pderiv (lagW3 a) (pderiv (lagW3 b) W_B) = 0 := by
      ext d; rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hc0 : W_B.coeff (d + Finsupp.single (lagW3 a) 1 + Finsupp.single (lagW3 b) 1) = 0
      · rw [hc0, zero_mul, zero_mul]
      · exfalso
        have hdeg3 := (hWB_supp _ (mem_support_iff.mpr hc0)).2
        have hne : lagW3 a ≠ lagW3 b := fun h ↦ hab (by
          have := congrArg lagW3Idx h; rwa [lagW3Idx_lagW3_kw, lagW3Idx_lagW3_kw] at this)
        let m : Vertex 4 →₀ ℕ := d + Finsupp.single (lagW3 a) 1 + Finsupp.single (lagW3 b) 1
        have hge2 : 2 ≤ w3Deg m := by
          unfold w3Deg
          have hsub : ({lagW3 a, lagW3 b} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun v ↦ Cube.weight v = 3) := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, wt_lagW3_kw _⟩
          have hpair : ∑ v ∈ ({lagW3 a, lagW3 b} : Finset (Vertex 4)), m v ≥ 2 := by
            rw [Finset.sum_pair hne]; simp [m]; omega
          exact hpair.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _))
        change wDeg23 m = 3 at hdeg3
        unfold wDeg23 at hdeg3; omega
    rw [hpd0, map_zero]
  -- Define `GoodH1 ic` and `GoodH2 ic` for `ic ∈ {0, 2, 4}`!
  let GoodH1 (ic : Fin 5) : Prop :=
    ∀ q : Fin 4, ¬ (∀ (e : Fin 6 → K) (t : Fin 4 → K), nullPlane c₁ c₂ q t →
      eval (vec23 (faceW2 (starEtaC ic e t) (ic.succAbove q))
        (fun r ↦ -topBForm c₁ c₂ (fun a ↦ starEtaC ic e t
          (miss2Vert ((ic.succAbove q).succAbove r) (((ic.succAbove q).succAbove r).succAbove a))) / s)) W_B = 0)
  let GoodH2 (ic : Fin 5) : Prop :=
    ¬ (∀ (e : Fin 6 → K) (u : K),
      eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * u + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B = 0)
  by_cases hg0 : GoodH1 0 ∧ GoodH2 0
  · exact ratio_indep_y_of_good_center_w3_le1 (Or.inl rfl) hc hs hWB_ma hWR_ma hB_y2_zero hcross hg0.1 hg0.2
  by_cases hg2 : GoodH1 2 ∧ GoodH2 2
  · exact ratio_indep_y_of_good_center_w3_le1 (Or.inr (Or.inl rfl)) hc hs hWB_ma hWR_ma hB_y2_zero hcross hg2.1 hg2.2
  by_cases hg4 : GoodH1 4 ∧ GoodH2 4
  · exact ratio_indep_y_of_good_center_w3_le1 (Or.inr (Or.inr rfl)) hc hs hWB_ma hWR_ma hB_y2_zero hcross hg4.1 hg4.2
  -- All three centers fail either H1 or H2!
  have hfail0 : (∃ q : Fin 4, H1Conseq0 c₁ c₂ q (yCoeff3 W_B)) ∨ ¬ GoodH2 0 := by
    by_cases h2 : GoodH2 0
    · left; have h1 : ¬ GoodH1 0 := fun h ↦ hg0 ⟨h, h2⟩
      dsimp only [GoodH1] at h1; push Not at h1
      obtain ⟨q, hq⟩ := h1; exact ⟨q, h1_fail_ic0 hc hs hWB_ma hWB_supp hq⟩
    · exact Or.inr h2
  have hfail2 : (∃ q : Fin 4, H1Conseq2 c₁ c₂ q (yCoeff3 W_B)) ∨ ¬ GoodH2 2 := by
    by_cases h2 : GoodH2 2
    · left; have h1 : ¬ GoodH1 2 := fun h ↦ hg2 ⟨h, h2⟩
      dsimp only [GoodH1] at h1; push Not at h1
      obtain ⟨q, hq⟩ := h1; exact ⟨q, h1_fail_ic2 hc hs hWB_ma hWB_supp hq⟩
    · exact Or.inr h2
  have hfail4 : (∃ q : Fin 4, H1Conseq4 c₁ c₂ q (yCoeff3 W_B)) ∨ ¬ GoodH2 4 := by
    by_cases h2 : GoodH2 4
    · left; have h1 : ¬ GoodH1 4 := fun h ↦ hg4 ⟨h, h2⟩
      dsimp only [GoodH1] at h1; push Not at h1
      obtain ⟨q, hq⟩ := h1; exact ⟨q, h1_fail_ic4 hc hs hWB_ma hWB_supp hq⟩
    · exact Or.inr h2
  have hex_nz : ∃ k : Fin 6, ∃ r : Fin 4, yCoeff3 W_B k r ≠ 0 :=
    exists_yCoeff3_ne_zero_of_pderiv_ne hWB_ma hWB_supp hWB_y_ne
  have hcontra (h0 : ∀ k : Fin 6, ∀ r : Fin 4, yCoeff3 W_B k r = 0) :
      ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
        eval (vec23 e y) W_B * eval (vec23 e y') W_R = eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
    exfalso; obtain ⟨k, r, hkr⟩ := hex_nz; exact hkr (h0 k r)
  -- Subcase A: all three centers fail H1!
  by_cases hall_h2 : GoodH2 0 ∧ GoodH2 2 ∧ GoodH2 4
  · obtain ⟨q₀, hq0⟩ := hfail0.resolve_right (not_not.mpr hall_h2.1)
    obtain ⟨q₂, hq2⟩ := hfail2.resolve_right (not_not.mpr hall_h2.2.1)
    obtain ⟨q₄, hq4⟩ := hfail4.resolve_right (not_not.mpr hall_h2.2.2)
    exact hcontra (three_center_h1_kills_all_y hc hq0 hq2 hq4)
  -- Subcase B: at least one center `ic ∈ {0, 2, 4}` fails H2!
  have hex_h2_fail : (¬ GoodH2 0) ∨ (¬ GoodH2 2) ∨ (¬ GoodH2 4) := by
    by_contra h; exact hall_h2 ⟨by_contra fun h0 ↦ h (Or.inl h0), by_contra fun h2 ↦ h (Or.inr (Or.inl h2)), by_contra fun h4 ↦ h (Or.inr (Or.inr h4))⟩
  have hH2_of_not (ic : Fin 5) (h : ¬ GoodH2 ic) :
      ∀ (e : Fin 6 → K) (u : K),
        eval (vec23 e (fun r ↦ (eval e (starLPolyC ic c₁ c₂ r) * u + eval e (starCPolyC ic c₁ c₂ r)) / s)) W_B = 0 := by
    dsimp only [GoodH2] at h; push Not at h; exact h
  -- Split on the 4 algebraic cases of `(c₁, c₂) ≠ (0, 0)`!
  by_cases hc₂ : c₂ = 0
  · subst hc₂
    have hc₁ : c₁ ≠ 0 := hc.resolve_right (by simp)
    have hE12 : (∃ lam : K, W_B = C lam * E1Poly) ∨ (∃ lam : K, W_B = C lam * E2Poly) := by
      rcases hex_h2_fail with hf | hf | hf
      · exact h2_fail_c2_zero (Or.inl rfl) hc₁ hs hWB_ma hWB_supp (hH2_of_not 0 hf)
      · exact h2_fail_c2_zero (Or.inr (Or.inl rfl)) hc₁ hs hWB_ma hWB_supp (hH2_of_not 2 hf)
      · exact h2_fail_c2_zero (Or.inr (Or.inr rfl)) hc₁ hs hWB_ma hWB_supp (hH2_of_not 4 hf)
    rcases hE12 with ⟨lam, hlam_eq⟩ | ⟨lam, hlam_eq⟩
    · have hlam_ne : lam ≠ 0 := fun h0 ↦ by
        obtain ⟨q, hq⟩ := hWB_y_ne; apply hq; rw [hlam_eq, h0, map_zero, zero_mul, map_zero]
      exact ratio_indep_y_of_E1 hc₁ hs hlam_ne hlam_eq hWB_ma hWR_ma hB_y2_zero hcross
    · have hlam_ne : lam ≠ 0 := fun h0 ↦ by
        obtain ⟨q, hq⟩ := hWB_y_ne; apply hq; rw [hlam_eq, h0, map_zero, zero_mul, map_zero]
      exact ratio_indep_y_of_E2 hc₁ hs hlam_ne hlam_eq hWB_ma hWR_ma hB_y2_zero hcross
  by_cases hc₁ : c₁ = 0
  · subst hc₁
    -- `c₁ = 0, c₂ ≠ 0`: check H2(0) + fail(4), H2(4) + fail(0), and H2(2) + H1(0) + H1(4)!
    set a := yCoeff3 W_B
    have hkill_h2_0 (hf0 : ¬ GoodH2 0) : ∀ k r, a k r = 0 := by
      obtain ⟨hu1, hu0⟩ := h2_fail_extract_u1_u0 hs hWB_ma hWB_supp (hH2_of_not 0 hf0)
      have hd : Dead12 a := h2_fail_dead12 (Or.inl rfl) hc hu0
      obtain ⟨h52, h53, h00, h01, h10, h12, h20, h31, h32⟩ := (h2_c1_zero_param (Or.inl rfl) hc₂ hd hu1).1 rfl
      rcases hfail4 with ⟨q₄, hq4⟩ | hf4
      · obtain ⟨ha20, ha40, ha50, hp0⟩ := hq4 0 (by decide)
        obtain ⟨ha21, ha41, ha51, hp1⟩ := hq4 1 (by decide)
        obtain ⟨ha22, ha42, ha52, hp2⟩ := hq4 2 (by decide)
        have ht0 : a 4 1 = 0 := ha41
        have hr0_hu : a 4 3 = 0 ∧ a 2 3 = 0 := by
          rcases fin4_cases q₄ with rfl | rfl | rfl | rfl
          · dsimp only [_p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3] at hp2
            have ha02 : a 0 2 = 0 := hd.1
            have hu : a 2 3 = 0 := by
              have h := hp2.1; rw [ha02, h12, zero_add] at h
              exact (mul_eq_zero.mp (show c₂ * a 2 3 = 0 by linear_combination -h)).resolve_left hc₂
            have hr : a 4 3 = 0 := by
              have h := hp2.2.2; rw [h12, h32, hu] at h
              exact (mul_eq_zero.mp (show c₂ * a 4 3 = 0 by linear_combination h)).resolve_left hc₂
            exact ⟨hr, hu⟩
          · dsimp only [_p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3] at hp2
            have ha02 : a 0 2 = 0 := hd.1
            have hu : a 2 3 = 0 := by
              have h := hp2.1; rw [ha02, h12, zero_add] at h
              exact (mul_eq_zero.mp (show c₂ * a 2 3 = 0 by linear_combination h)).resolve_left hc₂
            have hr : a 4 3 = 0 := by
              have h := hp2.2.2; rw [h12, h32, hu] at h
              exact (mul_eq_zero.mp (show c₂ * a 4 3 = 0 by linear_combination -h)).resolve_left hc₂
            exact ⟨hr, hu⟩
          · dsimp only [_p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3] at hp0 hp1
            have ha30 : a 3 0 = 0 := hd.2.2.2.2.2.2.1
            have hr : a 4 3 = 0 := by
              have h := hp0.2.1; rw [h00, ha30] at h
              exact (mul_eq_zero.mp (show c₂ * a 4 3 = 0 by linear_combination h)).resolve_left hc₂
            have ha11 : a 1 1 = 0 := hd.2.2.1
            have hu : a 2 3 = 0 := by
              have h := hp1.1; rw [h01, ha11, zero_add] at h
              exact (mul_eq_zero.mp (show c₂ * a 2 3 = 0 by linear_combination -h)).resolve_left hc₂
            exact ⟨hr, hu⟩
          · dsimp only [_p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3] at hp0 hp1
            have ha30 : a 3 0 = 0 := hd.2.2.2.2.2.2.1
            have hr : a 4 3 = 0 := by
              have h := hp0.2.1; rw [h00, ha30, zero_add] at h
              exact (mul_eq_zero.mp (show c₂ * a 4 3 = 0 by linear_combination -h)).resolve_left hc₂
            have ha11 : a 1 1 = 0 := hd.2.2.1
            have hu : a 2 3 = 0 := by
              have h := hp1.1; rw [h01, ha11] at h
              exact (mul_eq_zero.mp (show c₂ * a 2 3 = 0 by linear_combination h)).resolve_left hc₂
            exact ⟨hr, hu⟩
        simp only [ht0, hr0_hu.1, hr0_hu.2, sub_zero, neg_zero] at h00 h01 h10 h12 h20 h31 h32
        exact all_zero_of_dead12_alive12 hd h00 h01 h10 h12 h20 hr0_hu.2 h31 h32 ht0 hr0_hu.1 h52 h53
      · obtain ⟨hu1', _⟩ := h2_fail_extract_u1_u0 hs hWB_ma hWB_supp (hH2_of_not 4 hf4)
        obtain ⟨h00', h01', _, _, h20', _, _, _, _⟩ := (h2_c1_zero_param (Or.inr (Or.inr rfl)) hc₂ hd hu1').2.2 rfl
        have hr : a 4 3 = 0 := by linear_combination h00' - h00
        have hu : a 2 3 = 0 := by linear_combination h01' - h01
        have ht : a 4 1 = 0 := by linear_combination h20 - h20' - h52
        simp only [hr, hu, ht, sub_zero, neg_zero] at h00 h01 h10 h12 h20 h31 h32
        exact all_zero_of_dead12_alive12 hd h00 h01 h10 h12 h20 hu h31 h32 ht hr h52 h53
    have hkill_h2_4 (hf4 : ¬ GoodH2 4) : ∀ k r, a k r = 0 := by
      obtain ⟨hu1, hu0⟩ := h2_fail_extract_u1_u0 hs hWB_ma hWB_supp (hH2_of_not 4 hf4)
      have hd : Dead12 a := h2_fail_dead12 (Or.inr (Or.inr rfl)) hc hu0
      obtain ⟨h00, h01, h10, h12, h20, h23, h31, h32, h41⟩ := (h2_c1_zero_param (Or.inr (Or.inr rfl)) hc₂ hd hu1).2.2 rfl
      rcases hfail0 with ⟨q₀, hq0⟩ | hf0
      · obtain ⟨_, _, _, hp1⟩ := hq0 1 (by decide)
        obtain ⟨_, ha12, _, hp2⟩ := hq0 2 (by decide)
        have hrs : a 4 3 + a 5 3 = 0 := by linear_combination ha12 - h12
        have hrst : a 4 3 = 0 ∧ a 5 2 = 0 := by
          rcases fin4_cases q₀ with rfl | rfl | rfl | rfl
          · dsimp only [_p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3] at hp2
            have ha42 : a 4 2 = 0 := hd.2.2.2.2.2.2.2.2.2.1
            have hr : a 4 3 = 0 := by
              have h := hp2.1; rw [h32, ha42, zero_add] at h
              exact (mul_eq_zero.mp (show c₂ * a 4 3 = 0 by linear_combination -h)).resolve_left hc₂
            have ht : a 5 2 = 0 := by
              have h := hp2.2.1; rw [h32, hr, zero_add] at h
              exact (mul_eq_zero.mp (show c₂ * a 5 2 = 0 by linear_combination h)).resolve_left hc₂
            exact ⟨hr, ht⟩
          · dsimp only [_p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3] at hp2
            have ha42 : a 4 2 = 0 := hd.2.2.2.2.2.2.2.2.2.1
            have hr : a 4 3 = 0 := by
              have h := hp2.1; rw [h32, ha42, zero_add] at h
              exact (mul_eq_zero.mp (show c₂ * a 4 3 = 0 by linear_combination h)).resolve_left hc₂
            have ht : a 5 2 = 0 := by
              have h := hp2.2.1; rw [h32, hr] at h
              exact (mul_eq_zero.mp (show c₂ * a 5 2 = 0 by linear_combination -h)).resolve_left hc₂
            exact ⟨hr, ht⟩
          · dsimp only [_p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3] at hp1
            have ha51 : a 5 1 = 0 := hd.2.2.2.2.2.2.2.2.2.2.2
            have ht : a 5 2 = 0 := by
              have h := hp1.2.2; rw [h41, ha51] at h
              exact (mul_eq_zero.mp (show c₂ * a 5 2 = 0 by linear_combination -h)).resolve_left hc₂
            have hs' : a 5 3 = 0 := by
              have h := hp1.1; rw [h31, h41, ht, zero_add] at h
              exact (mul_eq_zero.mp (show c₂ * a 5 3 = 0 by linear_combination h)).resolve_left hc₂
            exact ⟨by linear_combination hrs - hs', ht⟩
          · dsimp only [_p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZK3_Prop3] at hp1
            have ha51 : a 5 1 = 0 := hd.2.2.2.2.2.2.2.2.2.2.2
            have ht : a 5 2 = 0 := by
              have h := hp1.2.2; rw [h41, ha51, zero_add] at h
              exact (mul_eq_zero.mp (show c₂ * a 5 2 = 0 by linear_combination h)).resolve_left hc₂
            have hs' : a 5 3 = 0 := by
              have h := hp1.1; rw [h31, h41, ht] at h
              exact (mul_eq_zero.mp (show c₂ * a 5 3 = 0 by linear_combination -h)).resolve_left hc₂
            exact ⟨by linear_combination hrs - hs', ht⟩
        have hs0 : a 5 3 = 0 := by linear_combination hrs - hrst.1
        simp only [hrst.1, hrst.2, hs0, add_zero, neg_zero] at h10 h12 h20 h23 h31 h32 h41
        exact all_zero_of_dead12_alive12 hd h00 h01 h10 h12 h20 h23 h31 h32 h41 hrst.1 hrst.2 hs0
      · exact hkill_h2_0 hf0
    rcases hex_h2_fail with hf0 | hf2 | hf4
    · exact hcontra (hkill_h2_0 hf0)
    · rcases hfail0 with ⟨q₀, hq0⟩ | hf0
      · rcases hfail4 with ⟨q₄, hq4⟩ | hf4
        · obtain ⟨hu1, hu0⟩ := h2_fail_extract_u1_u0 hs hWB_ma hWB_supp (hH2_of_not 2 hf2)
          have hd : Dead12 a := h2_fail_dead12 (Or.inr (Or.inl rfl)) hc hu0
          obtain ⟨h00, h01, h52, h53, h10, h12, h20, h23, h32⟩ := (h2_c1_zero_param (Or.inr (Or.inl rfl)) hc₂ hd hu1).2.1 rfl
          have h12_kill := h1_04_kills_r12 hc hq0 hq4
          have hs0 : a 3 1 = 0 := (h12_kill 3).1
          have ht0 : a 4 1 = 0 := (h12_kill 4).1
          have hr0 : a 4 3 = 0 := by have h := (h12_kill 3).2; linear_combination h32 - h
          simp only [hs0, ht0, hr0, neg_zero, sub_zero, add_zero] at h10 h12 h20 h23 h32
          exact hcontra (all_zero_of_dead12_alive12 hd h00 h01 h10 h12 h20 h23 hs0 h32 ht0 hr0 h52 h53)
        · exact hcontra (hkill_h2_4 hf4)
      · exact hcontra (hkill_h2_0 hf0)
    · exact hcontra (hkill_h2_4 hf4)
  by_cases hc₁₂ : c₁ + c₂ = 0
  · have hc2_eq : c₂ = -c₁ := by linear_combination hc₁₂
    subst hc2_eq
    -- `c₂ = -c₁, c₁ ≠ 0`: check H2(2) + fail(0), H2(0) + fail(2), H2(4) + fail(2)!
    set a := yCoeff3 W_B
    have hkill_h2_2 (hf2 : ¬ GoodH2 2) : ∀ k r, a k r = 0 := by
      obtain ⟨hu1, hu0⟩ := h2_fail_extract_u1_u0 hs hWB_ma hWB_supp (hH2_of_not 2 hf2)
      have hd : Dead12 a := h2_fail_dead12 (Or.inr (Or.inl rfl)) hc hu0
      obtain ⟨h00, h01, h10, h12, h20, h23, h31, h32, h41, h43, h53⟩ :=
        (h2_c1_add_c2_zero_param (Or.inr (Or.inl rfl)) hc₁ hd hu1).2.1 rfl
      have h01_0 : a 0 1 = 0 := by
        rcases hfail0 with ⟨q₀, hq0⟩ | hf0
        · exact (hq0 1 (by decide)).1
        · obtain ⟨hu1', _⟩ := h2_fail_extract_u1_u0 hs hWB_ma hWB_supp (hH2_of_not 0 hf0)
          exact (h2_c1_add_c2_zero_param (Or.inl rfl) hc₁ hd hu1').1 rfl |>.2.1
      have h52 : a 5 2 = 0 := by linear_combination h01 - h01_0
      rw [h52] at h01 h12 h41; simp only [neg_zero] at h01 h12
      exact all_zero_of_dead12_alive12 hd h00 h01 h10 h12 h20 h23 h31 h32 h41 h43 h52 h53
    rcases hex_h2_fail with hf0 | hf2 | hf4
    · rcases hfail2 with ⟨q₂, hq2⟩ | hf2
      · obtain ⟨hu1, hu0⟩ := h2_fail_extract_u1_u0 hs hWB_ma hWB_supp (hH2_of_not 0 hf0)
        have hd : Dead12 a := h2_fail_dead12 (Or.inl rfl) hc hu0
        obtain ⟨h00, h01, h10, h12, h20, h23, h31, h32, h41⟩ := (h2_c1_add_c2_zero_param (Or.inl rfl) hc₁ hd hu1).1 rfl
        have hrst : a 4 3 = 0 ∧ a 5 2 = 0 ∧ a 5 3 = 0 := by
          rcases fin4_cases q₂ with rfl | rfl | rfl | rfl
          · obtain ⟨_, _, _, hp0⟩ := hq2 0 (by decide)
            obtain ⟨_, ha32, _, hp2⟩ := hq2 2 (by decide)
            have hr : a 4 3 = 0 := by linear_combination h32 - ha32
            have ha22 : a 2 2 = 0 := hd.2.2.2.2.2.1
            have ht : a 5 2 = 0 := by
              have h := hp2.2.2; rw [ha22] at h
              exact (mul_eq_zero.mp (show c₁ * a 5 2 = 0 by linear_combination h)).resolve_left hc₁
            have ha50 : a 5 0 = 0 := hd.2.2.2.2.2.2.2.2.2.2.1
            have hs' : a 5 3 = 0 := by
              have h := hp0.2.1; rw [h10, ha50, add_neg_cancel] at h
              exact (mul_eq_zero.mp (show c₁ * a 5 3 = 0 by linear_combination h)).resolve_left hc₁
            exact ⟨hr, ht, hs'⟩
          · obtain ⟨_, _, _, hp0⟩ := hq2 0 (by decide)
            obtain ⟨_, ha32, _, hp2⟩ := hq2 2 (by decide)
            have hr : a 4 3 = 0 := by linear_combination h32 - ha32
            have ha50 : a 5 0 = 0 := hd.2.2.2.2.2.2.2.2.2.2.1
            have hs' : a 5 3 = 0 := by
              have h := hp0.2.1; rw [h10, ha50] at h
              exact (mul_eq_zero.mp (show c₁ * a 5 3 = 0 by linear_combination h)).resolve_left hc₁
            have ht : a 5 2 = 0 := by
              have h := hp2.2.1; rw [h12, hr, hs', add_zero] at h
              exact (mul_eq_zero.mp (show c₁ * a 5 2 = 0 by linear_combination h)).resolve_left hc₁
            exact ⟨hr, ht, hs'⟩
          · obtain ⟨ha10, _, _, _⟩ := hq2 0 (by decide)
            obtain ⟨_, _, _, hp1⟩ := hq2 1 (by decide)
            obtain ⟨_, _, _, hp3⟩ := hq2 3 (by decide)
            have hs' : a 5 3 = 0 := by linear_combination ha10 - h10
            have ht : a 5 2 = 0 := by
              have h := hp1.2.1; rw [h01, h41] at h
              exact (mul_eq_zero.mp (show c₁ * a 5 2 = 0 by linear_combination h)).resolve_left hc₁
            have hr : a 4 3 = 0 := by
              have h := hp3.2.2; rw [h23, hs', add_zero, add_neg_cancel] at h
              exact (mul_eq_zero.mp (show c₁ * a 4 3 = 0 by linear_combination h)).resolve_left hc₁
            exact ⟨hr, ht, hs'⟩
          · obtain ⟨ha10, _, _, _⟩ := hq2 0 (by decide)
            obtain ⟨_, _, _, hp1⟩ := hq2 1 (by decide)
            obtain ⟨_, _, _, hp3⟩ := hq2 3 (by decide)
            have hs' : a 5 3 = 0 := by linear_combination ha10 - h10
            have ht : a 5 2 = 0 := by
              have h := hp1.2.2; rw [hd.2.2.2.2.1, h41] at h
              exact (mul_eq_zero.mp (show c₁ * a 5 2 = 0 by linear_combination -h)).resolve_left hc₁
            have hr : a 4 3 = 0 := by
              have h := hp3.2.2; rw [h23, hs', add_zero, add_neg_cancel] at h
              exact (mul_eq_zero.mp (show c₁ * a 4 3 = 0 by linear_combination h)).resolve_left hc₁
            exact ⟨hr, ht, hs'⟩
        simp only [hrst.1, hrst.2.1, hrst.2.2, add_zero, neg_zero] at h10 h12 h20 h23 h31 h32 h41
        exact hcontra (all_zero_of_dead12_alive12 hd h00 h01 h10 h12 h20 h23 h31 h32 h41 hrst.1 hrst.2.1 hrst.2.2)
      · exact hcontra (hkill_h2_2 hf2)
    · exact hcontra (hkill_h2_2 hf2)
    · rcases hfail2 with ⟨q₂, hq2⟩ | hf2
      · obtain ⟨hu1, hu0⟩ := h2_fail_extract_u1_u0 hs hWB_ma hWB_supp (hH2_of_not 4 hf4)
        have hd : Dead12 a := h2_fail_dead12 (Or.inr (Or.inr rfl)) hc hu0
        obtain ⟨h52, h53, h00, h01, h10, h12, h20, h31, h32⟩ := (h2_c1_add_c2_zero_param (Or.inr (Or.inr rfl)) hc₁ hd hu1).2.2 rfl
        have hrut : a 4 3 = 0 ∧ a 2 3 = 0 ∧ a 4 1 = 0 := by
          rcases fin4_cases q₂ with rfl | rfl | rfl | rfl
          · obtain ⟨ha00, _, _, hp0⟩ := hq2 0 (by decide)
            obtain ⟨_, _, _, hp2⟩ := hq2 2 (by decide)
            have hr : a 4 3 = 0 := by linear_combination ha00 - h00
            have ht : a 4 1 = 0 := by
              have h := hp0.2.1; rw [h10, hr, sub_zero, hd.2.2.2.2.2.2.2.2.2.2.1, add_neg_cancel] at h
              exact (mul_eq_zero.mp (show c₁ * a 4 1 = 0 by linear_combination h)).resolve_left hc₁
            have hu : a 2 3 = 0 := by
              have h := hp2.2.1; rw [h12, h52, add_neg_cancel] at h
              exact (mul_eq_zero.mp (show c₁ * a 2 3 = 0 by linear_combination -h)).resolve_left hc₁
            exact ⟨hr, hu, ht⟩
          · obtain ⟨ha00, _, _, hp0⟩ := hq2 0 (by decide)
            obtain ⟨_, _, _, hp2⟩ := hq2 2 (by decide)
            have hr : a 4 3 = 0 := by linear_combination ha00 - h00
            have ht : a 4 1 = 0 := by
              have h := hp0.2.1; rw [h10, hr, sub_zero, hd.2.2.2.2.2.2.2.2.2.2.1] at h
              exact (mul_eq_zero.mp (show c₁ * a 4 1 = 0 by linear_combination h)).resolve_left hc₁
            have hu : a 2 3 = 0 := by
              have h := hp2.2.1; rw [h12, h52] at h
              exact (mul_eq_zero.mp (show c₁ * a 2 3 = 0 by linear_combination -h)).resolve_left hc₁
            exact ⟨hr, hu, ht⟩
          · obtain ⟨ha10, _, _, hp0⟩ := hq2 0 (by decide)
            obtain ⟨_, _, _, hp1⟩ := hq2 1 (by decide)
            have htr : a 4 1 = a 4 3 := by linear_combination ha10 - h10
            have hr : a 4 3 = 0 := by
              have h := hp0.2.1; rw [h00, hd.2.2.2.2.2.2.2.2.1] at h
              exact (mul_eq_zero.mp (show c₁ * a 4 3 = 0 by linear_combination -h)).resolve_left hc₁
            have ht : a 4 1 = 0 := by rw [htr, hr]
            have hu : a 2 3 = 0 := by
              have h := hp1.2.1; rw [h01, ht] at h
              exact (mul_eq_zero.mp (show c₁ * a 2 3 = 0 by linear_combination -h)).resolve_left hc₁
            exact ⟨hr, hu, ht⟩
          · obtain ⟨ha10, _, _, _⟩ := hq2 0 (by decide)
            obtain ⟨_, _, _, hp1⟩ := hq2 1 (by decide)
            obtain ⟨_, _, _, hp3⟩ := hq2 3 (by decide)
            have htr : a 4 1 = a 4 3 := by linear_combination ha10 - h10
            have hu : a 2 3 = 0 := by
              have h := hp1.1; rw [h01, hd.2.2.2.2.1] at h
              exact (mul_eq_zero.mp (show c₁ * a 2 3 = 0 by linear_combination -h)).resolve_left hc₁
            have hr : a 4 3 = 0 := by
              have h := hp3.2.1; rw [hd.2.1, add_neg_cancel] at h
              exact (mul_eq_zero.mp (show c₁ * a 4 3 = 0 by linear_combination -h)).resolve_left hc₁
            exact ⟨hr, hu, by rw [htr, hr]⟩
        simp only [hrut.1, hrut.2.1, hrut.2.2, sub_zero, neg_zero] at h00 h01 h10 h12 h20 h31 h32
        exact hcontra (all_zero_of_dead12_alive12 hd h00 h01 h10 h12 h20 hrut.2.1 h31 h32 hrut.2.2 hrut.1 h52 h53)
      · exact hcontra (hkill_h2_2 hf2)
  · -- Nondegenerate (`c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ + c₂ ≠ 0`): single H2 failure kills all 24 `a k r`!
    rcases hex_h2_fail with hf | hf | hf
    · obtain ⟨hu1, hu0⟩ := h2_fail_extract_u1_u0 hs hWB_ma hWB_supp (hH2_of_not 0 hf)
      exact hcontra (h2_fail_kills_all_y_of_nondeg (Or.inl rfl) hc₁ hc₂ hc₁₂ (h2_fail_dead12 (Or.inl rfl) hc hu0) hu1)
    · obtain ⟨hu1, hu0⟩ := h2_fail_extract_u1_u0 hs hWB_ma hWB_supp (hH2_of_not 2 hf)
      exact hcontra (h2_fail_kills_all_y_of_nondeg (Or.inr (Or.inl rfl)) hc₁ hc₂ hc₁₂ (h2_fail_dead12 (Or.inr (Or.inl rfl)) hc hu0) hu1)
    · obtain ⟨hu1, hu0⟩ := h2_fail_extract_u1_u0 hs hWB_ma hWB_supp (hH2_of_not 4 hf)
      exact hcontra (h2_fail_kills_all_y_of_nondeg (Or.inr (Or.inr rfl)) hc₁ hc₂ hc₁₂ (h2_fail_dead12 (Or.inr (Or.inr rfl)) hc hu0) hu1)

end

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero.KleinNZ
