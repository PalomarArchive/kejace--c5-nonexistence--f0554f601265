module

public import IntegrableSystems.BHCC.GlobalO1Branch2.FacetCloseN3AllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.PoleEscapeAllDeg
public import IntegrableSystems.BHCC.GlobalO1.ConstBgComplete

/-!
# All-Degree `|N| ≤ 2` Wronskian Hierarchy, `ConstBgComplete` Obstructions, and `hShiftUnified` Dichotomy (`d ≤ 16`)

This module establishes the core Milestone 3 structural theorems for BOTH remaining Branch II
nonzero-layer regimes (`hFacetSmallN` with `|N| ≤ 2`, and `hShiftUnified` with
`clearedA1 = 0 ∧ clearedB1 = 0`) in arbitrary degree `d ≤ 16`:

1. **Weight-Layer Wronskian Forcing (`|N| ≤ 2` & `|N| ≤ 1`):**
   - `wronskian0_eq_zero_of_two_facet_collapse`: whenever `splitRegPoly P ≠ 0` and two distinct
     3D facets `{v m₀ = false}` and `{v m₁ = false}` vanish in `clearedGradY P`, ALL 4 weight-1
     shifted derivatives vanish, forcing `W 0 = α ∂_0 β - β ∂_0 α = 0` (`φ = φ(x₂, x₃)` is
     independent of `x₁`!).
   - `wronskian1_eq_zero_of_three_facet_collapse`: whenever `|N| ≤ 1` (at most one weight-3
     shifted derivative nonzero), ALL weight-1 and weight-2 shifted derivatives vanish, forcing
     `W 0 = 0 ∧ W 1 = 0` (`φ = φ(x₃)` is univariate in `x₃` only!).
   - `x4Val_indep_x1_of_wronskian0_zero` and `x4Val_indep_x1_x2_of_wronskian01_zero`.
2. **`ConstBgComplete` Fixed-Point & `|N| = 0` Translation Obstructions (`IsBHCCPoly`):**
   - `eval_allDegA_eq_zero_of_fixed_point_isBHCCPoly`: using
     `GlobalO1.not_hasRegularConstantRoot_of_isBHCCPoly`, ANY fixed point `t` of `φ`
     (`α(t,t,t) ≠ 0 ∧ x4Val P ![t,t,t,t] = t`) MUST satisfy `eval ![t,t,t,t] (allDegA P) = 0`!
   - `zero_N_translate_normal_form`: for `|N| = 0` (`∀ n, clearedGradY P (lagW3 n) = 0`),
     translating by the constant `c₀` from `const_phi_of_zero_N` gives `Q := commonTranslate c₀ P`
     satisfying `IsBHCCPoly Q`, `allDegBeta Q = 0`, `allDegDelta Q = 0`, `splitRegPoly Q ≠ 0`,
     `∀ v ≠ top4V, clearedGradY Q v = 0`, AND `eval 0 (allDegA Q) = 0` (via `ConstBgComplete`!).
3. **`hShiftUnified` Structural Dichotomy (`clearedAlpha1 = 0` vs `clearedAlpha1 ≠ 0`):**
   - `wronskian0_eq_zero_of_clearedAlpha1_eq_zero`: `allDegAlpha P ≠ 0 ∧ allDegDisc P = 0 ∧
     clearedAlpha1 P = 0 → W 0 = 0` (`φ` is independent of `x₁`).
   - `wronskian0_ne_zero_of_clearedAlpha1_ne_zero_clearedA1_eq_zero`: `allDegAlpha P ≠ 0 ∧
     allDegDisc P = 0 ∧ clearedAlpha1 P ≠ 0 ∧ clearedA1 P = 0 → W 0 ≠ 0` (`φ` genuinely depends
     on `x₁`, inverted by `x₁ = -γ(x₂, x₃, x₄) / α(x₂, x₃, x₄)`!).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. Wronskian Vanishing for `|N| ≤ 2` (`W 0 = 0`) and `|N| ≤ 1` (`W 0 = W 1 = 0`) -/

section SmallNWronskian

variable {K : Type*} [Field K]

/-- Single-layer Wronskian vanishing at `shift4Val`:
if `splitRegPoly P ≠ 0` and every vertex `v` of Hamming weight `k.val + 1` satisfies
`clearedGradY P v = 0`, then `(α * ∂_k β - β * ∂_k α)(midTriple (shift4Val P x)) = 0`
at every split-regular `x : Fin 4 → K`! -/
theorem wronskian_shift_eq_zero_of_weight_gradY_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0)
    (hreg : splitRegPoly P ≠ 0) (k : Fin 3)
    (hwt : ∀ v : Vertex 4, weightFin5 v = midToFin5 k → clearedGradY P v = 0)
    {x : Fin 4 → K} (hsr : IsSplitRegular P x) :
    eval (midTriple (shift4Val P x))
      (allDegAlpha P * pderiv k (allDegBeta P) - allDegBeta P * pderiv k (allDegAlpha P)) = 0 := by
  let y : Fin 5 → K := ![x 1, x 2, x 3, x4Val P x, x5Val P x]
  have hy_mid : (y ∘ midToFin5) = midTriple (shift4Val P x) := by funext i; fin_cases i <;> rfl
  have hpdF0 : eval y (pderiv (midToFin5 k) (layerPoly P)) = 0 := by
    rw [pderiv_midToFin5_layerPoly, map_sum]
    apply Finset.sum_eq_zero
    intro v hv
    rw [eval_allDegLayerGrad, ← splitProfY_eq_weightFin5]
    exact (clearedGradY_eq_zero_iff_eval_split hreg v).mp (hwt v (Finset.mem_filter.mp hv).2) x hsr
  have hpd_ren (G : MvPolynomial (Fin 3) K) :
      pderiv (midToFin5 k) (rename midToFin5 G) = rename midToFin5 (pderiv k G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
      have hinj : Function.Injective midToFin5 := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp [midToFin5] at h ⊢
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : midToFin5 j ≠ midToFin5 k := fun h ↦ hjk (hinj h)
        simp [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hne]
  have hne0 : (0 : Fin 5) ≠ midToFin5 k := by fin_cases k <;> decide
  have hne4 : (4 : Fin 5) ≠ midToFin5 k := by fin_cases k <;> decide
  have hpd_exp :
      eval y (pderiv (midToFin5 k) (layerPoly P)) =
        eval (midTriple (shift4Val P x)) (pderiv k (allDegAlpha P)) * x 1 * x5Val P x +
        eval (midTriple (shift4Val P x)) (pderiv k (allDegBeta P)) * x 1 +
        eval (midTriple (shift4Val P x)) (pderiv k (allDegGamma P)) * x5Val P x +
        eval (midTriple (shift4Val P x)) (pderiv k (allDegDelta P)) := by
    rw [layerPoly_eq_allDegDecomp hMA]
    simp only [map_add, Derivation.leibniz, hpd_ren, pderiv_X, Pi.single_eq_of_ne hne0,
      Pi.single_eq_of_ne hne4, smul_eq_mul, mul_zero, zero_add, map_mul, eval_rename,
      eval_X, hy_mid]
    have hy0 : y 0 = x 1 := rfl
    have hy4 : y 4 = x5Val P x := rfl
    rw [hy0, hy4]; ring
  have hdisc_d :
      eval (midTriple (shift4Val P x)) (pderiv k (allDegAlpha P)) *
          eval (midTriple (shift4Val P x)) (allDegDelta P) +
        eval (midTriple (shift4Val P x)) (allDegAlpha P) *
          eval (midTriple (shift4Val P x)) (pderiv k (allDegDelta P)) -
        (eval (midTriple (shift4Val P x)) (pderiv k (allDegBeta P)) *
          eval (midTriple (shift4Val P x)) (allDegGamma P) +
        eval (midTriple (shift4Val P x)) (allDegBeta P) *
          eval (midTriple (shift4Val P x)) (pderiv k (allDegGamma P))) = 0 := by
    have h0 := congrArg (MvPolynomial.eval (midTriple (shift4Val P x)) ∘ pderiv k) hΔ
    simp only [Function.comp_apply, allDegDisc, map_sub, Derivation.leibniz, smul_eq_mul,
      map_add, map_mul, map_zero] at h0
    linear_combination h0
  have hdisc1 :
      eval (midTriple (shift4Val P x)) (allDegAlpha P) *
          eval (midTriple (shift4Val P x)) (allDegDelta P) -
        eval (midTriple (shift4Val P x)) (allDegBeta P) *
          eval (midTriple (shift4Val P x)) (allDegGamma P) = 0 := by
    have h0 := congrArg (MvPolynomial.eval (midTriple (shift4Val P x))) hΔ
    simpa [allDegDisc] using h0
  rw [hpd_exp] at hpdF0
  have hα1 : eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0 := hsr.2.1
  have hA1 : eval (midTriple (shift4Val P x)) (allDegAlpha P) * x 1 +
      eval (midTriple (shift4Val P x)) (allDegGamma P) ≠ 0 := by
    have h1 := hsr.2.2.2
    have hmid_sh : (shift4Val P x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple (shift4Val P x) := by
      funext i; fin_cases i <;> rfl
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hmid_sh] at h1
    exact h1
  have hx5 : eval (midTriple (shift4Val P x)) (allDegAlpha P) * x5Val P x +
      eval (midTriple (shift4Val P x)) (allDegBeta P) = 0 := by
    unfold x5Val x4Val
    field_simp [hα1]; ring
  let α1 := eval (midTriple (shift4Val P x)) (allDegAlpha P)
  let β1 := eval (midTriple (shift4Val P x)) (allDegBeta P)
  let γ1 := eval (midTriple (shift4Val P x)) (allDegGamma P)
  let dα1 := eval (midTriple (shift4Val P x)) (pderiv k (allDegAlpha P))
  let dβ1 := eval (midTriple (shift4Val P x)) (pderiv k (allDegBeta P))
  let dγ1 := eval (midTriple (shift4Val P x)) (pderiv k (allDegGamma P))
  have hcomb : (α1 * x 1 + γ1) * (α1 * dβ1 - β1 * dα1) = 0 := by
    linear_combination
      α1 ^ 2 * hpdF0 - α1 * hdisc_d -
      (α1 * (dα1 * x 1 + dγ1)) * hx5 + dα1 * hdisc1
  have hw0 := (mul_eq_zero.mp hcomb).resolve_left hA1
  simpa [map_sub, map_mul] using hw0

private theorem weight1_false_of_two_coords (m₀ m₁ : Fin 4) (hne : m₀ ≠ m₁)
    (v : Vertex 4) (hwt : weightFin5 v = midToFin5 0) :
    v m₀ = false ∨ v m₁ = false := by
  revert m₀ m₁ hne v hwt; decide

private theorem weight2_false_of_three_coords (n₀ : Fin 4) (v : Vertex 4)
    (hwt : weightFin5 v = midToFin5 1) :
    ∃ m : Fin 4, m ≠ n₀ ∧ v m = false := by
  revert n₀ v hwt; decide

/-- **All-Degree `|N| ≤ 2` First Wronskian Vanishing (`W 0 = 0`, ALL degrees `d ≤ 16`):**
whenever `splitRegPoly P ≠ 0` and two distinct 3D facets `{v m₀ = false}` and `{v m₁ = false}`
vanish in `clearedGradY P`, ALL 4 weight-1 shifted derivatives vanish, forcing
`allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) = 0`
(so `φ = -β/α` is independent of `x₁`!). -/
theorem wronskian0_eq_zero_of_two_facet_collapse [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0)
    {m₀ m₁ : Fin 4} (hne : m₀ ≠ m₁)
    (hfac0 : ∀ v : Vertex 4, v m₀ = false → clearedGradY P v = 0)
    (hfac1 : ∀ v : Vertex 4, v m₁ = false → clearedGradY P v = 0) :
    allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) = 0 := by
  have hwt1 : ∀ v : Vertex 4, weightFin5 v = midToFin5 0 → clearedGradY P v = 0 := fun v hwt ↦ by
    rcases weight1_false_of_two_coords m₀ m₁ hne v hwt with h0 | h1
    · exact hfac0 v h0
    · exact hfac1 v h1
  by_contra hW0_ne
  exact hW0_ne (eq_zero_of_eval_shift_eq_zero_of_wronskian0_ne_zero hreg hW0_ne fun x hsr ↦
    wronskian_shift_eq_zero_of_weight_gradY_zero hMA hΔ hreg 0 hwt1 hsr)

-- Self-contained univariate Wronskian proportionality helpers (for `W 0 = 0 → φ` indep of `x₁`
-- and `|N| ≤ 1 → W 1 = 0`):
private theorem eval_aeval_poly' {σ : Type*} (f : σ → Polynomial K) (p : MvPolynomial σ K) (t : K) :
    (aeval f p).eval t = eval (fun i ↦ (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

private theorem poly_wronskian_prop' [CharZero K] {pα : Polynomial K} (hpα : pα ≠ 0) :
    ∀ (n : ℕ) (q : Polynomial K), q.natDegree ≤ n →
      pα * q.derivative = q * pα.derivative →
      ∃ c : K, q = Polynomial.C c * pα := by
  intro n
  have hcast_sub (m : ℕ) (hm : 1 ≤ m) : (((m - 1 : ℕ) : K) + 1) = (m : K) := by
    exact_mod_cast Nat.sub_add_cancel hm
  induction n with
  | zero =>
    intro q hqn hq
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hqn
    rw [hqC, Polynomial.derivative_C, mul_zero] at hq
    by_cases hc0 : q.coeff 0 = 0
    · exact ⟨0, by rw [hqC, hc0, map_zero, zero_mul]⟩
    · have hpα'0 : pα.derivative = 0 :=
        (mul_eq_zero.mp hq.symm).resolve_left (by simp [hc0])
      have hpα_deg : pα.natDegree = 0 := by
        by_contra hd
        have h0' := congrArg (fun r ↦ r.coeff (pα.natDegree - 1)) hpα'0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hd), hcast_sub _ (Nat.pos_of_ne_zero hd)] at h0'
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
          (Nat.cast_ne_zero.mpr hd) h0'
      have hpαC : pα = Polynomial.C (pα.coeff 0) :=
        Polynomial.eq_C_of_natDegree_le_zero (le_of_eq hpα_deg)
      have hα0ne : pα.coeff 0 ≠ 0 := fun h0 ↦ hpα (by rw [hpαC, h0, map_zero])
      refine ⟨q.coeff 0 / pα.coeff 0, ?_⟩
      conv_lhs => rw [hqC]
      conv_rhs => arg 2; rw [hpαC]
      rw [← map_mul, div_mul_cancel₀ _ hα0ne]
  | succ n ih =>
    intro q hqn hq
    by_cases hle : q.natDegree ≤ n
    · exact ih q hle hq
    · have hqdeg : q.natDegree = n + 1 := by omega
      have hqne : q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hqdeg; omega
      have hqd_ne : q.derivative ≠ 0 := by
        intro h0
        have h0' := congrArg (fun r ↦ r.coeff n) h0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h0'
        have hlc : q.coeff (n + 1) = q.leadingCoeff := by rw [← hqdeg]; rfl
        have hcast : ((n : K) + 1) = ((n + 1 : ℕ) : K) := by push_cast; rfl
        rw [hlc, hcast] at h0'
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hqne)
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) h0'
      have hpα'ne : pα.derivative ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hq
        exact mul_ne_zero hpα hqd_ne hq
      have hpα_pos : 1 ≤ pα.natDegree := by
        by_contra h0
        have hpC := Polynomial.eq_C_of_natDegree_le_zero (by omega : pα.natDegree ≤ 0)
        exact hpα'ne (by rw [hpC, Polynomial.derivative_C])
      have hqd_deg : q.derivative.natDegree = q.natDegree - 1 := by
        apply le_antisymm (Polynomial.natDegree_derivative_le q)
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ q.natDegree),
          hcast_sub _ (by omega : 1 ≤ q.natDegree)]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hqne)
          (Nat.cast_ne_zero.mpr (by omega : q.natDegree ≠ 0))
      have hpd_deg : pα.derivative.natDegree = pα.natDegree - 1 := by
        apply le_antisymm (Polynomial.natDegree_derivative_le pα)
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpα_pos, hcast_sub _ hpα_pos]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
          (Nat.cast_ne_zero.mpr (by omega : pα.natDegree ≠ 0))
      have hlc_qd : q.derivative.leadingCoeff = q.leadingCoeff * (q.natDegree : K) := by
        rw [Polynomial.leadingCoeff, hqd_deg, Polynomial.coeff_derivative,
          Nat.sub_add_cancel (by omega : 1 ≤ q.natDegree),
          hcast_sub _ (by omega : 1 ≤ q.natDegree)]
        rfl
      have hlc_pd : pα.derivative.leadingCoeff = pα.leadingCoeff * (pα.natDegree : K) := by
        rw [Polynomial.leadingCoeff, hpd_deg, Polynomial.coeff_derivative,
          Nat.sub_add_cancel hpα_pos, hcast_sub _ hpα_pos]
        rfl
      have hsame_deg : pα.natDegree = q.natDegree := by
        have hlc := congrArg Polynomial.leadingCoeff hq
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hlc_qd, hlc_pd] at hlc
        have hsub : pα.leadingCoeff * q.leadingCoeff * ((q.natDegree : K) - (pα.natDegree : K)) = 0 := by
          linear_combination hlc
        have hlc_ne := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
          (Polynomial.leadingCoeff_ne_zero.mpr hqne)
        exact (Nat.cast_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hlc_ne))).symm
      let c₁ : K := q.leadingCoeff / pα.leadingCoeff
      let q₁ : Polynomial K := q - Polynomial.C c₁ * pα
      have hq₁_wr : pα * q₁.derivative = q₁ * pα.derivative := by
        simp only [q₁, Polynomial.derivative_sub, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add]
        linear_combination hq
      have hq₁_deg : q₁.natDegree ≤ n := by
        have hle_max : q₁.natDegree ≤ n + 1 :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le (le_of_eq hqdeg) ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))
        by_contra hgt
        have hq₁_eq : q₁.natDegree = n + 1 := by omega
        have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hq₁_eq; omega
        have hlc0 : q₁.coeff (n + 1) = 0 := by
          simp only [q₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c₁]
          have h1 : q.coeff (n + 1) = q.leadingCoeff := by rw [← hqdeg]; rfl
          have h2 : pα.coeff (n + 1) = pα.leadingCoeff := by rw [← hqdeg, ← hsame_deg]; rfl
          rw [h1, h2, div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hpα), sub_self]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq₁_ne
          (by rw [Polynomial.leadingCoeff, hq₁_eq]; exact hlc0)
      obtain ⟨c₂, hc₂⟩ := ih q₁ hq₁_deg hq₁_wr
      exact ⟨c₁ + c₂, by rw [map_add, add_mul]; linear_combination hc₂⟩

private theorem line_cross_eq_of_wronskian_zero' [CharZero K]
    {α β : MvPolynomial (Fin 3) K} (k : Fin 3)
    (hwr : α * pderiv k β - β * pderiv k α = 0)
    (u v : Fin 3 → K) (huv : ∀ i : Fin 3, i ≠ k → u i = v i) :
    eval u α * eval v β = eval u β * eval v α := by
  let lineMap (x : Fin 3 → K) : Fin 3 → Polynomial K :=
    fun i ↦ if i = k then Polynomial.X else Polynomial.C (x i)
  let pα : Polynomial K := aeval (lineMap u) α
  let pβ : Polynomial K := aeval (lineMap u) β
  have hp_eval (G : MvPolynomial (Fin 3) K) (t : K) :
      (aeval (lineMap u) G).eval t = eval (update u k t) G := by
    rw [eval_aeval_poly']
    refine congrArg (fun f ↦ eval f G) (funext fun i ↦ ?_)
    by_cases hik : i = k <;> simp [lineMap, hik, update]
  have hp_deriv (G : MvPolynomial (Fin 3) K) :
      (aeval (lineMap u) G).derivative = aeval (lineMap u) (pderiv k G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
        pderiv_X, smul_eq_mul, ih, map_add]
      by_cases hik : i = k
      · subst hik; simp [lineMap]; ring
      · simp [lineMap, hik]; ring
  have hwr_poly : pα * pβ.derivative = pβ * pα.derivative := by
    apply sub_eq_zero.mp
    rw [hp_deriv α, hp_deriv β, ← map_mul, ← map_mul, ← map_sub, hwr, map_zero]
  have hu_eq : update u k (u k) = u := update_eq_self k u
  have hv_eq : update u k (v k) = v := by
    funext i; by_cases hik : i = k
    · subst hik; simp
    · simp [hik, huv i hik]
  by_cases hpα0 : pα = 0
  · have h1 : eval u α = 0 := by rw [← hu_eq, ← hp_eval α (u k)]; change pα.eval (u k) = 0; rw [hpα0, Polynomial.eval_zero]
    have h2 : eval v α = 0 := by rw [← hv_eq, ← hp_eval α (v k)]; change pα.eval (v k) = 0; rw [hpα0, Polynomial.eval_zero]
    simp [h1, h2]
  · obtain ⟨c, hc⟩ := poly_wronskian_prop' hpα0 pβ.natDegree pβ (le_refl _) hwr_poly
    have h1 : eval u β = c * eval u α := by
      have ha := congrArg (Polynomial.eval (u k)) hc
      simp only [Polynomial.eval_mul, Polynomial.eval_C, pα, pβ, hp_eval, hu_eq] at ha
      exact ha
    have h2 : eval v β = c * eval v α := by
      have hb := congrArg (Polynomial.eval (v k)) hc
      simp only [Polynomial.eval_mul, Polynomial.eval_C, pα, pβ, hp_eval, hv_eq] at hb
      exact hb
    rw [h1, h2]; ring

/-- **`φ` Independence of `x₁` under `W 0 = 0` (`CharZero K`):**
whenever `W 0 = 0`, `x4Val P ![x₀, a, x₂, x₃] = x4Val P ![x₀', b, x₂, x₃]` whenever both `α ≠ 0`. -/
theorem x4Val_indep_x1_of_wronskian0_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hW0 : allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) = 0)
    (x₀ x₀' a b x₂ x₃ : K)
    (hαa : eval ![a, x₂, x₃] (allDegAlpha P) ≠ 0)
    (hαb : eval ![b, x₂, x₃] (allDegAlpha P) ≠ 0) :
    x4Val P ![x₀, a, x₂, x₃] = x4Val P ![x₀', b, x₂, x₃] := by
  have hcross := line_cross_eq_of_wronskian_zero' (0 : Fin 3) hW0 ![a, x₂, x₃] ![b, x₂, x₃]
    (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
  have hma : midTriple ![x₀, a, x₂, x₃] = ![a, x₂, x₃] := by funext i; fin_cases i <;> rfl
  have hmb : midTriple ![x₀', b, x₂, x₃] = ![b, x₂, x₃] := by funext i; fin_cases i <;> rfl
  unfold x4Val; rw [hma, hmb]
  field_simp [hαa, hαb]
  linear_combination hcross

private theorem wronskian_eval_eq_zero_of_finite_roots' [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (j : Fin 3) (x : Fin 4 → K)
    (hregx : eval x (splitRegPoly P) ≠ 0)
    (pR : Polynomial K) (hpR_ne : pR ≠ 0)
    (hroots : ∀ t : K, IsSplitRegular P (update x j.succ t) →
      pR.eval (x4Val P (update x j.succ t)) = 0) :
    eval (midTriple x)
      (allDegAlpha P * pderiv j (allDegBeta P) - allDegBeta P * pderiv j (allDegAlpha P)) = 0 := by
  classical
  let line4 : Fin 4 → Polynomial K := fun i ↦ if i = j.succ then Polynomial.X else Polynomial.C (x i)
  let line3 : Fin 3 → Polynomial K := fun i ↦ if i = j then Polynomial.X else Polynomial.C (midTriple x i)
  have hline4_eval (G : MvPolynomial (Fin 4) K) (t : K) :
      (aeval line4 G).eval t = eval (update x j.succ t) G := by
    rw [eval_aeval_poly']
    exact congrArg (fun f ↦ eval f G) (funext fun i ↦ by by_cases h : i = j.succ <;> simp [line4, h, update])
  have hline3_eval (G : MvPolynomial (Fin 3) K) (t : K) :
      (aeval line3 G).eval t = eval (midTriple (update x j.succ t)) G := by
    rw [eval_aeval_poly']
    refine congrArg (fun f ↦ eval f G) (funext fun i ↦ ?_)
    fin_cases i <;> fin_cases j <;> simp [line3, midTriple, update]
  have hline3_deriv (G : MvPolynomial (Fin 3) K) :
      (aeval line3 G).derivative = aeval line3 (pderiv j G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
        pderiv_X, smul_eq_mul, ih, map_add]
      by_cases hij : i = j
      · subst hij; simp [line3]; ring
      · simp [line3, hij]; ring
  let pS : Polynomial K := aeval line4 (splitRegPoly P)
  have hpS_ne : pS ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (x j.succ)) h0
    rw [hline4_eval, update_eq_self, Polynomial.eval_zero] at hev
    exact hregx hev
  let pα : Polynomial K := aeval line3 (allDegAlpha P)
  let pβ : Polynomial K := aeval line3 (allDegBeta P)
  have hfin : (pR.roots.toFinset : Set K).Finite := Finset.finite_toSet _
  have hSfin : (pS.roots.toFinset : Set K).Finite := Finset.finite_toSet _
  let good : Set K := Set.univ \ (pS.roots.toFinset : Set K)
  have hgood_inf : good.Infinite := Set.Infinite.sdiff Set.infinite_univ hSfin
  have hmap_into : ∀ t ∈ good, x4Val P (update x j.succ t) ∈ (pR.roots.toFinset : Set K) := by
    intro t ht
    have hpSt : pS.eval t ≠ 0 := fun h0 ↦
      ht.2 (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpS_ne).mpr h0)))
    have hreg_t : eval (update x j.succ t) (splitRegPoly P) ≠ 0 := by rwa [← hline4_eval]
    have hsr_t := (eval_splitRegPoly_ne_zero_iff P (update x j.succ t)).mp hreg_t
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpR_ne).mpr (hroots t hsr_t)))
  have hcov : good ⊆ ⋃ c ∈ pR.roots.toFinset, {t ∈ good | x4Val P (update x j.succ t) = c} := by
    intro t ht
    exact Set.mem_biUnion (Finset.mem_coe.mp (hmap_into t ht)) ⟨ht, rfl⟩
  have hex : ∃ c ∈ pR.roots.toFinset, {t ∈ good | x4Val P (update x j.succ t) = c}.Infinite := by
    by_contra hall
    push Not at hall
    exact hgood_inf ((hfin.biUnion hall).subset hcov)
  obtain ⟨c, _, hinf_c⟩ := hex
  let pLin : Polynomial K := pβ + Polynomial.C c * pα
  have hpLin_zero : pLin = 0 := by
    by_contra hne
    have hsub : {t ∈ good | x4Val P (update x j.succ t) = c} ⊆ (pLin.roots.toFinset : Set K) := by
      rintro t ⟨htg, htc⟩
      have hpSt : pS.eval t ≠ 0 := fun h0 ↦
        htg.2 (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpS_ne).mpr h0)))
      have hsr_t := (eval_splitRegPoly_ne_zero_iff P (update x j.succ t)).mp (by rwa [← hline4_eval])
      have hval : pLin.eval t = 0 := by
        simp only [pLin, pα, pβ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hline3_eval]
        unfold x4Val at htc
        have hαt' : eval (midTriple (update x j.succ t)) (allDegAlpha P) ≠ 0 := hsr_t.1
        rw [← htc]; field_simp [hαt']; ring
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hval))
    exact hinf_c ((Finset.finite_toSet pLin.roots.toFinset).subset hsub)
  have hwr_poly : pα * pβ.derivative - pβ * pα.derivative = 0 := by
    have hpβ_eq : pβ = -(Polynomial.C c * pα) := eq_neg_of_add_eq_zero_left hpLin_zero
    rw [hpβ_eq, Polynomial.derivative_neg, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add]; ring
  have h0 := congrArg (Polynomial.eval (x j.succ)) hwr_poly
  simp only [pα, pβ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero,
    hline3_deriv, hline3_eval, update_eq_self] at h0
  simpa [map_sub, map_mul] using h0

private theorem wronskian_scale_of_cross_eq' [Infinite K] {α β : MvPolynomial (Fin 3) K} (k : Fin 3)
    (u v : Fin 3 → K) (huv : u k = v k)
    (hcross : ∀ t : K, eval (update u k t) α * eval (update v k t) β =
        eval (update u k t) β * eval (update v k t) α) :
    eval u α ^ 2 * eval v (α * pderiv k β - β * pderiv k α) =
      eval v α ^ 2 * eval u (α * pderiv k β - β * pderiv k α) := by
  let lm (x : Fin 3 → K) : Fin 3 → Polynomial K :=
    fun i ↦ if i = k then Polynomial.X else Polynomial.C (x i)
  have hev (x : Fin 3 → K) (G : MvPolynomial (Fin 3) K) (t : K) :
      (aeval (lm x) G).eval t = eval (update x k t) G := by
    rw [eval_aeval_poly']
    exact congrArg (fun f ↦ eval f G) (funext fun i ↦ by by_cases h : i = k <;> simp [lm, h, update])
  have hder (x : Fin 3 → K) (G : MvPolynomial (Fin 3) K) :
      (aeval (lm x) G).derivative = aeval (lm x) (pderiv k G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
        pderiv_X, smul_eq_mul, ih, map_add]
      by_cases h : i = k
      · subst h; simp [lm]; ring
      · simp [lm, h]; ring
  let puα := aeval (lm u) α; let puβ := aeval (lm u) β
  let pvα := aeval (lm v) α; let pvβ := aeval (lm v) β
  have hpeq : puα * pvβ - puβ * pvα = 0 := Polynomial.funext fun t ↦ by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, puα, puβ, pvα, pvβ, hev]
    exact sub_eq_zero.mpr (hcross t)
  have hdp := congrArg Polynomial.derivative hpeq
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_zero] at hdp
  have hcomb : puα ^ 2 * (pvα * pvβ.derivative - pvβ * pvα.derivative) =
      pvα ^ 2 * (puα * puβ.derivative - puβ * puα.derivative) := by
    linear_combination
      (puα * pvα) * hdp -
      (puα.derivative * pvα + puα * pvα.derivative) * hpeq
  have h0 := congrArg (Polynomial.eval (u k)) hcomb
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    puα, puβ, pvα, pvβ, hder, hev, update_eq_self] at h0
  rw [huv, update_eq_self] at h0
  simpa [map_sub, map_mul] using h0

/-- **All-Degree `|N| ≤ 1` First AND Second Wronskian Vanishing (`W 0 = W 1 = 0`, ALL degrees `d ≤ 16`):**
whenever `splitRegPoly P ≠ 0` and at most one weight-3 shifted derivative is nonzero
(`∀ n ≠ n₀, clearedGradY P (lagW3 n) = 0`), ALL weight-1 AND weight-2 shifted derivatives vanish,
forcing BOTH `W 0 = 0` AND `W 1 = 0` (so `φ = φ(x₃)` is univariate in `x₃` only!). -/
theorem wronskian01_eq_zero_of_card_N_le_one [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0)
    (n₀ : Fin 4) (hN1 : ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0) :
    (allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) = 0) ∧
    (allDegAlpha P * pderiv 1 (allDegBeta P) - allDegBeta P * pderiv 1 (allDegAlpha P) = 0) := by
  have hfac_of_lag (m : Fin 4) (hm : clearedGradY P (lagW3 m) = 0) :
      ∀ v : Vertex 4, v m = false → clearedGradY P v = 0 := fun v hvm ↦ by
    refine (clearedGradY_eq_zero_iff_eval_split hreg v).mpr fun x hsr ↦ ?_
    have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr v m hvm
    have hlag0 : eval (splitProfY P x) (pderiv (lagW3 m) P) = 0 :=
      (clearedGradY_eq_zero_iff_eval_split hreg (lagW3 m)).mp hm x hsr
    rw [hlag0, zero_mul] at hmix
    exact (mul_eq_zero.mp hmix).resolve_left hsr.2.2.1
  have hex2 : ∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧ m₀ ≠ n₀ ∧ m₁ ≠ n₀ := by
    fin_cases n₀
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  obtain ⟨m₀, m₁, hmne, hm0, hm1⟩ := hex2
  have hW0 : allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) = 0 :=
    wronskian0_eq_zero_of_two_facet_collapse hMA hΔ hreg hmne
      (hfac_of_lag m₀ (hN1 m₀ hm0)) (hfac_of_lag m₁ (hN1 m₁ hm1))
  have hwt2 : ∀ v : Vertex 4, weightFin5 v = midToFin5 1 → clearedGradY P v = 0 := fun v hwt ↦ by
    obtain ⟨m, hmn, hvm⟩ := weight2_false_of_three_coords n₀ v hwt
    exact hfac_of_lag m (hN1 m hmn) v hvm
  let W1 : MvPolynomial (Fin 3) K :=
    allDegAlpha P * pderiv 1 (allDegBeta P) - allDegBeta P * pderiv 1 (allDegAlpha P)
  have hW1 : W1 = 0 := by
    by_contra hne
    have hW1_indep (a b y z : K) :
        eval ![a, y, z] (allDegAlpha P) ^ 2 * eval ![b, y, z] W1 =
          eval ![b, y, z] (allDegAlpha P) ^ 2 * eval ![a, y, z] W1 :=
      wronskian_scale_of_cross_eq' (1 : Fin 3) ![a, y, z] ![b, y, z] rfl fun t ↦ by
        have h1 : update ![a, y, z] (1 : Fin 3) t = ![a, t, z] := by funext i; fin_cases i <;> rfl
        have h2 : update ![b, y, z] (1 : Fin 3) t = ![b, t, z] := by funext i; fin_cases i <;> rfl
        rw [h1, h2]
        exact line_cross_eq_of_wronskian_zero' (0 : Fin 3) hW0 ![a, t, z] ![b, t, z]
          (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
    let emb : Fin 3 → Fin 4 := fun i ↦ match i with | 0 => 1 | 1 => 3 | 2 => 0
    have hemb : Function.Injective emb := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [emb] at h ⊢
    let R4 : MvPolynomial (Fin 4) K := rename emb W1
    let W1_4 : MvPolynomial (Fin 4) K := rename Fin.succ W1
    have hW1_4_ne : W1_4 ≠ 0 := fun h0 ↦
      hne ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa [W1_4] using h0))
    have hR4_ne : R4 ≠ 0 := fun h0 ↦
      hne ((MvPolynomial.rename_injective emb hemb) (by simpa [R4] using h0))
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hreg hW1_4_ne) hR4_ne)
    rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hx
    obtain ⟨⟨hregx, hW1x⟩, hRx⟩ := hx
    let pR : Polynomial K := aeval ![Polynomial.C (x 1), Polynomial.C (x 3), Polynomial.X] W1
    have hpR_eval (s : K) : pR.eval s = eval ![x 1, x 3, s] W1 := by
      rw [eval_aeval_poly']
      exact congrArg (fun f ↦ eval f W1) (funext fun i ↦ by fin_cases i <;> simp)
    have hpR_ne : pR ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval (x 0)) h0
      rw [hpR_eval, Polynomial.eval_zero] at hev
      apply hRx
      have hc' : (x ∘ emb) = ![x 1, x 3, x 0] := by funext i; fin_cases i <;> rfl
      simpa [R4, eval_rename, hc'] using hev
    have hW_zero := wronskian_eval_eq_zero_of_finite_roots' (1 : Fin 3) x hregx pR hpR_ne fun t hsr_t ↦ by
      rw [hpR_eval]
      have hmt : midTriple (shift4Val P (update x (1 : Fin 3).succ t)) =
          ![t, x 3, x4Val P (update x (1 : Fin 3).succ t)] := by
        funext i; fin_cases i <;> rfl
      have hW1_t : eval ![t, x 3, x4Val P (update x (1 : Fin 3).succ t)] W1 = 0 := by
        rw [← hmt]; exact wronskian_shift_eq_zero_of_weight_gradY_zero hMA hΔ hreg 1 hwt2 hsr_t
      have hα1_t : eval ![t, x 3, x4Val P (update x (1 : Fin 3).succ t)] (allDegAlpha P) ≠ 0 := by
        rw [← hmt]; exact hsr_t.2.1
      have hind := hW1_indep t (x 1) (x 3) (x4Val P (update x (1 : Fin 3).succ t))
      rw [hW1_t, mul_zero] at hind
      exact (mul_eq_zero.mp hind).resolve_left (pow_ne_zero 2 hα1_t)
    apply hW1x
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    simpa [W1_4, W1, eval_rename, hmid] using hW_zero
  exact ⟨hW0, hW1⟩

end SmallNWronskian

/-! ## 2. `ConstBgComplete` Fixed-Point & `|N| = 0` Translation Obstructions -/

section ConstBgObstructions

variable {K : Type*} [Field K]

/-- **Universal Fixed-Point Singularity (`ConstBgComplete` → Branch II, ALL degrees `d ≤ 16`):**
over any algebraically closed field `K` of characteristic zero, for ANY `IsBHCCPoly P` with
`allDegDisc P = 0`, EVERY finite fixed point `t : K` of `φ` (`α(t,t,t) ≠ 0 ∧ x4Val P ![t,t,t,t] = t`)
MUST be a singular point of `allDegA P` (`eval ![t,t,t,t] (allDegA P) = 0`)! -/
theorem eval_allDegA_eq_zero_of_fixed_point_isBHCCPoly [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) (hΔ : allDegDisc P = 0)
    (t : K) (hα : eval ![t, t, t] (allDegAlpha P) ≠ 0)
    (hfix : x4Val P ![t, t, t, t] = t) :
    eval ![t, t, t, t] (allDegA P) = 0 := by
  by_contra hAne
  have hMA : IsMultiAffine P := (allDegCandidate_of_isBHCCPoly h).1.multiAffine
  have hmid : midTriple ![t, t, t, t] = ![t, t, t] := by funext i; fin_cases i <;> rfl
  have hprof : splitProfX P ![t, t, t, t] = fun _ ↦ t := by
    funext v
    rw [congrFun (splitProfX_eq_weightFin5 P ![t, t, t, t]) v, hfix]
    generalize weightFin5 v = k; fin_cases k <;> rfl
  have hroot : polyFn P (fun _ ↦ t) = 0 := by
    change eval (fun _ ↦ t) P = 0
    rw [← hprof]
    exact eval_splitProfX_eq_zero hMA hΔ (hmid ▸ hα)
  have hreg : eval (fun _ ↦ t) (pderiv top4V P) ≠ 0 := by
    rw [← hprof, eval_pderiv_top4V_splitProfX hMA]
    exact hAne
  exact not_hasRegularConstantRoot_of_isBHCCPoly h ⟨t, hroot, hreg⟩

private theorem pderiv_commonTranslate (c : K) (v : Vertex 4) (P : MvPolynomial (Vertex 4) K) :
    pderiv v (commonTranslate c P) = commonTranslate c (pderiv v P) := by
  unfold commonTranslate AffineCubeConjugacy.substitute
  have hsub : (fun u : Vertex 4 ↦ C ((fun _ : Vertex 4 ↦ (1 : K)) u) * X u + C c) =
      (fun u : Vertex 4 ↦ X u + C c) := by funext u; simp
  rw [hsub]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w ih =>
    rw [map_mul, bind₁_X_right, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, bind₁_X_right, pderiv_C, add_zero, pderiv_X, ih]
    by_cases hvw : w = v
    · subst hvw; simp
    · simp [Pi.single_eq_of_ne hvw]

/-- **`|N| = 0` Normal Form after Constant Translation + `ConstBgComplete` Obstruction:**
for any `IsBHCCPoly P` with `allDegDisc P = 0`, `splitRegPoly P ≠ 0`, and
`∀ n, clearedGradY P (lagW3 n) = 0`, translating by the constant `c₀` from `const_phi_of_zero_N`
yields `Q := commonTranslate c₀ P` with:
- `IsBHCCPoly Q`, `allDegAlpha Q ≠ 0`, `allDegDisc Q = 0`, `splitRegPoly Q ≠ 0`,
- `allDegBeta Q = 0` and `allDegDelta Q = 0` (so `x4Val Q x = 0` and `x5Val Q x = 0` identically!),
- `∀ v ≠ top4V, clearedGradY Q v = 0`,
- AND **`eval 0 (allDegA Q) = 0`** (from `not_hasRegularConstantRoot_of_isBHCCPoly`!)! -/
theorem zero_N_translate_normal_form [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P)
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0)
    (hN0 : ∀ n : Fin 4, clearedGradY P (lagW3 n) = 0) :
    ∃ c₀ : K,
      let Q := commonTranslate c₀ P
      IsBHCCPoly Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧ splitRegPoly Q ≠ 0 ∧
      allDegBeta Q = 0 ∧ allDegDelta Q = 0 ∧
      (∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0) ∧
      eval 0 (allDegA Q) = 0 := by
  have hC := (allDegCandidate_of_isBHCCPoly h).1
  obtain ⟨c₀, hβP, hδP⟩ := const_phi_of_zero_N hC.multiAffine hC.consistent hΔ hreg hN0
  refine ⟨c₀, ?_⟩
  let Q := commonTranslate c₀ P
  have hQ : IsBHCCPoly Q := isBHCCPoly_commonTranslate c₀ h
  have hQ_MA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly hQ).1.multiAffine
  have hαQ_eval (m : Fin 3 → K) : eval m (allDegAlpha Q) = eval (fun i ↦ m i + c₀) (allDegAlpha P) :=
    (eval_allDegCoeffs_commonTranslate c₀ hC.multiAffine m).1
  have hβQ : allDegBeta Q = 0 := by
    refine MvPolynomial.funext fun m ↦ ?_
    have h1 := (eval_allDegCoeffs_commonTranslate c₀ hC.multiAffine m).2.1
    rw [h1, hβP]; simp [map_neg, map_mul, eval_C]; ring
  have hδQ : allDegDelta Q = 0 := by
    refine MvPolynomial.funext fun m ↦ ?_
    have h1 := (eval_allDegCoeffs_commonTranslate c₀ hC.multiAffine m).2.2.2
    rw [h1, hβP, hδP]; simp [map_neg, map_mul, eval_C]; ring
  have hΔQ : allDegDisc Q = 0 := by simp [allDegDisc, hβQ, hδQ]
  have hαP_ne : allDegAlpha P ≠ 0 := by intro h0; apply hreg; simp [splitRegPoly, h0]
  have hαQ_ne : allDegAlpha Q ≠ 0 := by
    obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr hαP_ne
    intro h0
    have := congrArg (MvPolynomial.eval (fun i ↦ m i - c₀)) h0
    rw [hαQ_eval, map_zero] at this
    have hadd : (fun i : Fin 3 ↦ m i - c₀ + c₀) = m := by funext i; ring
    rw [hadd] at this; exact hm this
  have hAQ_eval (x : Fin 4 → K) : eval x (allDegA Q) = eval (fun i ↦ x i + c₀) (allDegA P) := by
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    have hmidc : ((fun i ↦ x i + c₀) ∘ (Fin.succ : Fin 3 → Fin 4)) = fun i ↦ midTriple x i + c₀ := by
      funext i; fin_cases i <;> rfl
    obtain ⟨hαe, _, hγe, _⟩ := eval_allDegCoeffs_commonTranslate c₀ hC.multiAffine (midTriple x)
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hmid, hmidc, Q, hαe, hγe]
    ring
  have hx4Q (x : Fin 4 → K) : x4Val Q x = 0 := by unfold x4Val; simp [hβQ]
  have hx4P (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha P) ≠ 0) : x4Val P x = c₀ := by
    unfold x4Val; rw [hβP]; simp [map_neg, map_mul, eval_C]
    field_simp [hαx]
  have hregQ : splitRegPoly Q ≠ 0 := by
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hreg
    have hsrP := (eval_splitRegPoly_ne_zero_iff P x).mp hx
    let y : Fin 4 → K := fun i ↦ x i - c₀
    have hyc : (fun i ↦ y i + c₀) = x := by funext i; simp [y]
    have hmid_yc : (fun i : Fin 3 ↦ midTriple y i + c₀) = midTriple x := by
      funext i; fin_cases i <;> simp [y, midTriple]
    have hsh_yc : (fun i : Fin 4 ↦ shift4Val Q y i + c₀) = shift4Val P x := by
      funext i; fin_cases i <;> simp [shift4Val, y, hx4Q, hx4P x hsrP.1]
    have hmid_sh_yc : (fun i : Fin 3 ↦ midTriple (shift4Val Q y) i + c₀) = midTriple (shift4Val P x) := by
      funext i; fin_cases i <;> simp [shift4Val, y, midTriple, hx4Q, hx4P x hsrP.1]
    have hsrQ : IsSplitRegular Q y := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hαQ_eval, hmid_yc]; exact hsrP.1
      · rw [hαQ_eval, hmid_sh_yc]; exact hsrP.2.1
      · rw [hAQ_eval, hyc]; exact hsrP.2.2.1
      · rw [hAQ_eval, hsh_yc]; exact hsrP.2.2.2
    intro h0
    have := congrArg (MvPolynomial.eval y) h0
    rw [map_zero] at this
    exact (eval_splitRegPoly_ne_zero_iff Q y).mpr hsrQ this
  have hntP := allDeg_splitLayer_all_nontop_zero_of_zero_N hC.multiAffine hC.consistent hΔ hreg hN0
  have hntQ : ∀ v : Vertex 4, v ≠ top4V → clearedGradY Q v = 0 := fun v hv ↦ by
    refine (clearedGradY_eq_zero_iff_eval_split hregQ v).mpr fun y hsrQ ↦ ?_
    let x : Fin 4 → K := fun i ↦ y i + c₀
    have hmid_xc : midTriple x = fun i ↦ midTriple y i + c₀ := by funext i; fin_cases i <;> rfl
    have hαPx : eval (midTriple x) (allDegAlpha P) ≠ 0 := by rw [hmid_xc, ← hαQ_eval]; exact hsrQ.1
    have hsh_xc : shift4Val P x = fun i ↦ shift4Val Q y i + c₀ := by
      funext i; fin_cases i <;> simp [shift4Val, x, hx4Q, hx4P x hαPx]
    have hmid_sh_xc : midTriple (shift4Val P x) = fun i ↦ midTriple (shift4Val Q y) i + c₀ := by
      funext i; fin_cases i <;> simp [shift4Val, x, midTriple, hx4Q, hx4P x hαPx]
    have hsrP : IsSplitRegular P x := by
      refine ⟨hαPx, ?_, ?_, ?_⟩
      · rw [hmid_sh_xc, ← hαQ_eval]; exact hsrQ.2.1
      · rw [← hAQ_eval]; exact hsrQ.2.2.1
      · rw [hsh_xc, ← hAQ_eval]; exact hsrQ.2.2.2
    have hpd_tr : pderiv v Q = commonTranslate c₀ (pderiv v P) :=
      pderiv_commonTranslate c₀ v P
    have hprof_eq : (fun w : Vertex 4 ↦ splitProfY Q y w + c₀) = splitProfY P x := by
      funext w
      rw [congrFun (splitProfY_eq_weightFin5 Q y) w, congrFun (splitProfY_eq_weightFin5 P x) w]
      have hx5Q : x5Val Q y = 0 := by unfold x5Val; exact hx4Q _
      have hx5P : x5Val P x = c₀ := by unfold x5Val; exact hx4P _ hsrP.2.1
      generalize weightFin5 w = k
      fin_cases k <;> simp [x, hx4Q, hx4P x hαPx, hx5Q, hx5P]
    rw [hpd_tr]
    have hev_ct : eval (splitProfY Q y) (commonTranslate c₀ (pderiv v P)) =
        eval (fun w ↦ splitProfY Q y w + c₀) (pderiv v P) := by
      unfold commonTranslate AffineCubeConjugacy.substitute
      change eval (splitProfY Q y) (eval₂ C _ (pderiv v P)) = _
      rw [eval_eval₂]
      have hid : (MvPolynomial.eval (splitProfY Q y)).comp C = RingHom.id K := by ext a; simp
      rw [hid]; change eval₂ (RingHom.id K) _ _ = eval₂ (RingHom.id K) _ _
      congr 1; funext w; simp
    rw [hev_ct, hprof_eq]
    exact (clearedGradY_eq_zero_iff_eval_split hreg v).mp (hntP v hv) x hsrP
  have hA0 : eval 0 (allDegA Q) = 0 := by
    by_contra hAne
    have hroot : polyFn Q (fun _ ↦ (0 : K)) = 0 := by
      change eval 0 Q = 0
      have hlayer : eval (fun _ : Fin 5 ↦ (0 : K)) (layerPoly Q) = eval 0 Q := by
        rw [eval_layerPoly]; rfl
      rw [← hlayer, layerPoly_eq_allDegDecomp hQ_MA]
      simp [hβQ, hδQ]
    have hreg0 : eval (fun _ ↦ (0 : K)) (pderiv top4V Q) ≠ 0 := by
      have h0 : (0 : Fin 4 → K) = ![0, 0, 0, 0] := by funext i; fin_cases i <;> rfl
      have hprof0 : splitProfX Q ![0, 0, 0, 0] = fun _ ↦ (0 : K) := by
        funext v; rw [congrFun (splitProfX_eq_weightFin5 Q ![0, 0, 0, 0]) v, hx4Q]
        generalize weightFin5 v = k; fin_cases k <;> rfl
      rw [← hprof0, eval_pderiv_top4V_splitProfX hQ_MA, ← h0]
      exact hAne
    exact not_hasRegularConstantRoot_of_isBHCCPoly hQ ⟨0, hroot, hreg0⟩
  exact ⟨hQ, hαQ_ne, hΔQ, hregQ, hβQ, hδQ, hntQ, hA0⟩

end ConstBgObstructions

/-! ## 3. `hShiftUnified` Structural Dichotomy (`clearedAlpha1 = 0` vs `clearedAlpha1 ≠ 0`) -/

section ShiftUnifiedDichotomy

variable {K : Type*} [Field K]

/-- **Pole-Collapse Wronskian Forcing (`clearedAlpha1 = 0 → W 0 = 0`, ALL degrees `d ≤ 16`):**
if `allDegAlpha P ≠ 0` and `clearedAlpha1 P = 0` (i.e. `α(x₂, x₃, φ(x₁, x₂, x₃)) = 0` identically),
then `W 0 = α ∂_0 β - β ∂_0 α = 0` (so `φ` is independent of `x₁`)! -/
theorem wronskian0_eq_zero_of_clearedAlpha1_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) (hα1 : clearedAlpha1 P = 0) :
    allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) = 0 := by
  classical
  let W0 : MvPolynomial (Fin 3) K :=
    allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P)
  have hα_mid_ne : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P) ≠ 0 := fun h0 ↦
    hα ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using h0))
  -- At any `x` with `α(midTriple x) ≠ 0`, `α(x₂, x₃, x4Val P x) = 0`!
  have hα1_eval (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha P) ≠ 0) :
      eval ![x 2, x 3, x4Val P x] (allDegAlpha P) = 0 := by
    have h0 := congrArg (MvPolynomial.eval x) hα1
    rw [eval_clearedAlpha1 P x hαx, map_zero] at h0
    have hsh : midTriple (shift4Val P x) = ![x 2, x 3, x4Val P x] := by funext i; fin_cases i <;> rfl
    rw [← hsh]
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
  -- Suppose `W0 ≠ 0`. Pick `(x₁, x₂, x₃)` where `α(x₁, x₂, x₃) ≠ 0`, `W0(x₁, x₂, x₃) ≠ 0`,
  -- AND `α(x₂, x₃, x₀) ≠ 0` (so `pR(s) := α(x₂, x₃, s)` is a NONZERO univariate polynomial!).
  by_contra hW0_ne
  let emb : Fin 3 → Fin 4 := fun i ↦ match i with | 0 => 2 | 1 => 3 | 2 => 0
  have hemb : Function.Injective emb := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [emb] at h ⊢
  let α_emb : MvPolynomial (Fin 4) K := rename emb (allDegAlpha P)
  have hα_emb_ne : α_emb ≠ 0 := fun h0 ↦
    hα ((MvPolynomial.rename_injective emb hemb) (by simpa [α_emb] using h0))
  let W0_4 : MvPolynomial (Fin 4) K := rename Fin.succ W0
  have hW0_4_ne : W0_4 ≠ 0 := fun h0 ↦
    hW0_ne ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by rw [map_zero]; exact h0))
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (mul_ne_zero hα_mid_ne hW0_4_ne) hα_emb_ne)
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hx
  obtain ⟨⟨hαx4, hW0x4⟩, hαembx⟩ := hx
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  have hαx : eval (midTriple x) (allDegAlpha P) ≠ 0 := by simpa [eval_rename, hmid] using hαx4
  let pR : Polynomial K := aeval ![Polynomial.C (x 2), Polynomial.C (x 3), Polynomial.X] (allDegAlpha P)
  have hpR_eval (s : K) : pR.eval s = eval ![x 2, x 3, s] (allDegAlpha P) := by
    rw [eval_aeval_poly']
    exact congrArg (fun f ↦ eval f (allDegAlpha P)) (funext fun i ↦ by fin_cases i <;> simp)
  have hpR_ne : pR ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (x 0)) h0
    rw [hpR_eval, Polynomial.eval_zero] at hev
    apply hαembx
    have hc' : (x ∘ emb) = ![x 2, x 3, x 0] := by funext i; fin_cases i <;> rfl
    simpa [α_emb, eval_rename, hc'] using hev
  -- Along the line `t ↦ update x 1 t`: whenever `α(t, x 2, x 3) ≠ 0`, `x4Val` is a root of `pR`!
  let line3 : Fin 3 → Polynomial K := fun i ↦ if i = 0 then Polynomial.X else Polynomial.C (midTriple x i)
  have hline3_eval (G : MvPolynomial (Fin 3) K) (t : K) :
      (aeval line3 G).eval t = eval (midTriple (update x 1 t)) G := by
    rw [eval_aeval_poly']
    refine congrArg (fun f ↦ eval f G) (funext fun i ↦ ?_)
    fin_cases i <;> simp [line3, midTriple, update]
  have hline3_deriv (G : MvPolynomial (Fin 3) K) :
      (aeval line3 G).derivative = aeval line3 (pderiv 0 G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
        pderiv_X, smul_eq_mul, ih, map_add]
      by_cases hi0 : i = 0
      · subst hi0; simp [line3]; ring
      · simp [line3, hi0]; ring
  let pα : Polynomial K := aeval line3 (allDegAlpha P)
  let pβ : Polynomial K := aeval line3 (allDegBeta P)
  have hpα_ne : pα ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (x 1)) h0
    rw [hline3_eval, update_eq_self, Polynomial.eval_zero] at hev
    exact hαx hev
  let good : Set K := Set.univ \ (pα.roots.toFinset : Set K)
  have hgood_inf : good.Infinite := Set.Infinite.sdiff Set.infinite_univ (Finset.finite_toSet _)
  have hmap_into : ∀ t ∈ good, x4Val P (update x 1 t) ∈ (pR.roots.toFinset : Set K) := by
    intro t ht
    have hαt : eval (midTriple (update x 1 t)) (allDegAlpha P) ≠ 0 := by
      rw [← hline3_eval]
      exact fun h0 ↦ ht.2 (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpα_ne).mpr h0)))
    have hroot : pR.eval (x4Val P (update x 1 t)) = 0 := by
      rw [hpR_eval]
      have h2 : (update x 1 t) 2 = x 2 := by simp
      have h3 : (update x 1 t) 3 = x 3 := by simp
      rw [← h2, ← h3]
      exact hα1_eval (update x 1 t) hαt
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpR_ne).mpr hroot))
  have hcov : good ⊆ ⋃ c ∈ pR.roots.toFinset, {t ∈ good | x4Val P (update x 1 t) = c} := by
    intro t ht
    exact Set.mem_biUnion (Finset.mem_coe.mp (hmap_into t ht)) ⟨ht, rfl⟩
  have hex : ∃ c ∈ pR.roots.toFinset, {t ∈ good | x4Val P (update x 1 t) = c}.Infinite := by
    by_contra hall
    push Not at hall
    exact hgood_inf (((pR.roots.toFinset.finite_toSet).biUnion hall).subset hcov)
  obtain ⟨c, _, hinf_c⟩ := hex
  let pLin : Polynomial K := pβ + Polynomial.C c * pα
  have hpLin_zero : pLin = 0 := by
    by_contra hne
    have hsub : {t ∈ good | x4Val P (update x 1 t) = c} ⊆ (pLin.roots.toFinset : Set K) := by
      rintro t ⟨htg, htc⟩
      have hαt : eval (midTriple (update x 1 t)) (allDegAlpha P) ≠ 0 := by
        rw [← hline3_eval]
        exact fun h0 ↦ htg.2 (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpα_ne).mpr h0)))
      have hval : pLin.eval t = 0 := by
        simp only [pLin, pα, pβ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hline3_eval]
        unfold x4Val at htc; rw [← htc]; field_simp [hαt]; ring
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hval))
    exact hinf_c ((Finset.finite_toSet pLin.roots.toFinset).subset hsub)
  have hwr_poly : pα * pβ.derivative - pβ * pα.derivative = 0 := by
    have hpβ_eq : pβ = -(Polynomial.C c * pα) := eq_neg_of_add_eq_zero_left hpLin_zero
    rw [hpβ_eq, Polynomial.derivative_neg, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add]; ring
  have h0 := congrArg (Polynomial.eval (x 1)) hwr_poly
  simp only [pα, pβ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero,
    hline3_deriv, hline3_eval, update_eq_self] at h0
  apply hW0x4
  simpa [W0_4, W0, eval_rename, hmid, map_sub, map_mul] using h0

/-- **Active 1-Step Shift Wronskian Nonvanishing (`clearedAlpha1 ≠ 0 ∧ clearedA1 = 0 → W 0 ≠ 0`,
ALL degrees `d ≤ 16`):**
if `allDegAlpha P ≠ 0`, `clearedAlpha1 P ≠ 0`, and `clearedA1 P = 0`, then `φ` MUST genuinely
depend on `x₁` (`W 0 ≠ 0`)! -/
theorem wronskian0_ne_zero_of_clearedAlpha1_ne_zero_clearedA1_eq_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hα : allDegAlpha P ≠ 0)
    (hα1 : clearedAlpha1 P ≠ 0) (hA1 : clearedA1 P = 0) :
    allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) ≠ 0 := by
  classical
  intro hW0
  have hα_mid_ne : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P) ≠ 0 := fun h0 ↦
    hα ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using h0))
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hα_mid_ne hα1)
  rw [map_mul, mul_ne_zero_iff] at hx
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  have hαx : eval (midTriple x) (allDegAlpha P) ≠ 0 := by simpa [eval_rename, hmid] using hx.1
  have hα1x : eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0 := by
    have h1 := hx.2
    rw [eval_clearedAlpha1 P x hαx] at h1
    exact right_ne_zero_of_mul h1
  -- Pick `t ≠ x 1` with `α(t, x 2, x 3) ≠ 0`!
  let line3 : Fin 3 → Polynomial K := fun i ↦ if i = 0 then Polynomial.X else Polynomial.C (midTriple x i)
  have hline3_eval (t : K) : (aeval line3 (allDegAlpha P)).eval t = eval ![t, x 2, x 3] (allDegAlpha P) := by
    rw [eval_aeval_poly']
    exact congrArg (fun f ↦ eval f (allDegAlpha P)) (funext fun i ↦ by fin_cases i <;> simp [line3, midTriple])
  have hpα_ne : aeval line3 (allDegAlpha P) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (x 1)) h0
    rw [hline3_eval, Polynomial.eval_zero] at hev
    have hm : ![x 1, x 2, x 3] = midTriple x := by funext i; fin_cases i <;> rfl
    rw [hm] at hev; exact hαx hev
  let S : Finset K := insert (x 1) (aeval line3 (allDegAlpha P)).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset S
  have htx1 : t ≠ x 1 := fun h ↦ ht (h ▸ Finset.mem_insert_self (x 1) _)
  have hαt : eval ![t, x 2, x 3] (allDegAlpha P) ≠ 0 := by
    rw [← hline3_eval]
    intro h0
    exact ht (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpα_ne).mpr h0)))
  let y : Fin 4 → K := update x 1 t
  have hmy : midTriple y = ![t, x 2, x 3] := by funext i; fin_cases i <;> simp [y, midTriple]
  have hαy : eval (midTriple y) (allDegAlpha P) ≠ 0 := by rw [hmy]; exact hαt
  -- Because `W 0 = 0`, `x4Val P y = x4Val P x`!
  have hx4_eq : x4Val P y = x4Val P x := by
    have hmx : midTriple x = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    have h1 := x4Val_indep_x1_of_wronskian0_zero hW0 (y 0) (x 0) t (x 1) (x 2) (x 3) hαt (hmx ▸ hαx)
    have hy_eq : y = ![y 0, t, x 2, x 3] := by funext i; fin_cases i <;> simp [y]
    have hx_eq : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    rw [← hy_eq, ← hx_eq] at h1; exact h1
  have hmsh_eq : midTriple (shift4Val P y) = midTriple (shift4Val P x) := by
    funext i; fin_cases i <;> simp [y, shift4Val, midTriple, hx4_eq]
  -- Evaluate `clearedA1 P = 0` at both `x` and `y`:
  have hAx : eval (shift4Val P x) (allDegA P) = 0 := by
    have h0 := congrArg (MvPolynomial.eval x) hA1
    rw [eval_clearedA1 P x hαx, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
  have hAy : eval (shift4Val P y) (allDegA P) = 0 := by
    have h0 := congrArg (MvPolynomial.eval y) hA1
    rw [eval_clearedA1 P y hαy, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαy)
  have hA_exp (z : Fin 4 → K) :
      eval (shift4Val P z) (allDegA P) =
        eval (midTriple (shift4Val P z)) (allDegAlpha P) * z 1 +
        eval (midTriple (shift4Val P z)) (allDegGamma P) := by
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, shift4Val]
    rfl
  rw [hA_exp] at hAx hAy
  rw [hmsh_eq] at hAy
  have hy1 : y 1 = t := by simp [y]
  rw [hy1] at hAy
  have hdiff : eval (midTriple (shift4Val P x)) (allDegAlpha P) * (t - x 1) = 0 := by
    linear_combination hAy - hAx
  exact mul_ne_zero hα1x (sub_ne_zero.mpr htx1) hdiff

end ShiftUnifiedDichotomy

end IntegrableSystems.BHCC.GlobalO1Branch2
