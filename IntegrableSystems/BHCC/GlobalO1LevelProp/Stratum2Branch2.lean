module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.Stratum2Complete

/-!
# Stratum 2 Branch 2 Algebraic Classification, Branch 2b `r = 3` Closure & Master `stratum2_reduction`

This module completes the reduction of **Stratum 2 (`(1, 1)`-proportional)** in ALL degrees `d ≤ 16`:
1. **Section 1 — Pure Multiaffine Branch 2 Classification**:
   For any multiaffine diagonal-vanishing `F_A, F_B : MvPolynomial (Fin 4) K` (`[Field K] [CharZero K]`)
   with `diagTaylor1Vec t F_A ∥ diagTaylor1Vec t F_B` and `L_A ∣ Q_H` (i.e. Branch 1 does not hold):
   - **`|supp(L_A)| = 4`** (`supp4_exactTopProp`): forces `∃ λ, F_B = C λ * F_A` directly via
     `exactTopProp_of_quadTaylor_proportional`!
   - **`|supp(L_A)| = 3`** (`supp3_normalForm`): forces EITHER `∃ λ, F_B = C λ * F_A` OR
     **Branch 2c** (`F_A = G(y_{≠q}) * (α + β X q)`, `F_B = G(y_{≠q}) * (γ + δ X q)`).
   - **`|supp(L_A)| = 2`** (`supp2_normalForm`): forces EITHER `∃ λ, F_B = C λ * F_A` OR
     **Branch 2a** (`F_A = (X i₀ - X i₁) * G_A`, `F_B = (X i₀ - X i₁) * G_B`) OR
     **Branch 2b** (`F_B - C λ * F_A = C c_H * (X i₀ - X i₁) * (X q₁ - X q₂)` with `c_H ≠ 0`, `β_A ≠ 0`).
2. **Section 2 — Branch 2b `r = 3` Cubic-Curve Closure (`branch2b_top_proportional`)**:
   Closes ALL 6 unordered pairs `(i₀, i₁)` of `Fin 4`:
   - `adj (0, 1)` via `proportional_of_two_zero_slot_01`,
   - `adj (2, 3)` via `proportional_of_two_zero_slot_34`,
   - `adj (1, 2)` via `w ↦ w + λ e_{(0, 1)}` + `proportional_of_shift4_cross`,
   - `nonadj (0, 2)` via `proportional_of_two_zero_slot_03`,
   - `nonadj (0, 3)` via `proportional_of_two_zero_slot_04`,
   - `nonadj (1, 3)` via `proportional_of_two_zero_slot_14`.
3. **Section 3 — Master `stratum2_reduction`**:
   Combines `branch1_top_proportional`, Branch 2 classification, and `branch2b_top_proportional`:
   every Stratum-2 `AllDegCandidate P` (at every `(x₀, x₁, x₂)` where `diagTaylor1Vec (topA) ≢ 0`)
   satisfies EITHER Exact Top Proportionality (`topB P x₁ x₂ x₃ ∥ topA P x₁ x₂ x₃` for all `x₃`),
   OR Branch 2a, OR Branch 2c!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.AllMinusAllDeg

/-! ## Section 1: Pure Multiaffine Branch 2 Classification -/

section Branch2Algebra

variable {K : Type*} [Field K]

private lemma pderiv_comm_b2 (i j : Fin 4) (F : MvPolynomial (Fin 4) K) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext d; simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    rw [add_right_comm]; ring

private lemma pderiv_C_mul' (m : Fin 4) (c : K) (F : MvPolynomial (Fin 4) K) :
    pderiv m (C c * F) = C c * pderiv m F := by
  rw [Derivation.leibniz, pderiv_C]; simp [smul_eq_mul]

private lemma eval_update_of_deg0 {G : MvPolynomial (Fin 4) K} {m : Fin 4}
    (h0 : G.degreeOf m = 0) (v : Fin 4 → K) (a : K) :
    eval (Function.update v m a) G = eval v G := by
  have hp0 : pderiv m G = 0 :=
    pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; omega)
  have u1 := eval_update_of_degreeOf_le_one (h0.le.trans (Nat.zero_le 1)) v a
  have u2 := eval_update_of_degreeOf_le_one (h0.le.trans (Nat.zero_le 1)) v (v m)
  rw [Function.update_eq_self] at u2
  rw [hp0, map_zero, mul_zero, zero_add] at u1 u2
  rw [u1, ← u2]

private lemma degreeOf_pderiv_self_zero {F : MvPolynomial (Fin 4) K} {m : Fin 4}
    (hMA : F.degreeOf m ≤ 1) : (pderiv m F).degreeOf m = 0 := by
  rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
  have hmF : d + Finsupp.single m 1 ∈ F.support := by
    rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
  have hle := (monomial_le_degreeOf m hmF).trans hMA
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega

private lemma degreeOf_pderiv_le' (i j : Fin 4) (F : MvPolynomial (Fin 4) K) :
    (pderiv i F).degreeOf j ≤ F.degreeOf j := by
  rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
  have hmF : d + Finsupp.single i 1 ∈ F.support := by
    rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
  have hle := monomial_le_degreeOf j hmF
  have hadd : d j ≤ (d + Finsupp.single i 1 : Fin 4 →₀ ℕ) j := by
    rw [Finsupp.add_apply]; exact Nat.le_add_right _ _
  exact hadd.trans hle

private lemma exists_poly_eval_ne_zero [Infinite K] {p : Polynomial K} (hp : p ≠ 0) :
    ∃ t : K, p.eval t ≠ 0 := by
  by_contra h; push Not at h
  exact hp (Polynomial.funext fun t ↦ by rw [h t, Polynomial.eval_zero])

private lemma degreeOf_X_le (m i : Fin 4) : (X i : MvPolynomial (Fin 4) K).degreeOf m ≤ 1 := by
  rw [degreeOf_X]; split_ifs <;> omega

private lemma mv_eq_of_eval_eq [Infinite K] {f g : MvPolynomial (Fin 4) K}
    (h : ∀ v : Fin 4 → K, eval v f = eval v g) : f = g := by
  by_contra hne
  obtain ⟨v, hv⟩ := CubeType.exists_eval_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [map_sub, h v, sub_self] at hv; exact hv rfl

private lemma poly_eq_C_add_C_mul_X {p : Polynomial K} (hd : p.natDegree ≤ 1) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
  ext n; rcases n with _ | _ | n
  · simp
  · simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2)]
    simp [Polynomial.coeff_C_mul_X]

/-- **Universal 5-line Kernel-Vanishing Lemma**:
If `quadForm4 x₃ H u = 0` for all `u ∈ ker(linForm4 x₃ F_A)`, then for EVERY pair `p ≠ q`
with `diagTaylor1Vec x₃ F_A p ≠ 0` and `diagTaylor1Vec x₃ F_A q ≠ 0`, we have
`eval (fun _ ↦ x₃) (pderiv p (pderiv q H)) = 0`! -/
theorem quad_coeff_eq_zero_of_ker_vanish {F_A H : MvPolynomial (Fin 4) K}
    (hMA_H : ∀ m : Fin 4, H.degreeOf m ≤ 1) (x₃ : K)
    (hker : ∀ u : Fin 4 → K, linForm4 x₃ F_A u = 0 → quadForm4 x₃ H u = 0)
    {p q : Fin 4} (hpq : p ≠ q)
    (hp : diagTaylor1Vec x₃ F_A p ≠ 0) (hq : diagTaylor1Vec x₃ F_A q ≠ 0) :
    eval (fun _ ↦ x₃) (pderiv p (pderiv q H)) = 0 := by
  let a := diagTaylor1Vec x₃ F_A
  let u : Fin 4 → K := fun m ↦ if m = p then a q else if m = q then -a p else 0
  have hu_ker : linForm4 x₃ F_A u = 0 := by
    rw [linForm4]
    have hsub : ∀ m : Fin 4, m ∉ ({p, q} : Finset (Fin 4)) → a m * u m = 0 := fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [u, hm.1, hm.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset (Fin 4))) (fun m _ hm ↦ hsub m hm)]
    rw [Finset.sum_pair hpq]
    simp [u, hpq, hpq.symm]; ring
  have hQ0 := hker u hu_ker
  rw [quadForm4] at hQ0
  rw [Finset.sum_eq_single ({p, q} : Finset (Fin 4))] at hQ0
  · rw [coeff_diagShift4_pair hMA_H x₃ hpq, Finset.prod_pair hpq] at hQ0
    simp only [u, ↓reduceIte, hpq.symm] at hQ0
    have hprod : a q * -a p ≠ 0 := mul_ne_zero hq (neg_ne_zero.mpr hp)
    exact (mul_eq_zero.mp hQ0).resolve_right hprod
  · intro S hS hSne
    have hS2 : S.card = 2 := (Finset.mem_filter.mp hS).2
    have hex : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
      by_contra hall; push Not at hall
      have hsub : S ⊆ {p, q} := fun r hr ↦ by
        by_cases hrp : r = p
        · simp [hrp]
        · simp [hall r hr hrp]
      have hcard : ({p, q} : Finset (Fin 4)).card = 2 := Finset.card_pair hpq
      exact hSne (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨r, hrS, hrp, hrq⟩ := hex
    have hprod0 : (∏ m ∈ S, u m) = 0 := Finset.prod_eq_zero hrS (by simp [u, hrp, hrq])
    rw [hprod0, mul_zero]
  · intro h
    have hmem : ({p, q} : Finset (Fin 4)) ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hpq⟩
    exact absurd hmem h

/-- **4-Support Branch 2 Closure (`|supp(L_A)| = 4`)**:
If all 4 diagonal-1 polynomials `diagPoly4 (pderiv m F_A)` are nonzero and Branch 1 fails outside a finite
root set of a nonzero polynomial `g : Polynomial K`, then `F_B = C λ * F_A` for a constant `λ : K`! -/
theorem supp4_exactTopProp [CharZero K] {F_A F_B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m : Fin 4, F_A.degreeOf m ≤ 1) (hMA_B : ∀ m : Fin 4, F_B.degreeOf m ≤ 1)
    (hdiagA : ∀ t : K, eval (fun _ ↦ t) F_A = 0) (hdiagB : ∀ t : K, eval (fun _ ↦ t) F_B = 0)
    (hsupp4 : ∀ m : Fin 4, diagPoly4 (pderiv m F_A) ≠ 0)
    (hprop1 : ∀ (t : K) (m₁ m₂ : Fin 4),
      diagTaylor1Vec t F_A m₁ * diagTaylor1Vec t F_B m₂ =
      diagTaylor1Vec t F_A m₂ * diagTaylor1Vec t F_B m₁)
    (hnoB1 : ∀ (x₃ c : K), (∃ m₀, diagTaylor1Vec x₃ F_A m₀ ≠ 0) →
      (∀ m : Fin 4, diagTaylor1Vec x₃ (F_B + C c * F_A) m = 0) →
      ∀ u : Fin 4 → K, linForm4 x₃ F_A u = 0 → quadForm4 x₃ (F_B + C c * F_A) u = 0) :
    ∃ c : K, F_B = C c * F_A := by
  have hprod_ne : (∏ m : Fin 4, diagPoly4 (pderiv m F_A)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hsupp4 m
  have hAne : ∃ (t : K) (m : Fin 4), diagTaylor1Vec t F_A m ≠ 0 := by
    obtain ⟨t, ht⟩ := exists_poly_eval_ne_zero hprod_ne
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at ht
    exact ⟨t, 0, by simpa [eval_diagPoly4, diagTaylor1Vec] using ht 0 (Finset.mem_univ _)⟩
  refine exactTopProp_of_quadTaylor_proportional hMA_A hMA_B hdiagA hdiagB hAne hprop1 ?_
  intro t i j m hij
  -- Prove polynomial identity `diagPoly4 (∂_i ∂_j F_B) * diagPoly4 (∂_m F_A) - diagPoly4 (∂_i ∂_j F_A) * diagPoly4 (∂_m F_B) = 0`:
  set D : Polynomial K :=
    diagPoly4 (pderiv i (pderiv j F_B)) * diagPoly4 (pderiv m F_A) -
    diagPoly4 (pderiv i (pderiv j F_A)) * diagPoly4 (pderiv m F_B)
  have hD0 : D = 0 := by
    by_contra hDne
    have hmul_ne : D * (∏ q : Fin 4, diagPoly4 (pderiv q F_A)) ≠ 0 := mul_ne_zero hDne hprod_ne
    obtain ⟨x₃, hx₃⟩ := exists_poly_eval_ne_zero hmul_ne
    rw [Polynomial.eval_mul, Polynomial.eval_prod] at hx₃
    have hDx : D.eval x₃ ≠ 0 := left_ne_zero_of_mul hx₃
    have hAx : ∀ q : Fin 4, diagTaylor1Vec x₃ F_A q ≠ 0 := fun q ↦ by
      have h := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx₃)) q (Finset.mem_univ _)
      rwa [eval_diagPoly4] at h
    let c : K := -diagTaylor1Vec x₃ F_B m / diagTaylor1Vec x₃ F_A m
    let H : MvPolynomial (Fin 4) K := F_B + C c * F_A
    have hMA_H : ∀ q : Fin 4, H.degreeOf q ≤ 1 := fun q ↦
      (degreeOf_add_le q _ _).trans (max_le (hMA_B q) ((degreeOf_C_mul_le _ _ _).trans (hMA_A q)))
    have hH0 : ∀ q : Fin 4, diagTaylor1Vec x₃ H q = 0 := fun q ↦ by
      simp only [diagTaylor1Vec, H, map_add, pderiv_C_mul', map_mul, eval_C]
      have hp := hprop1 x₃ m q
      have hm := hAx m
      dsimp only [c, diagTaylor1Vec] at hp hm ⊢
      field_simp [hm]; linear_combination hp
    have hq0 := quad_coeff_eq_zero_of_ker_vanish hMA_H x₃ (hnoB1 x₃ c ⟨m, hAx m⟩ hH0) hij (hAx i) (hAx j)
    simp only [H, map_add, pderiv_C_mul', map_mul, eval_C] at hq0
    apply hDx
    simp only [D, Polynomial.eval_sub, Polynomial.eval_mul, eval_diagPoly4]
    have hm := hAx m
    dsimp only [c, diagTaylor1Vec] at hq0 hm
    have hmul : eval (fun _ ↦ x₃) (pderiv m F_A) *
        (eval (fun _ ↦ x₃) (pderiv i (pderiv j F_B)) +
          (-eval (fun _ ↦ x₃) (pderiv m F_B) / eval (fun _ ↦ x₃) (pderiv m F_A)) *
            eval (fun _ ↦ x₃) (pderiv i (pderiv j F_A))) = 0 := by
      rw [hq0, mul_zero]
    field_simp [hm] at hmul
    linear_combination hmul
  have hev := congrArg (Polynomial.eval t) hD0
  simp only [D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, eval_diagPoly4] at hev
  exact sub_eq_zero.mp hev

/-- Helper: any 3-variable multiaffine diagonal-vanishing polynomial `G` (`G.degreeOf q = 0`)
expands uniquely in the 4-element basis `(z₀-z₁), (z₁-z₂), z₂(z₀-z₁), z₀(z₁-z₂)`. -/
private lemma basis4_of_deg0_diag0 [Infinite K] {G : MvPolynomial (Fin 4) K} {q : Fin 4}
    (hMA : ∀ m : Fin 4, G.degreeOf m ≤ 1) (hq0 : G.degreeOf q = 0)
    (hdiag : ∀ t : K, eval (fun _ ↦ t) G = 0) :
    let z0 := q.succAbove 0; let z1 := q.succAbove 1; let z2 := q.succAbove 2
    let c0 := eval (fun _ ↦ 0) (pderiv z0 G)
    let c1 := -eval (fun _ ↦ 0) (pderiv z2 G)
    let c2 := -eval (fun _ ↦ 0) (pderiv z1 (pderiv z2 G))
    let c3 := eval (fun _ ↦ 0) (pderiv z0 (pderiv z1 G))
    G = C c0 * (X z0 - X z1) + C c1 * (X z1 - X z2) +
        C c2 * X z2 * (X z0 - X z1) + C c3 * X z0 * (X z1 - X z2) := by
  intro z0 z1 z2 c0 c1 c2 c3
  have hz01 : z0 ≠ z1 := q.succAbove_right_injective.ne (by decide)
  have hz02 : z0 ≠ z2 := q.succAbove_right_injective.ne (by decide)
  have hz12 : z1 ≠ z2 := q.succAbove_right_injective.ne (by decide)
  have hq_ne : ∀ r : Fin 3, q.succAbove r ≠ q := fun r ↦ Fin.succAbove_ne q r
  let R : MvPolynomial (Fin 4) K :=
    C c0 * (X z0 - X z1) + C c1 * (X z1 - X z2) +
    C c2 * X z2 * (X z0 - X z1) + C c3 * X z0 * (X z1 - X z2)
  let D : MvPolynomial (Fin 4) K := G - R
  have hMA_R : ∀ m : Fin 4, R.degreeOf m ≤ 1 := fun m ↦ by
    dsimp only [R]
    refine (degreeOf_add_le m _ _).trans (max_le ((degreeOf_add_le m _ _).trans (max_le
      ((degreeOf_add_le m _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_sub_le m _ _).trans (max_le (degreeOf_X_le m _) (degreeOf_X_le m _)))
    · refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_sub_le m _ _).trans (max_le (degreeOf_X_le m _) (degreeOf_X_le m _)))
    · rw [mul_assoc]; refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_mul_le m _ _).trans ?_)
      have h1 : (X z2 : MvPolynomial (Fin 4) K).degreeOf m ≤ if m = z2 then 1 else 0 := by
        by_cases h : m = z2 <;> simp [degreeOf_X, h]
      have h2 : (X z0 - X z1 : MvPolynomial (Fin 4) K).degreeOf m ≤ if m = z2 then 0 else 1 := by
        refine (degreeOf_sub_le m _ _).trans (max_le ?_ ?_)
        · rw [degreeOf_X]; by_cases h : m = z2
          · subst h; simp [hz02.symm]
          · split_ifs <;> simp [h]
        · rw [degreeOf_X]; by_cases h : m = z2
          · subst h; simp [hz12.symm]
          · split_ifs <;> simp [h]
      by_cases h : m = z2 <;> simp [h] at h1 h2 ⊢ <;> omega
    · rw [mul_assoc]; refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_mul_le m _ _).trans ?_)
      have h1 : (X z0 : MvPolynomial (Fin 4) K).degreeOf m ≤ if m = z0 then 1 else 0 := by
        by_cases h : m = z0 <;> simp [degreeOf_X, h]
      have h2 : (X z1 - X z2 : MvPolynomial (Fin 4) K).degreeOf m ≤ if m = z0 then 0 else 1 := by
        refine (degreeOf_sub_le m _ _).trans (max_le ?_ ?_)
        · rw [degreeOf_X]; by_cases h : m = z0
          · subst h; simp [hz01]
          · split_ifs <;> simp [h]
        · rw [degreeOf_X]; by_cases h : m = z0
          · subst h; simp [hz02]
          · split_ifs <;> simp [h]
      by_cases h : m = z0 <;> simp [h] at h1 h2 ⊢ <;> omega
  have hR_q0 : R.degreeOf q = 0 := by
    have hxq (r : Fin 3) : (X (q.succAbove r) : MvPolynomial (Fin 4) K).degreeOf q = 0 := by
      rw [degreeOf_X]; simp [(hq_ne r).symm]
    dsimp only [R, z0, z1, z2]
    refine Nat.eq_zero_of_le_zero ((degreeOf_add_le q _ _).trans (max_le ((degreeOf_add_le q _ _).trans (max_le
      ((degreeOf_add_le q _ _).trans (max_le
        ((degreeOf_C_mul_le _ _ _).trans ((degreeOf_sub_le q _ _).trans (by rw [hxq 0, hxq 1]; simp)))
        ((degreeOf_C_mul_le _ _ _).trans ((degreeOf_sub_le q _ _).trans (by rw [hxq 1, hxq 2]; simp)))))
      ((degreeOf_mul_le q _ _).trans (by
        have h1 : (C c2 * X (q.succAbove 2) : MvPolynomial (Fin 4) K).degreeOf q ≤ 0 :=
          (degreeOf_C_mul_le _ _ _).trans (by rw [hxq 2])
        have h2 : (X (q.succAbove 0) - X (q.succAbove 1) : MvPolynomial (Fin 4) K).degreeOf q ≤ 0 :=
          (degreeOf_sub_le q _ _).trans (by rw [hxq 0, hxq 1]; simp)
        omega))))
      ((degreeOf_mul_le q _ _).trans (by
        have h1 : (C c3 * X (q.succAbove 0) : MvPolynomial (Fin 4) K).degreeOf q ≤ 0 :=
          (degreeOf_C_mul_le _ _ _).trans (by rw [hxq 0])
        have h2 : (X (q.succAbove 1) - X (q.succAbove 2) : MvPolynomial (Fin 4) K).degreeOf q ≤ 0 :=
          (degreeOf_sub_le q _ _).trans (by rw [hxq 1, hxq 2]; simp)
        omega))))
  have hMA_D : ∀ m : Fin 4, D.degreeOf m ≤ 1 := fun m ↦
    (degreeOf_sub_le m _ _).trans (max_le (hMA m) (hMA_R m))
  have hD_q0 : D.degreeOf q = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_sub_le q _ _).trans (by rw [hq0, hR_q0]; simp))
  have hD_diag : ∀ t : K, eval (fun _ ↦ t) D = 0 := fun t ↦ by
    simp only [D, R, map_sub, map_add, map_mul, eval_C, eval_X, hdiag t]; ring
  -- Expand `D` as `∑ S, C (D.coeff (sqExp4 S)) * ∏ m ∈ S, X m` and prove every `D.coeff (sqExp4 S) = 0`!
  have hcoeff_q (S : Finset (Fin 4)) (hqS : q ∈ S) : D.coeff (sqExp4 S) = 0 := by
    by_contra hne
    have hle := (monomial_le_degreeOf q (mem_support_iff.mpr hne)).trans hD_q0.le
    simp [sqExp4, hqS] at hle
  -- Compute `diagShift4 0 D = D`:
  have hsh0 : diagShift4 (0 : K) D = D := by
    simp only [diagShift4, map_zero, add_zero]; exact MvPolynomial.aeval_X_left_apply D
  have hcoeff0 : D.coeff (sqExp4 ∅) = 0 := by
    rw [← hsh0, coeff_diagShift4_empty, hD_diag 0]
  have hpR (r : Fin 4) : eval (fun _ ↦ (0 : K)) (pderiv r R) =
      if r = z0 then c0 else if r = z1 then c1 - c0 else if r = z2 then -c1 else 0 := by
    dsimp only [R]
    simp only [map_add, map_sub, map_mul, Derivation.leibniz, pderiv_C, pderiv_X, eval_C, eval_X,
      zero_mul, mul_zero, add_zero, zero_add]
    by_cases h0 : r = z0
    · subst h0; simp [hz01, hz02]
    · by_cases h1 : r = z1
      · subst h1; simp [hz01.symm, hz12]; ring
      · by_cases h2 : r = z2
        · subst h2; simp [hz02.symm, hz12.symm]
        · simp [h0, h1, h2]
  have hcz0 : D.coeff (sqExp4 {z0}) = 0 := by
    rw [← hsh0, coeff_diagShift4_singleton hMA_D 0 z0]
    simp only [diagTaylor1Vec, D, map_sub, hpR z0, ↓reduceIte, c0, sub_self]
  have hcz2 : D.coeff (sqExp4 {z2}) = 0 := by
    rw [← hsh0, coeff_diagShift4_singleton hMA_D 0 z2]
    simp only [diagTaylor1Vec, D, map_sub, hpR z2, hz02.symm, hz12.symm, ↓reduceIte, c1]; ring
  have hcz01 : D.coeff (sqExp4 {z0, z1}) = 0 := by
    rw [← hsh0, coeff_diagShift4_pair hMA_D 0 hz01]
    simp [D, R, Derivation.leibniz, pderiv_C, pderiv_X, hz01, hz01.symm, hz02, hz02.symm, hz12, hz12.symm, c3]
  have hcz12 : D.coeff (sqExp4 {z1, z2}) = 0 := by
    rw [← hsh0, coeff_diagShift4_pair hMA_D 0 hz12]
    simp [D, R, Derivation.leibniz, pderiv_C, pderiv_X, hz01, hz01.symm, hz02, hz02.symm, hz12, hz12.symm, c2]
  -- Now `diagPoly4 D = 0`, whose coefficients of `t^1`, `t^2`, `t^3` kill `{z1}`, `{z0, z2}`, `{z0, z1, z2}`!
  have hpoly0 : diagPoly4 D = 0 := by
    apply Polynomial.funext; intro t; rw [eval_diagPoly4, hD_diag t, Polynomial.eval_zero]
  have hD_diag_eq (t : K) : eval (fun _ ↦ t) D =
      D.coeff (sqExp4 {z1}) * t + D.coeff (sqExp4 {z0, z2}) * t ^ 2 +
      D.coeff (sqExp4 {z0, z1, z2}) * t ^ 3 := by
    conv_lhs => rw [eq_sum_sqExp4_of_multiaffine hMA_D]
    rw [map_sum]
    have hsplit : ∀ S : Finset (Fin 4), q ∉ S →
        S = ∅ ∨ S = {z0} ∨ S = {z1} ∨ S = {z2} ∨
        S = {z0, z1} ∨ S = {z0, z2} ∨ S = {z1, z2} ∨ S = {z0, z1, z2} := by
      intro S hqS
      have hsub : S ⊆ {z0, z1, z2} := fun x hx ↦ by
        have hxq : x ≠ q := fun h ↦ hqS (h ▸ hx)
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hxq
        fin_cases r <;> simp [z0, z1, z2]
      by_cases h0 : z0 ∈ S <;> by_cases h1 : z1 ∈ S <;> by_cases h2 : z2 ∈ S
      · right; right; right; right; right; right; right
        ext x; constructor
        · exact fun hx ↦ hsub hx
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      · right; right; right; right; left
        ext x; constructor
        · intro hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hx h2
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      · right; right; right; right; right; left
        ext x; constructor
        · intro hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hx h1
          · exact Or.inr rfl
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      · right; left
        ext x; constructor
        · intro hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · rfl
          · exact absurd hx h1
          · exact absurd hx h2
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact h0
      · right; right; right; right; right; right; left
        ext x; constructor
        · intro hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd hx h0
          · exact Or.inl rfl
          · exact Or.inr rfl
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      · right; right; left
        ext x; constructor
        · intro hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd hx h0
          · rfl
          · exact absurd hx h2
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact h1
      · right; right; right; left
        ext x; constructor
        · intro hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · exact absurd hx h0
          · exact absurd hx h1
          · rfl
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact h2
      · left; ext x; constructor
        · intro hx; have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact absurd hx h0
          · exact absurd hx h1
          · exact absurd hx h2
        · intro hx; exact absurd hx (Finset.notMem_empty _)
    have hsub3 : ∑ S : Finset (Fin 4), eval (fun _ ↦ t) (C (D.coeff (sqExp4 S)) * ∏ m ∈ S, X m) =
        ∑ S ∈ ({({z1} : Finset (Fin 4)), {z0, z2}, {z0, z1, z2}} : Finset (Finset (Fin 4))),
          eval (fun _ ↦ t) (C (D.coeff (sqExp4 S)) * ∏ m ∈ S, X m) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      by_cases hqS : q ∈ S
      · rw [hcoeff_q S hqS, map_zero, zero_mul, map_zero]
      · rcases hsplit S hqS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hcoeff0, map_zero, zero_mul, map_zero]
        · rw [hcz0, map_zero, zero_mul, map_zero]
        · exact absurd rfl hS.1
        · rw [hcz2, map_zero, zero_mul, map_zero]
        · rw [hcz01, map_zero, zero_mul, map_zero]
        · exact absurd rfl hS.2.1
        · rw [hcz12, map_zero, zero_mul, map_zero]
        · exact absurd rfl hS.2.2
    rw [hsub3]
    have hne1 : ({z1} : Finset (Fin 4)) ≠ {z0, z2} := fun h ↦ by
      have : z0 ∈ ({z1} : Finset (Fin 4)) := h ▸ Finset.mem_insert_self z0 {z2}
      exact hz01 (Finset.mem_singleton.mp this)
    have hne2 : ({z1} : Finset (Fin 4)) ≠ {z0, z1, z2} := fun h ↦ by
      have : z0 ∈ ({z1} : Finset (Fin 4)) := h ▸ Finset.mem_insert_self z0 {z1, z2}
      exact hz01 (Finset.mem_singleton.mp this)
    have hne3 : ({z0, z2} : Finset (Fin 4)) ≠ {z0, z1, z2} := fun h ↦ by
      have : z1 ∈ ({z0, z2} : Finset (Fin 4)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self z1 {z2})
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim hz01.symm hz12
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
    have hcard3 : ({z0, z1, z2} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hz01, hz02]), Finset.card_pair hz12]
    simp only [map_mul, eval_C, map_prod, eval_X, Finset.prod_const, Finset.card_singleton,
      Finset.card_pair hz02, hcard3]
    ring
  have hpoly_eq : Polynomial.C (D.coeff (sqExp4 {z1})) * Polynomial.X +
      Polynomial.C (D.coeff (sqExp4 {z0, z2})) * Polynomial.X ^ 2 +
      Polynomial.C (D.coeff (sqExp4 {z0, z1, z2})) * Polynomial.X ^ 3 = 0 := by
    apply Polynomial.funext; intro t
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_zero, ← hD_diag_eq t, hD_diag t]
  have hcz1 : D.coeff (sqExp4 {z1}) = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpoly_eq
    simpa [Polynomial.coeff_C_mul_X_pow] using h
  have hcz02 : D.coeff (sqExp4 {z0, z2}) = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 2) hpoly_eq
    simpa [Polynomial.coeff_C_mul_X_pow] using h
  have hcz012 : D.coeff (sqExp4 {z0, z1, z2}) = 0 := by
    have h := congrArg (fun p : Polynomial K ↦ p.coeff 3) hpoly_eq
    simpa [Polynomial.coeff_C_mul_X_pow] using h
  have hD0 : D = 0 := by
    rw [eq_sum_sqExp4_of_multiaffine hMA_D]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hqS : q ∈ S
    · rw [hcoeff_q S hqS, map_zero, zero_mul]
    · have hsub : S ⊆ {z0, z1, z2} := fun x hx ↦ by
        have hxq : x ≠ q := fun h ↦ hqS (h ▸ hx)
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hxq
        fin_cases r <;> simp [z0, z1, z2]
      by_cases h0 : z0 ∈ S <;> by_cases h1 : z1 ∈ S <;> by_cases h2 : z2 ∈ S
      · have hS : S = {z0, z1, z2} := by ext x; constructor; exact fun hx ↦ hsub hx; intro hx; simp at hx; rcases hx with rfl|rfl|rfl <;> assumption
        rw [hS, hcz012, map_zero, zero_mul]
      · have hS : S = {z0, z1} := by ext x; constructor; intro hx; have := hsub hx; simp at this ⊢; rcases this with rfl|rfl|rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd hx h2; intro hx; simp at hx; rcases hx with rfl|rfl <;> assumption
        rw [hS, hcz01, map_zero, zero_mul]
      · have hS : S = {z0, z2} := by ext x; constructor; intro hx; have := hsub hx; simp at this ⊢; rcases this with rfl|rfl|rfl; exact Or.inl rfl; exact absurd hx h1; exact Or.inr rfl; intro hx; simp at hx; rcases hx with rfl|rfl <;> assumption
        rw [hS, hcz02, map_zero, zero_mul]
      · have hS : S = {z0} := by ext x; constructor; intro hx; have := hsub hx; simp at this ⊢; rcases this with rfl|rfl|rfl; rfl; exact absurd hx h1; exact absurd hx h2; intro hx; rw [Finset.mem_singleton.mp hx]; exact h0
        rw [hS, hcz0, map_zero, zero_mul]
      · have hS : S = {z1, z2} := by ext x; constructor; intro hx; have := hsub hx; simp at this ⊢; rcases this with rfl|rfl|rfl; exact absurd hx h0; exact Or.inl rfl; exact Or.inr rfl; intro hx; simp at hx; rcases hx with rfl|rfl <;> assumption
        rw [hS, hcz12, map_zero, zero_mul]
      · have hS : S = {z1} := by ext x; constructor; intro hx; have := hsub hx; simp at this ⊢; rcases this with rfl|rfl|rfl; exact absurd hx h0; rfl; exact absurd hx h2; intro hx; rw [Finset.mem_singleton.mp hx]; exact h1
        rw [hS, hcz1, map_zero, zero_mul]
      · have hS : S = {z2} := by ext x; constructor; intro hx; have := hsub hx; simp at this ⊢; rcases this with rfl|rfl|rfl; exact absurd hx h0; exact absurd hx h1; rfl; intro hx; rw [Finset.mem_singleton.mp hx]; exact h2
        rw [hS, hcz2, map_zero, zero_mul]
      · have hS : S = ∅ := by ext x; constructor; intro hx; have := hsub hx; simp at this; rcases this with rfl|rfl|rfl; exact absurd hx h0; exact absurd hx h1; exact absurd hx h2; intro hx; exact absurd hx (Finset.notMem_empty _)
        rw [hS, hcoeff0, map_zero, zero_mul]
  exact sub_eq_zero.mp hD0

/-- Helper: two 4-vectors of degree `≤ 1` polynomials `u, v : Fin 4 → Polynomial K` with `∃ k₀, u k₀ ≠ 0`
and `∀ i j, u i * v j = u j * v i` are EITHER proportional by a constant `λ : K`,
OR share a common constant direction `g : Fin 4 → K` (`u i = C (g i) * p`, `v i = C (g i) * r`)! -/
private lemma linear_poly_vec_proportional {u v : Fin 4 → Polynomial K}
    (hdu : ∀ i, (u i).natDegree ≤ 1) (hdv : ∀ i, (v i).natDegree ≤ 1)
    (hne : ∃ k₀, u k₀ ≠ 0) (hcross : ∀ i j, u i * v j = u j * v i) :
    (∃ lam : K, ∀ i, v i = Polynomial.C lam * u i) ∨
    (∃ (g : Fin 4 → K) (p r : Polynomial K), p.natDegree ≤ 1 ∧ r.natDegree ≤ 1 ∧ p ≠ 0 ∧
      (∀ i, u i = Polynomial.C (g i) * p) ∧ (∀ i, v i = Polynomial.C (g i) * r)) := by
  obtain ⟨k₀, hk₀⟩ := hne
  by_cases hall_prop : ∀ i : Fin 4, ∃ g : K, u i = Polynomial.C g * u k₀
  · right
    choose g hg using hall_prop
    refine ⟨g, u k₀, v k₀, hdu k₀, hdv k₀, hk₀, hg, fun i ↦ ?_⟩
    have hc := hcross k₀ i
    rw [hg i] at hc
    have hmul : u k₀ * (v i - Polynomial.C (g i) * v k₀) = 0 := by linear_combination hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk₀)
  · left
    push Not at hall_prop
    obtain ⟨k₁, hk₁⟩ := hall_prop
    -- `u k₀` and `u k₁` are degree `≤ 1` and NOT proportional by a scalar!
    -- Therefore one of them has `natDegree = 1` and its unique root is NOT a root of the other!
    have hstep (p₁ p₂ w₁ w₂ : Polynomial K) (hp1 : p₁.natDegree = 1) (hp2 : p₂.natDegree ≤ 1)
        (hw1 : w₁.natDegree ≤ 1) (hnot : ∀ c : K, p₂ ≠ Polynomial.C c * p₁)
        (hcr : p₁ * w₂ = p₂ * w₁) : ∃ lam : K, w₁ = Polynomial.C lam * p₁ := by
      -- Write `p₁ = C a + C b * X` with `b ≠ 0`, unique root `r = -a / b`:
      have hb : p₁.coeff 1 ≠ 0 := by
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < p₁.natDegree))
        rwa [Polynomial.leadingCoeff, hp1] at hlc
      have hp1_eq := poly_eq_C_add_C_mul_X hp1.le
      let r : K := -p₁.coeff 0 / p₁.coeff 1
      have hp1_r : p₁.eval r = 0 := by
        rw [hp1_eq]; simp [r]; field_simp [hb]; ring
      have hp2_r : p₂.eval r ≠ 0 := by
        intro hr0
        have hp2_eq := poly_eq_C_add_C_mul_X hp2
        apply hnot (p₂.coeff 1 / p₁.coeff 1)
        have hr0' := hr0; rw [hp2_eq] at hr0'
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hr0'
        have hc0 : p₂.coeff 0 = (p₂.coeff 1 / p₁.coeff 1) * p₁.coeff 0 := by
          dsimp only [r] at hr0'; field_simp [hb] at hr0' ⊢; linear_combination hr0'
        have hc1 : p₂.coeff 1 = (p₂.coeff 1 / p₁.coeff 1) * p₁.coeff 1 := by field_simp [hb]
        calc p₂ = Polynomial.C (p₂.coeff 0) + Polynomial.C (p₂.coeff 1) * Polynomial.X := hp2_eq
          _ = Polynomial.C (p₂.coeff 1 / p₁.coeff 1) *
              (Polynomial.C (p₁.coeff 0) + Polynomial.C (p₁.coeff 1) * Polynomial.X) := by
                rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, ← hc0, ← hc1]
          _ = Polynomial.C (p₂.coeff 1 / p₁.coeff 1) * p₁ := by rw [← hp1_eq]
      have hw1_r : w₁.eval r = 0 := by
        have hev := congrArg (Polynomial.eval r) hcr
        rw [Polynomial.eval_mul, Polynomial.eval_mul, hp1_r, zero_mul] at hev
        exact (mul_eq_zero.mp hev.symm).resolve_left hp2_r
      have hw1_eq := poly_eq_C_add_C_mul_X hw1
      refine ⟨w₁.coeff 1 / p₁.coeff 1, ?_⟩
      have hw1_r' := hw1_r; rw [hw1_eq] at hw1_r'
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hw1_r'
      have hc0 : w₁.coeff 0 = (w₁.coeff 1 / p₁.coeff 1) * p₁.coeff 0 := by
        dsimp only [r] at hw1_r'; field_simp [hb] at hw1_r' ⊢; linear_combination hw1_r'
      have hc1 : w₁.coeff 1 = (w₁.coeff 1 / p₁.coeff 1) * p₁.coeff 1 := by field_simp [hb]
      calc w₁ = Polynomial.C (w₁.coeff 0) + Polynomial.C (w₁.coeff 1) * Polynomial.X := hw1_eq
        _ = Polynomial.C (w₁.coeff 1 / p₁.coeff 1) *
            (Polynomial.C (p₁.coeff 0) + Polynomial.C (p₁.coeff 1) * Polynomial.X) := by
              rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, ← hc0, ← hc1]
        _ = Polynomial.C (w₁.coeff 1 / p₁.coeff 1) * p₁ := by rw [← hp1_eq]
    by_cases hd0 : (u k₀).natDegree = 1
    · obtain ⟨lam, hlam⟩ := hstep (u k₀) (u k₁) (v k₀) (v k₁) hd0 (hdu k₁) (hdv k₀) hk₁ (hcross k₀ k₁)
      refine ⟨lam, fun i ↦ ?_⟩
      have hc := hcross k₀ i
      rw [hlam] at hc
      have hmul : u k₀ * (v i - Polynomial.C lam * u i) = 0 := by linear_combination hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk₀)
    · have hd0_0 : (u k₀).natDegree = 0 := by have := hdu k₀; omega
      have hd1 : (u k₁).natDegree = 1 := by
        have hle := hdu k₁
        by_contra h1
        have hd1_0 : (u k₁).natDegree = 0 := by omega
        have hu0c : u k₀ = Polynomial.C ((u k₀).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0_0
        have hu1c : u k₁ = Polynomial.C ((u k₁).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd1_0
        have hc0ne : (u k₀).coeff 0 ≠ 0 := fun h ↦ hk₀ (by rw [hu0c, h, map_zero])
        have hval : (u k₁).coeff 0 = (u k₁).coeff 0 / (u k₀).coeff 0 * (u k₀).coeff 0 :=
          (div_mul_cancel₀ _ hc0ne).symm
        apply hk₁ ((u k₁).coeff 0 / (u k₀).coeff 0)
        conv_lhs => rw [hu1c, hval]
        rw [map_mul, ← hu0c]
      have hnot0 : ∀ c : K, u k₀ ≠ Polynomial.C c * u k₁ := fun c hc ↦ by
        by_cases hc0 : c = 0
        · exact hk₀ (by rw [hc, hc0, map_zero, zero_mul])
        · have hdeg := congrArg Polynomial.natDegree hc
          rw [hd0_0, Polynomial.natDegree_C_mul hc0, hd1] at hdeg; omega
      have hk1_ne : u k₁ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < (u k₁).natDegree)
      obtain ⟨lam, hlam⟩ := hstep (u k₁) (u k₀) (v k₁) (v k₀) hd1 (hdu k₀) (hdv k₁) hnot0 (hcross k₁ k₀)
      refine ⟨lam, fun i ↦ ?_⟩
      have hc := hcross k₁ i
      rw [hlam] at hc
      have hmul : u k₁ * (v i - Polynomial.C lam * u i) = 0 := by linear_combination hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk1_ne)

/-- **3-Support Branch 2 Classification (`|supp(L_A)| = 3`)**:
If `diagPoly4 (pderiv q F_A) = 0` and all other 3 `diagPoly4 (pderiv m F_A) ≠ 0`, and Branch 1 fails,
then EITHER `F_B = C λ * F_A` OR **Branch 2c** (`F_A = G * (α + β X q)`, `F_B = G * (γ + δ X q)`)! -/
theorem supp3_normalForm [CharZero K] {F_A F_B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m : Fin 4, F_A.degreeOf m ≤ 1) (hMA_B : ∀ m : Fin 4, F_B.degreeOf m ≤ 1)
    (hdiagA : ∀ t : K, eval (fun _ ↦ t) F_A = 0) (hdiagB : ∀ t : K, eval (fun _ ↦ t) F_B = 0)
    {q : Fin 4} (hqA : diagPoly4 (pderiv q F_A) = 0)
    (hotherA : ∀ m : Fin 4, m ≠ q → diagPoly4 (pderiv m F_A) ≠ 0)
    (hprop1 : ∀ (t : K) (m₁ m₂ : Fin 4),
      diagTaylor1Vec t F_A m₁ * diagTaylor1Vec t F_B m₂ =
      diagTaylor1Vec t F_A m₂ * diagTaylor1Vec t F_B m₁)
    (hnoB1 : ∀ (x₃ c : K), (∃ m₀, diagTaylor1Vec x₃ F_A m₀ ≠ 0) →
      (∀ m : Fin 4, diagTaylor1Vec x₃ (F_B + C c * F_A) m = 0) →
      ∀ u : Fin 4 → K, linForm4 x₃ F_A u = 0 → quadForm4 x₃ (F_B + C c * F_A) u = 0) :
    (∃ c : K, F_B = C c * F_A) ∨
    (∃ (G : MvPolynomial (Fin 4) K) (α β γ δ : K),
      G.degreeOf q = 0 ∧ (∀ m : Fin 4, G.degreeOf m ≤ 1) ∧ (∀ t : K, eval (fun _ ↦ t) G = 0) ∧
      G ≠ 0 ∧ F_A = G * (C α + C β * X q) ∧ F_B = G * (C γ + C δ * X q)) := by
  set z0 := q.succAbove 0; set z1 := q.succAbove 1; set z2 := q.succAbove 2
  have hq0 : z0 ≠ q := Fin.succAbove_ne q 0
  have hq1 : z1 ≠ q := Fin.succAbove_ne q 1
  have hq2 : z2 ≠ q := Fin.succAbove_ne q 2
  have hz01 : z0 ≠ z1 := q.succAbove_right_injective.ne (by decide)
  have hz02 : z0 ≠ z2 := q.succAbove_right_injective.ne (by decide)
  have hz12 : z1 ≠ z2 := q.succAbove_right_injective.ne (by decide)
  -- First deduce `diagPoly4 (pderiv q F_B) = 0`:
  have hqB : diagPoly4 (pderiv q F_B) = 0 := by
    have hmul : diagPoly4 (pderiv z0 F_A) * diagPoly4 (pderiv q F_B) = 0 := by
      apply Polynomial.funext; intro t
      rw [Polynomial.eval_mul, eval_diagPoly4, eval_diagPoly4, Polynomial.eval_zero]
      have h := hprop1 t z0 q
      have hqAt : diagTaylor1Vec t F_A q = 0 := by
        have := congrArg (Polynomial.eval t) hqA; simpa [eval_diagPoly4, diagTaylor1Vec] using this
      rw [hqAt, zero_mul] at h; exact h
    exact (mul_eq_zero.mp hmul).resolve_left (hotherA z0 hq0)
  -- Decompose `F = F0 + X q * F1` where `F0 = aeval (update X q 0) F`, `F1 = pderiv q F`:
  let split0 (F : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K := aeval (Function.update X q 0) F
  let split1 (F : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K := pderiv q F
  have hsplit_eq (F : MvPolynomial (Fin 4) K) (hMA : ∀ m, F.degreeOf m ≤ 1) :
      F = split0 F + X q * split1 F := by
    apply mv_eq_of_eval_eq; intro v
    simp only [map_add, map_mul, eval_X, split0, split1, eval_aeval_eq]
    have hup : (fun m ↦ eval v (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) q 0 m)) =
        Function.update v q 0 := funext fun m ↦ by by_cases h : m = q <;> simp [h]
    rw [hup]
    have h1 := eval_update_of_degreeOf_le_one (hMA q) v (v q)
    rw [Function.update_eq_self] at h1; linear_combination h1
  have hsplit_props (F : MvPolynomial (Fin 4) K) (hMA : ∀ m, F.degreeOf m ≤ 1)
      (hdiag : ∀ t, eval (fun _ ↦ t) F = 0) (hqF : diagPoly4 (pderiv q F) = 0) :
      (split0 F).degreeOf q = 0 ∧ (split1 F).degreeOf q = 0 ∧
      (∀ m, (split0 F).degreeOf m ≤ 1) ∧ (∀ m, (split1 F).degreeOf m ≤ 1) ∧
      (∀ t, eval (fun _ ↦ t) (split0 F) = 0) ∧ (∀ t, eval (fun _ ↦ t) (split1 F) = 0) := by
    have h1q : (split1 F).degreeOf q = 0 := degreeOf_pderiv_self_zero (hMA q)
    have h1MA : ∀ m, (split1 F).degreeOf m ≤ 1 := fun m ↦ (degreeOf_pderiv_le' q m F).trans (hMA m)
    have h1d : ∀ t, eval (fun _ ↦ t) (split1 F) = 0 := fun t ↦ by
      have := congrArg (Polynomial.eval t) hqF; simpa [eval_diagPoly4, split1] using this
    have h0q : (split0 F).degreeOf q = 0 := by
      dsimp only [split0]; rw [eq_sum_sqExp4_of_multiaffine hMA, map_sum]
      refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le q _ _).trans (Finset.sup_le fun S _ ↦ ?_))
      rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_prod]
      refine (degreeOf_C_mul_le _ _ _).trans ?_
      by_cases hqS : q ∈ S
      · rw [Finset.prod_eq_zero hqS (by simp)]; simp
      · refine (degreeOf_prod_le q S _).trans (le_of_eq (Finset.sum_eq_zero fun m hm ↦ ?_))
        have hmq : m ≠ q := fun h ↦ hqS (h ▸ hm)
        simp [hmq, degreeOf_X, hmq.symm]
    have h0MA : ∀ m, (split0 F).degreeOf m ≤ 1 := fun m ↦ by
      dsimp only [split0]; rw [eq_sum_sqExp4_of_multiaffine hMA, map_sum]
      refine (degreeOf_sum_le m _ _).trans (Finset.sup_le fun S _ ↦ ?_)
      rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_prod]
      refine (degreeOf_C_mul_le _ _ _).trans ?_
      by_cases hqS : q ∈ S
      · rw [Finset.prod_eq_zero hqS (by simp)]; simp
      · refine (degreeOf_prod_le m S _).trans ?_
        calc ∑ i ∈ S, (aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) q 0) (X i)).degreeOf m
            ≤ ∑ i ∈ S, (if i = m then 1 else 0) := Finset.sum_le_sum fun i hi ↦ by
              have hiq : i ≠ q := fun h ↦ hqS (h ▸ hi)
              simp only [aeval_X, Function.update_of_ne hiq, degreeOf_X]
              by_cases him : i = m
              · subst him; simp
              · simp [him, Ne.symm him]
          _ ≤ 1 := by by_cases hm : m ∈ S <;> simp [Finset.sum_ite_eq', hm]
    have h0d : ∀ t, eval (fun _ ↦ t) (split0 F) = 0 := fun t ↦ by
      have hev := congrArg (eval (fun _ ↦ t)) (hsplit_eq F hMA)
      simp only [map_add, map_mul, eval_X, hdiag t, h1d t, mul_zero, add_zero] at hev
      exact hev.symm
    exact ⟨h0q, h1q, h0MA, h1MA, h0d, h1d⟩
  obtain ⟨hA0q, hA1q, hA0MA, hA1MA, hA0d, hA1d⟩ := hsplit_props F_A hMA_A hdiagA hqA
  obtain ⟨hB0q, hB1q, hB0MA, hB1MA, hB0d, hB1d⟩ := hsplit_props F_B hMA_B hdiagB hqB
  -- Basis coordinates `(a0..a3, a0'..a3')` for `F_A` and `(b0..b3, b0'..b3')` for `F_B`:
  let basisPoly : Fin 4 → MvPolynomial (Fin 4) K :=
    ![X z0 - X z1, X z1 - X z2, X z2 * (X z0 - X z1), X z0 * (X z1 - X z2)]
  let coordOf (G : MvPolynomial (Fin 4) K) : Fin 4 → K :=
    ![eval (fun _ ↦ 0) (pderiv z0 G), -eval (fun _ ↦ 0) (pderiv z2 G),
      -eval (fun _ ↦ 0) (pderiv z1 (pderiv z2 G)), eval (fun _ ↦ 0) (pderiv z0 (pderiv z1 G))]
  let u : Fin 4 → Polynomial K := fun k ↦
    Polynomial.C (coordOf (split0 F_A) k) + Polynomial.C (coordOf (split1 F_A) k) * Polynomial.X
  let v : Fin 4 → Polynomial K := fun k ↦
    Polynomial.C (coordOf (split0 F_B) k) + Polynomial.C (coordOf (split1 F_B) k) * Polynomial.X
  have hFA_exp : F_A = ∑ k : Fin 4, (C (coordOf (split0 F_A) k) + C (coordOf (split1 F_A) k) * X q) * basisPoly k := by
    have h0 := basis4_of_deg0_diag0 hA0MA hA0q hA0d
    have h1 := basis4_of_deg0_diag0 hA1MA hA1q hA1d
    conv_lhs => rw [hsplit_eq F_A hMA_A, h0, h1]
    simp [Fin.sum_univ_four, basisPoly, coordOf]; ring
  have hFB_exp : F_B = ∑ k : Fin 4, (C (coordOf (split0 F_B) k) + C (coordOf (split1 F_B) k) * X q) * basisPoly k := by
    have h0 := basis4_of_deg0_diag0 hB0MA hB0q hB0d
    have h1 := basis4_of_deg0_diag0 hB1MA hB1q hB1d
    conv_lhs => rw [hsplit_eq F_B hMA_B, h0, h1]
    simp [Fin.sum_univ_four, basisPoly, coordOf]; ring
  -- Compute diagonal 1st and 2nd derivatives of any `∑ k, (C a_k + C a'_k * X q) * basisPoly k`:
  have hder_eval (c0 c1 : Fin 4 → K) (t : K) :
      let F := ∑ k : Fin 4, (C (c0 k) + C (c1 k) * X q) * basisPoly k
      let w : Fin 4 → Polynomial K := fun k ↦ Polynomial.C (c0 k) + Polynomial.C (c1 k) * Polynomial.X
      eval (fun _ ↦ t) (pderiv z0 (pderiv z1 F)) = (w 3).eval t ∧
      eval (fun _ ↦ t) (pderiv z1 (pderiv z2 F)) = -(w 2).eval t ∧
      diagTaylor1Vec t F z0 = (w 0).eval t + t * (w 2).eval t ∧
      diagTaylor1Vec t F z2 = -((w 1).eval t + t * (w 3).eval t) := by
    dsimp only [diagTaylor1Vec]
    simp only [Fin.sum_univ_four, basisPoly, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Derivation.leibniz, pderiv_C, pderiv_X, hz01, hz01.symm, hz02, hz02.symm, hz12, hz12.symm, hq0, hq0.symm, hq1, hq1.symm, hq2, hq2.symm] <;>
      ring
  -- Prove `∀ i j, u i * v j = u j * v i` using Zariski density outside roots of `∏_{m≠q} diagPoly4 (∂_m F_A)`:
  have hprod_ne : diagPoly4 (pderiv z0 F_A) * diagPoly4 (pderiv z1 F_A) * diagPoly4 (pderiv z2 F_A) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hotherA z0 hq0) (hotherA z1 hq1)) (hotherA z2 hq2)
  have hcross_uv : ∀ i j : Fin 4, u i * v j = u j * v i := fun i j ↦ by
    apply sub_eq_zero.mp; by_contra hne
    obtain ⟨x₃, hx₃⟩ := exists_poly_eval_ne_zero (mul_ne_zero hne hprod_ne)
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul] at hx₃
    have hDne : (u i * v j - u j * v i).eval x₃ ≠ 0 := left_ne_zero_of_mul hx₃
    have hpr := right_ne_zero_of_mul hx₃
    have ha0 : diagTaylor1Vec x₃ F_A z0 ≠ 0 := by
      have h := left_ne_zero_of_mul (left_ne_zero_of_mul hpr); rwa [eval_diagPoly4] at h
    have ha1 : diagTaylor1Vec x₃ F_A z1 ≠ 0 := by
      have h := right_ne_zero_of_mul (left_ne_zero_of_mul hpr); rwa [eval_diagPoly4] at h
    have ha2 : diagTaylor1Vec x₃ F_A z2 ≠ 0 := by
      have h := right_ne_zero_of_mul hpr; rwa [eval_diagPoly4] at h
    let c : K := -diagTaylor1Vec x₃ F_B z0 / diagTaylor1Vec x₃ F_A z0
    let H : MvPolynomial (Fin 4) K := F_B + C c * F_A
    have hMA_H : ∀ m : Fin 4, H.degreeOf m ≤ 1 := fun m ↦
      (degreeOf_add_le m _ _).trans (max_le (hMA_B m) ((degreeOf_C_mul_le _ _ _).trans (hMA_A m)))
    have hH0 : ∀ m : Fin 4, diagTaylor1Vec x₃ H m = 0 := fun m ↦ by
      simp only [diagTaylor1Vec, H, map_add, pderiv_C_mul', map_mul, eval_C]
      have hp := hprop1 x₃ z0 m
      dsimp only [c, diagTaylor1Vec] at hp ha0 ⊢
      field_simp [ha0]; linear_combination hp
    have h01 := quad_coeff_eq_zero_of_ker_vanish hMA_H x₃ (hnoB1 x₃ c ⟨z0, ha0⟩ hH0) hz01 ha0 ha1
    have h12 := quad_coeff_eq_zero_of_ker_vanish hMA_H x₃ (hnoB1 x₃ c ⟨z0, ha0⟩ hH0) hz12 ha1 ha2
    have hA_ev := hder_eval (coordOf (split0 F_A)) (coordOf (split1 F_A)) x₃
    have hB_ev := hder_eval (coordOf (split0 F_B)) (coordOf (split1 F_B)) x₃
    rw [← hFA_exp] at hA_ev; rw [← hFB_exp] at hB_ev
    have hv3 : (v 3).eval x₃ + c * (u 3).eval x₃ = 0 := by
      simp only [H, map_add, pderiv_C_mul', map_mul, eval_C] at h01
      rw [hB_ev.1, hA_ev.1] at h01; exact h01
    have hv2 : (v 2).eval x₃ + c * (u 2).eval x₃ = 0 := by
      simp only [H, map_add, pderiv_C_mul', map_mul, eval_C] at h12
      rw [hB_ev.2.1, hA_ev.2.1] at h12; linear_combination -h12
    have hv0 : (v 0).eval x₃ + c * (u 0).eval x₃ = 0 := by
      have h0 := hH0 z0
      simp only [diagTaylor1Vec, H, map_add, pderiv_C_mul', map_mul, eval_C] at h0
      change diagTaylor1Vec x₃ F_B z0 + c * diagTaylor1Vec x₃ F_A z0 = 0 at h0
      rw [hB_ev.2.2.1, hA_ev.2.2.1] at h0; linear_combination h0 - x₃ * hv2
    have hv1 : (v 1).eval x₃ + c * (u 1).eval x₃ = 0 := by
      have h2 := hH0 z2
      simp only [diagTaylor1Vec, H, map_add, pderiv_C_mul', map_mul, eval_C] at h2
      change diagTaylor1Vec x₃ F_B z2 + c * diagTaylor1Vec x₃ F_A z2 = 0 at h2
      rw [hB_ev.2.2.2, hA_ev.2.2.2] at h2; linear_combination -h2 - x₃ * hv3
    have hall_vc (k : Fin 4) : (v k).eval x₃ = -c * (u k).eval x₃ := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl
      · linear_combination hv0
      · linear_combination hv1
      · linear_combination hv2
      · linear_combination hv3
    apply hDne
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, hall_vc i, hall_vc j]; ring
  have hdu (k : Fin 4) : (u k).natDegree ≤ 1 := by
    dsimp only [u]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hdv (k : Fin 4) : (v k).natDegree ≤ 1 := by
    dsimp only [v]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hu_ne : ∃ k₀ : Fin 4, u k₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hotherA z0 hq0
    apply Polynomial.funext; intro t
    rw [eval_diagPoly4, Polynomial.eval_zero]
    have hA_ev := hder_eval (coordOf (split0 F_A)) (coordOf (split1 F_A)) t
    rw [← hFA_exp] at hA_ev
    change diagTaylor1Vec t F_A z0 = 0
    have h0 := hall 0; have h2 := hall 2; dsimp only [u] at h0 h2
    dsimp only at hA_ev
    rw [hA_ev.2.2.1, h0, h2]; simp
  rcases linear_poly_vec_proportional hdu hdv hu_ne hcross_uv with ⟨lam, hlam⟩ | ⟨g, p, r, hdp, hdr, hpne, hgu, hgv⟩
  · left; refine ⟨lam, ?_⟩
    rw [hFB_exp, hFA_exp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 := congrArg (fun f : Polynomial K ↦ f.coeff 0) (hlam k)
    have hk1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) (hlam k)
    simp [u, v, Polynomial.coeff_C_mul] at hk0 hk1
    rw [hk0, hk1]; simp only [map_mul]; ring
  · right
    let G : MvPolynomial (Fin 4) K := ∑ k : Fin 4, C (g k) * basisPoly k
    refine ⟨G, p.coeff 0, p.coeff 1, r.coeff 0, r.coeff 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `G.degreeOf q = 0`:
      have hxq (idx : Fin 3) : (X (q.succAbove idx) : MvPolynomial (Fin 4) K).degreeOf q = 0 := by
        rw [degreeOf_X]; simp [(Fin.succAbove_ne q idx).symm]
      refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le q _ _).trans (Finset.sup_le fun k _ ↦ ?_))
      refine (degreeOf_C_mul_le _ _ _).trans ?_
      fin_cases k <;> simp only [basisPoly, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three]
      · exact (degreeOf_sub_le q _ _).trans (by rw [hxq 0, hxq 1]; simp)
      · exact (degreeOf_sub_le q _ _).trans (by rw [hxq 1, hxq 2]; simp)
      · refine (degreeOf_mul_le q _ _).trans ?_
        have h1 : (X z2 : MvPolynomial (Fin 4) K).degreeOf q = 0 := hxq 2
        have h2 : (X z0 - X z1 : MvPolynomial (Fin 4) K).degreeOf q ≤ 0 :=
          (degreeOf_sub_le q (X z0) (X z1)).trans (by rw [hxq 0, hxq 1]; simp)
        omega
      · refine (degreeOf_mul_le q _ _).trans ?_
        have h1 : (X z0 : MvPolynomial (Fin 4) K).degreeOf q = 0 := hxq 0
        have h2 : (X z1 - X z2 : MvPolynomial (Fin 4) K).degreeOf q ≤ 0 :=
          (degreeOf_sub_le q (X z1) (X z2)).trans (by rw [hxq 1, hxq 2]; simp)
        omega
    · -- `∀ m, G.degreeOf m ≤ 1`:
      intro m
      refine (degreeOf_sum_le m _ _).trans (Finset.sup_le fun k _ ↦ (degreeOf_C_mul_le _ _ _).trans ?_)
      fin_cases k <;> simp only [basisPoly, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three]
      · exact (degreeOf_sub_le m _ _).trans (max_le (degreeOf_X_le m _) (degreeOf_X_le m _))
      · exact (degreeOf_sub_le m _ _).trans (max_le (degreeOf_X_le m _) (degreeOf_X_le m _))
      · refine (degreeOf_mul_le m _ _).trans ?_
        have h1 : (X z2 : MvPolynomial (Fin 4) K).degreeOf m ≤ if m = z2 then 1 else 0 := by
          by_cases h : m = z2 <;> simp [degreeOf_X, h]
        have h2 : (X z0 - X z1 : MvPolynomial (Fin 4) K).degreeOf m ≤ if m = z2 then 0 else 1 := by
          refine (degreeOf_sub_le m _ _).trans (max_le ?_ ?_)
          · by_cases h : m = z2
            · subst h; simp [degreeOf_X, hz02.symm]
            · simp [h, degreeOf_X_le]
          · by_cases h : m = z2
            · subst h; simp [degreeOf_X, hz12.symm]
            · simp [h, degreeOf_X_le]
        by_cases h : m = z2 <;> simp [h] at h1 h2 ⊢ <;> omega
      · refine (degreeOf_mul_le m _ _).trans ?_
        have h1 : (X z0 : MvPolynomial (Fin 4) K).degreeOf m ≤ if m = z0 then 1 else 0 := by
          by_cases h : m = z0 <;> simp [degreeOf_X, h]
        have h2 : (X z1 - X z2 : MvPolynomial (Fin 4) K).degreeOf m ≤ if m = z0 then 0 else 1 := by
          refine (degreeOf_sub_le m _ _).trans (max_le ?_ ?_)
          · by_cases h : m = z0
            · subst h; simp [degreeOf_X, hz01]
            · simp [h, degreeOf_X_le]
          · by_cases h : m = z0
            · subst h; simp [degreeOf_X, hz02]
            · simp [h, degreeOf_X_le]
        by_cases h : m = z0 <;> simp [h] at h1 h2 ⊢ <;> omega
    · intro t
      simp [G, Fin.sum_univ_four, basisPoly]
    · -- `G ≠ 0`:
      intro hG0
      obtain ⟨k₀, hk₀⟩ := hu_ne
      apply hk₀
      have hgk : g k₀ = 0 := by
        have hpG := hder_eval g (fun _ ↦ 0) 0
        have hGeq : (∑ k : Fin 4, (C (g k) + C (0 : K) * X q) * basisPoly k) = G := by
          refine Finset.sum_congr rfl fun k _ ↦ by simp
        rw [hGeq, hG0] at hpG
        simp only [map_zero, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_neg, zero_mul, mul_zero, add_zero, zero_add, diagTaylor1Vec] at hpG
        fin_cases k₀
        · exact hpG.2.2.1.symm
        · exact neg_eq_zero.mp hpG.2.2.2.symm
        · exact neg_eq_zero.mp hpG.2.1.symm
        · exact hpG.1.symm
      rw [hgu k₀, hgk, map_zero, zero_mul]
    · -- `F_A = G * (C (p.coeff 0) + C (p.coeff 1) * X q)`:
      rw [hFA_exp]; dsimp only [G]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk0 := congrArg (fun f : Polynomial K ↦ f.coeff 0) (hgu k)
      have hk1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) (hgu k)
      simp [u, Polynomial.coeff_C_mul] at hk0 hk1
      rw [hk0, hk1]; simp only [map_mul]; ring
    · -- `F_B = G * (C (r.coeff 0) + C (r.coeff 1) * X q)`:
      rw [hFB_exp]; dsimp only [G]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk0 := congrArg (fun f : Polynomial K ↦ f.coeff 0) (hgv k)
      have hk1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) (hgv k)
      simp [v, Polynomial.coeff_C_mul] at hk0 hk1
      rw [hk0, hk1]; simp only [map_mul]; ring

/-- Helper for 2-support (`supp ⊆ {i₀, i₁}`, complement `{q₁, q₂}`):
Any multiaffine diagonal-vanishing `F` with `diagPoly4 (pderiv q₁ F) = 0` and `diagPoly4 (pderiv q₂ F) = 0`
satisfies `F|_{y_{i₁} = y_{i₀}} = β * (y_{i₀} - y_{q₁}) * (y_{i₀} - y_{q₂})` for the constant
`β = eval (fun _ ↦ 0) (pderiv q₁ (pderiv q₂ F))`! -/
theorem supp2_restr_eq_beta [Infinite K] {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) (hdiag : ∀ t : K, eval (fun _ ↦ t) F = 0)
    {i₀ i₁ q₁ q₂ : Fin 4}
    (hi01 : i₀ ≠ i₁) (hi0q1 : i₀ ≠ q₁) (hi0q2 : i₀ ≠ q₂)
    (hi1q1 : i₁ ≠ q₁) (hi1q2 : i₁ ≠ q₂) (hq12 : q₁ ≠ q₂)
    (hq1 : diagPoly4 (pderiv q₁ F) = 0) (hq2 : diagPoly4 (pderiv q₂ F) = 0) :
    let β : K := eval (fun _ ↦ 0) (pderiv q₁ (pderiv q₂ F))
    (∀ t : K, eval (fun _ ↦ t) (pderiv q₁ (pderiv q₂ F)) = β) ∧
    (∀ y : Fin 4 → K, y i₁ = y i₀ →
      eval y F = β * (y i₀ - y q₁) * (y i₀ - y q₂)) := by
  intro β
  -- Write `R := aeval (Function.update X i₁ (X i₀)) F`:
  let sub : Fin 4 → MvPolynomial (Fin 4) K := Function.update X i₁ (X i₀)
  let R : MvPolynomial (Fin 4) K := aeval sub F
  -- Every `m : Fin 4` is in `{i₀, i₁, q₁, q₂}`!
  have hcov : ∀ m : Fin 4, m = i₀ ∨ m = i₁ ∨ m = q₁ ∨ m = q₂ := by
    intro m
    by_contra h; push Not at h
    have hcard : ({i₀, i₁, q₁, q₂} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hi01, hi0q1, hi0q2]),
          Finset.card_insert_of_notMem (by simp [hi1q1, hi1q2]),
          Finset.card_pair hq12]
    have hsub : ({i₀, i₁, q₁, q₂} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hcard])
    have hm : m ∈ ({i₀, i₁, q₁, q₂} : Finset (Fin 4)) := by rw [hsub]; exact Finset.mem_univ m
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp at h
  -- Express `R` explicitly as `R0(X i₀) + R1(X i₀)*(X q₁ - X i₀) + R2(X i₀)*(X q₂ - X i₀) + R12(X i₀)*(X q₁ - X i₀)*(X q₂ - X i₀)`
  -- by evaluating `F` at `(y i₀, y i₀, y q₁, y q₂)`!
  have hF_eval_y (y : Fin 4 → K) (hy : y i₁ = y i₀) : eval y F = eval y R := by
    rw [eval_aeval_eq]; congr 2; funext m
    by_cases hm : m = i₁
    · subst hm; simp [sub, hy]
    · simp [sub, hm]
  -- Expand `F` in `q₁` and `q₂` directly using `eval_update_of_degreeOf_le_one`:
  have hF_q12 (s a b : K) :
      let y0 : Fin 4 → K := fun m ↦ if m = q₁ then s + a else if m = q₂ then s + b else s
      eval y0 F = eval (fun _ ↦ s) F +
        a * eval (fun _ ↦ s) (pderiv q₁ F) +
        b * eval (fun _ ↦ s) (pderiv q₂ F) +
        a * b * eval (fun _ ↦ s) (pderiv q₁ (pderiv q₂ F)) := by
    intro y0
    let y1 : Fin 4 → K := Function.update y0 q₁ s
    have hy0_eq : y0 = Function.update y1 q₁ (s + a) := by
      funext m; by_cases h : m = q₁ <;> simp [y0, y1, h]
    have hstep1 := eval_update_of_degreeOf_le_one (hMA q₁) y1 (s + a)
    have hstep1' := eval_update_of_degreeOf_le_one (hMA q₁) y1 s
    have hupd1 : Function.update y1 q₁ s = y1 := by simp [y1]
    rw [hupd1] at hstep1'
    have hdiff1 : eval y0 F - eval y1 F = a * eval y1 (pderiv q₁ F) := by
      rw [hy0_eq]; linear_combination hstep1 - hstep1'
    have hy1_eq : y1 = Function.update (fun _ ↦ s) q₂ (s + b) := by
      funext m; by_cases h1 : m = q₁
      · subst h1; simp [y1, hq12]
      · by_cases h2 : m = q₂
        · subst h2; simp [y1, y0, h1]
        · simp [y1, y0, h1, h2]
    have hstep2 := eval_update_of_degreeOf_le_one (hMA q₂) (fun _ ↦ s) (s + b)
    have hstep2' := eval_update_of_degreeOf_le_one (hMA q₂) (fun _ ↦ s) s
    rw [Function.update_eq_self] at hstep2'
    have hdiff2 : eval y1 F - eval (fun _ ↦ s) F = b * eval (fun _ ↦ s) (pderiv q₂ F) := by
      rw [hy1_eq]; linear_combination hstep2 - hstep2'
    have hMA_q1 : (pderiv q₁ F).degreeOf q₂ ≤ 1 := (degreeOf_pderiv_le' q₁ q₂ F).trans (hMA q₂)
    have hstep3 := eval_update_of_degreeOf_le_one hMA_q1 (fun _ ↦ s) (s + b)
    have hstep3' := eval_update_of_degreeOf_le_one hMA_q1 (fun _ ↦ s) s
    rw [Function.update_eq_self] at hstep3'
    have hdiff3 : eval y1 (pderiv q₁ F) - eval (fun _ ↦ s) (pderiv q₁ F) =
        b * eval (fun _ ↦ s) (pderiv q₂ (pderiv q₁ F)) := by
      rw [hy1_eq]; linear_combination hstep3 - hstep3'
    rw [pderiv_comm_b2 q₂ q₁] at hdiff3
    linear_combination hdiff1 + hdiff2 + a * hdiff3
  -- Notice `pderiv q₁ (pderiv q₂ F)` has degree `≤ 1` in `i₀, i₁` and `0` in `q₁, q₂`,
  -- AND `eval (y0(s, 1, 1)) F = eval (fun _ ↦ s) (pderiv q₁ (pderiv q₂ F))`!
  -- Wait: for fixed `a = 1 - s`, `b = 1 - s` (`y0 = (s, s, 1, 1)`), `eval y0 F` has degree `≤ 2` in `s`,
  -- while `a * b = (1 - s)^2` ALREADY has degree 2 in `s`!
  have hq1_ev (s : K) : eval (fun _ ↦ s) (pderiv q₁ F) = 0 := by
    have := congrArg (Polynomial.eval s) hq1; simpa [eval_diagPoly4] using this
  have hq2_ev (s : K) : eval (fun _ ↦ s) (pderiv q₂ F) = 0 := by
    have := congrArg (Polynomial.eval s) hq2; simpa [eval_diagPoly4] using this
  have hF_simp (s a b : K) :
      eval (fun m ↦ if m = q₁ then s + a else if m = q₂ then s + b else s) F =
        a * b * eval (fun _ ↦ s) (pderiv q₁ (pderiv q₂ F)) := by
    rw [hF_q12 s a b, hdiag s, hq1_ev s, hq2_ev s]; ring
  -- Evaluate at `a = -s, b = -s` (so `y0` sets `q₁ = 0, q₂ = 0, i₀ = s, i₁ = s`!):
  let p_s : Polynomial K := aeval (fun m : Fin 4 ↦ if m = q₁ ∨ m = q₂ then (0 : Polynomial K) else Polynomial.X) F
  have hp_deg : p_s.natDegree ≤ 2 := by
    rw [show p_s = aeval (fun m : Fin 4 ↦ if m = q₁ ∨ m = q₂ then (0 : Polynomial K) else Polynomial.X) F from rfl,
      eq_sum_sqExp4_of_multiaffine hMA, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun S _ ↦ ?_)
    dsimp only [Function.comp]
    rw [map_mul, aeval_C, Polynomial.algebraMap_eq, map_prod]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    by_cases hqS : q₁ ∈ S ∨ q₂ ∈ S
    · rcases hqS with h1 | h2
      · rw [Finset.prod_eq_zero h1 (by simp)]; simp
      · rw [Finset.prod_eq_zero h2 (by simp)]; simp
    · push Not at hqS
      have hsub : S ⊆ {i₀, i₁} := fun m hm ↦ by
        rcases hcov m with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hm hqS.1
        · exact absurd hm hqS.2
      have hcard : S.card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have hprod_eq : (∏ m ∈ S, aeval (fun m : Fin 4 ↦ if m = q₁ ∨ m = q₂ then (0 : Polynomial K) else Polynomial.X)
            (X m : MvPolynomial (Fin 4) K)) =
          Polynomial.X ^ S.card := by
        calc _ = ∏ _m ∈ S, (Polynomial.X : Polynomial K) :=
                Finset.prod_congr rfl fun m hm ↦ by
                  have h1 : m ≠ q₁ := fun h ↦ hqS.1 (h ▸ hm)
                  have h2 : m ≠ q₂ := fun h ↦ hqS.2 (h ▸ hm)
                  simp only [aeval_X, h1, h2, or_self, ↓reduceIte]
          _ = Polynomial.X ^ S.card := by simp
      rw [hprod_eq, Polynomial.natDegree_X_pow]; exact hcard
  have hp_eq : p_s = Polynomial.X ^ 2 * diagPoly4 (pderiv q₁ (pderiv q₂ F)) := by
    apply Polynomial.funext; intro s
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, eval_diagPoly4]
    have hev : p_s.eval s = eval (fun m ↦ if m = q₁ then s + -s else if m = q₂ then s + -s else s) F := by
      dsimp only [p_s]
      have haux : ∀ (G : MvPolynomial (Fin 4) K),
          (aeval (fun m : Fin 4 ↦ if m = q₁ ∨ m = q₂ then (0 : Polynomial K) else Polynomial.X) G).eval s =
            eval (fun m ↦ if m = q₁ ∨ m = q₂ then 0 else s) G := fun G ↦ by
        induction G using MvPolynomial.induction_on with
        | C a => simp [Polynomial.algebraMap_eq]
        | add f g hf hg => simp [hf, hg]
        | mul_X f m hf => by_cases hm : m = q₁ ∨ m = q₂ <;> simp [hf, hm]
      rw [haux]; congr 2; funext m; by_cases h1 : m = q₁ <;> by_cases h2 : m = q₂ <;> simp [h1, h2]
    rw [hev, hF_simp s (-s) (-s)]; ring
  have hbeta_const : diagPoly4 (pderiv q₁ (pderiv q₂ F)) = Polynomial.C β := by
    have hdeg0 : (diagPoly4 (pderiv q₁ (pderiv q₂ F))).natDegree = 0 := by
      by_cases h0 : diagPoly4 (pderiv q₁ (pderiv q₂ F)) = 0
      · rw [h0]; simp
      · have hd := congrArg Polynomial.natDegree hp_eq
        rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) h0, Polynomial.natDegree_X_pow] at hd
        omega
    have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hev0 := congrArg (Polynomial.eval 0) hc
    rw [eval_diagPoly4, Polynomial.eval_C] at hev0
    rw [hc, ← hev0]
  refine ⟨fun t ↦ by have := congrArg (Polynomial.eval t) hbeta_const; simpa [eval_diagPoly4] using this, fun y hy ↦ ?_⟩
  have hyeq : y = fun m ↦ if m = q₁ then y i₀ + (y q₁ - y i₀) else if m = q₂ then y i₀ + (y q₂ - y i₀) else y i₀ := by
    funext m; rcases hcov m with rfl | rfl | rfl | rfl
    · simp [hi0q1, hi0q2]
    · simp [hi1q1, hi1q2, hy]
    · simp
    · simp [hq12.symm]
  conv_lhs => rw [hyeq]
  rw [hF_simp (y i₀) (y q₁ - y i₀) (y q₂ - y i₀)]
  have hbt := congrArg (Polynomial.eval (y i₀)) hbeta_const
  simp only [eval_diagPoly4, Polynomial.eval_C] at hbt
  rw [hbt]; ring

/-- Helper: if multiaffine `F` vanishes whenever `y i₁ = y i₀`, then `F = (X i₀ - X i₁) * G`
with `G.degreeOf i₀ = 0` and `G.degreeOf i₁ = 0`! -/
theorem eq_sub_mul_of_vanish_eq [Infinite K] {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) {i₀ i₁ : Fin 4} (hi01 : i₀ ≠ i₁)
    (hvan : ∀ y : Fin 4 → K, y i₁ = y i₀ → eval y F = 0) :
    ∃ G : MvPolynomial (Fin 4) K, G.degreeOf i₀ = 0 ∧ G.degreeOf i₁ = 0 ∧
      (∀ m : Fin 4, G.degreeOf m ≤ 1) ∧ F = (X i₀ - X i₁) * G := by
  let G : MvPolynomial (Fin 4) K := pderiv i₀ F
  have hG_i0 : G.degreeOf i₀ = 0 := degreeOf_pderiv_self_zero (hMA i₀)
  have hG_MA : ∀ m : Fin 4, G.degreeOf m ≤ 1 := fun m ↦ (degreeOf_pderiv_le' i₀ m F).trans (hMA m)
  -- Show `pderiv i₁ G = 0` (so `G.degreeOf i₁ = 0`):
  -- For any `v`, `eval (update v i₀ t) F = (t - v i₁) * eval v G` (since at `t = v i₁`, `eval = 0`!).
  have hF_t (v : Fin 4 → K) : eval v F = (v i₀ - v i₁) * eval v G := by
    have h1 := eval_update_of_degreeOf_le_one (hMA i₀) v (v i₀)
    have h2 := eval_update_of_degreeOf_le_one (hMA i₀) v (v i₁)
    rw [Function.update_eq_self] at h1
    have h0 : eval (Function.update v i₀ (v i₁)) F = 0 := hvan _ (by simp [hi01.symm])
    rw [h0] at h2
    linear_combination h1 - h2
  have hG_i1 : G.degreeOf i₁ = 0 := by
    have hpd1 : pderiv i₁ G = 0 := by
      -- Since `F` is affine in `i₁` and `eval v F = (v i₀ - v i₁) * eval v G`, taking `v i₀ = 0`,
      -- `eval (update v i₀ 0) F = -v i₁ * eval v G`, whose degree in `v i₁` is `≤ 1`, so `pderiv i₁ G = 0`!
      apply mv_eq_of_eval_eq; intro v
      rw [map_zero]
      -- Evaluate `F` at `v` with `i₀ := 0` and `i₁ := 0, 1, 2`!
      have hev (s : K) : eval (Function.update (Function.update v i₀ 0) i₁ s) F =
          -s * (s * eval v (pderiv i₁ G) + eval (Function.update v i₁ 0) G) := by
        rw [hF_t]
        simp only [Function.update_self, Function.update_of_ne hi01, zero_sub]
        congr 1
        rw [Function.update_comm hi01, eval_update_of_deg0 hG_i0]
        exact eval_update_of_degreeOf_le_one (hG_MA i₁) v s
      -- Also `eval (update (update v i₀ 0) i₁ s) F` is affine in `s`, so `F(2) - 2*F(1) + F(0) = 0`!
      let b := Function.update v i₀ 0
      have haff (s : K) : eval (Function.update b i₁ s) F = s * eval b (pderiv i₁ F) + eval (Function.update b i₁ 0) F :=
        eval_update_of_degreeOf_le_one (hMA i₁) b s
      -- Wait: over a general field of char ≠ 2 (or via polynomial in `s`), use `Polynomial K`!
      -- Even simpler: pick `s` as a polynomial variable `Polynomial.X`!
      have hpoly : (Polynomial.C (eval b (pderiv i₁ F)) * Polynomial.X + Polynomial.C (eval (Function.update b i₁ 0) F)) =
          -(Polynomial.X * (Polynomial.X * Polynomial.C (eval v (pderiv i₁ G)) + Polynomial.C (eval (Function.update v i₁ 0) G))) := by
        apply Polynomial.funext; intro s
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
        have hL := haff s; have hR := hev s
        dsimp only [b] at hL; linear_combination -hL + hR
      have hc2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hpoly
      simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc2
      -- Compute coeff 2 of `X * (X * C a + C b)`:
      have hrhs : (Polynomial.X * (Polynomial.X * Polynomial.C (eval v (pderiv i₁ G)) +
          Polynomial.C (eval (Function.update v i₁ 0) G))).coeff 2 = eval v (pderiv i₁ G) := by
        have hrew : Polynomial.X * (Polynomial.X * Polynomial.C (eval v (pderiv i₁ G)) +
            Polynomial.C (eval (Function.update v i₁ 0) G)) =
            Polynomial.C (eval v (pderiv i₁ G)) * Polynomial.X ^ 2 +
            Polynomial.C (eval (Function.update v i₁ 0) G) * Polynomial.X := by ring
        rw [hrew, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]; simp
      rw [hrhs] at hc2; simp at hc2; exact hc2
    -- From `pderiv i₁ G = 0` and `G.degreeOf i₁ ≤ 1`, `G.degreeOf i₁ = 0` (even in arbitrary char!):
    rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
    have hle := (monomial_le_degreeOf i₁ hd).trans (hG_MA i₁)
    by_contra h0
    have hd1 : d i₁ = 1 := by omega
    have hc := congrArg (fun p ↦ p.coeff (d - Finsupp.single i₁ 1)) hpd1
    rw [MvPolynomial.coeff_zero, coeff_pderiv] at hc
    have hadd : d - Finsupp.single i₁ 1 + Finsupp.single i₁ 1 = d := by
      ext m; by_cases hm : m = i₁
      · subst hm; simp [hd1]
      · simp [hm]
    have hsub0 : (d - Finsupp.single i₁ 1 : Fin 4 →₀ ℕ) i₁ = 0 := by simp [hd1]
    rw [hadd, hsub0] at hc; simp at hc
    exact mem_support_iff.mp hd hc
  refine ⟨G, hG_i0, hG_i1, hG_MA, ?_⟩
  apply mv_eq_of_eval_eq; intro v
  simp only [map_mul, map_sub, eval_X]; exact hF_t v

/-- **2-Support Branch 2 Classification (`|supp(L_A)| = 2`)**:
If `supp(diagTaylor1Vec F_A) = {i₀, i₁}` (with complement `{q₁, q₂}`), and Branch 1 fails,
then EITHER:
- Exact Top Prop (`∃ λ, F_B = C λ * F_A`), OR
- **Branch 2a** (`F_A = (X i₀ - X i₁) * G_A`, `F_B = (X i₀ - X i₁) * G_B` with `G_A, G_B` indep of `i₀, i₁`), OR
- **Branch 2b** (`∃ λ c_H, c_H ≠ 0 ∧ eval 0 (∂_{q₁} ∂_{q₂} F_A) ≠ 0 ∧ F_B - C λ * F_A = C c_H * (X i₀ - X i₁) * (X q₁ - X q₂)`). -/
theorem supp2_normalForm [CharZero K] {F_A F_B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m : Fin 4, F_A.degreeOf m ≤ 1) (hMA_B : ∀ m : Fin 4, F_B.degreeOf m ≤ 1)
    (hdiagA : ∀ t : K, eval (fun _ ↦ t) F_A = 0) (hdiagB : ∀ t : K, eval (fun _ ↦ t) F_B = 0)
    {i₀ i₁ q₁ q₂ : Fin 4}
    (hi01 : i₀ ≠ i₁) (hi0q1 : i₀ ≠ q₁) (hi0q2 : i₀ ≠ q₂)
    (hi1q1 : i₁ ≠ q₁) (hi1q2 : i₁ ≠ q₂) (hq12 : q₁ ≠ q₂)
    (hi0A : diagPoly4 (pderiv i₀ F_A) ≠ 0)
    (hq1A : diagPoly4 (pderiv q₁ F_A) = 0) (hq2A : diagPoly4 (pderiv q₂ F_A) = 0)
    (hprop1 : ∀ (t : K) (m₁ m₂ : Fin 4),
      diagTaylor1Vec t F_A m₁ * diagTaylor1Vec t F_B m₂ =
      diagTaylor1Vec t F_A m₂ * diagTaylor1Vec t F_B m₁)
    (hnoB1 : ∀ (x₃ c : K), (∃ m₀, diagTaylor1Vec x₃ F_A m₀ ≠ 0) →
      (∀ m : Fin 4, diagTaylor1Vec x₃ (F_B + C c * F_A) m = 0) →
      ∀ u : Fin 4 → K, linForm4 x₃ F_A u = 0 → quadForm4 x₃ (F_B + C c * F_A) u = 0) :
    (∃ lam : K, F_B = C lam * F_A) ∨
    (∃ G_A G_B : MvPolynomial (Fin 4) K,
      G_A.degreeOf i₀ = 0 ∧ G_A.degreeOf i₁ = 0 ∧ G_B.degreeOf i₀ = 0 ∧ G_B.degreeOf i₁ = 0 ∧
      F_A = (X i₀ - X i₁) * G_A ∧ F_B = (X i₀ - X i₁) * G_B) ∨
    (∃ lam c_H : K, c_H ≠ 0 ∧ eval (fun _ ↦ 0) (pderiv q₁ (pderiv q₂ F_A)) ≠ 0 ∧
      F_B - C lam * F_A = C c_H * (X i₀ - X i₁) * (X q₁ - X q₂)) := by
  -- First deduce `diagPoly4 (pderiv q₁ F_B) = 0` and `diagPoly4 (pderiv q₂ F_B) = 0`:
  have hqB (q : Fin 4) (hqA : diagPoly4 (pderiv q F_A) = 0) : diagPoly4 (pderiv q F_B) = 0 := by
    have hmul : diagPoly4 (pderiv i₀ F_A) * diagPoly4 (pderiv q F_B) = 0 := by
      apply Polynomial.funext; intro t
      rw [Polynomial.eval_mul, eval_diagPoly4, eval_diagPoly4, Polynomial.eval_zero]
      have h := hprop1 t i₀ q
      have hqAt : diagTaylor1Vec t F_A q = 0 := by
        have := congrArg (Polynomial.eval t) hqA; simpa [eval_diagPoly4, diagTaylor1Vec] using this
      rw [hqAt, zero_mul] at h; exact h
    exact (mul_eq_zero.mp hmul).resolve_left hi0A
  have hq1B := hqB q₁ hq1A
  have hq2B := hqB q₂ hq2A
  obtain ⟨hβA_const, hFA_restr⟩ := supp2_restr_eq_beta hMA_A hdiagA hi01 hi0q1 hi0q2 hi1q1 hi1q2 hq12 hq1A hq2A
  obtain ⟨hβB_const, hFB_restr⟩ := supp2_restr_eq_beta hMA_B hdiagB hi01 hi0q1 hi0q2 hi1q1 hi1q2 hq12 hq1B hq2B
  set βA := eval (fun _ ↦ 0) (pderiv q₁ (pderiv q₂ F_A))
  set βB := eval (fun _ ↦ 0) (pderiv q₁ (pderiv q₂ F_B))
  -- At ANY `x₃` with `diagTaylor1Vec x₃ F_A i₀ ≠ 0`, setting `u = (q₁ ↦ 1, q₂ ↦ 1, else 0)` gives `βB + c(x₃)*βA = 0`!
  have hβ_rel (x₃ : K) (hx₃ : diagTaylor1Vec x₃ F_A i₀ ≠ 0) :
      let c := -diagTaylor1Vec x₃ F_B i₀ / diagTaylor1Vec x₃ F_A i₀
      βB + c * βA = 0 := by
    intro c
    let H : MvPolynomial (Fin 4) K := F_B + C c * F_A
    have hMA_H : ∀ m : Fin 4, H.degreeOf m ≤ 1 := fun m ↦
      (degreeOf_add_le m _ _).trans (max_le (hMA_B m) ((degreeOf_C_mul_le _ _ _).trans (hMA_A m)))
    have hH0 : ∀ m : Fin 4, diagTaylor1Vec x₃ H m = 0 := fun m ↦ by
      simp only [diagTaylor1Vec, H, map_add, pderiv_C_mul', map_mul, eval_C]
      have hp := hprop1 x₃ i₀ m
      dsimp only [c, diagTaylor1Vec] at hp hx₃ ⊢
      field_simp [hx₃]; linear_combination hp
    let u : Fin 4 → K := fun m ↦ if m = q₁ ∨ m = q₂ then 1 else 0
    have hu_ker : linForm4 x₃ F_A u = 0 := by
      rw [linForm4]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m = q₁ ∨ m = q₂
      · rcases hm with rfl | rfl
        · have h := congrArg (Polynomial.eval x₃) hq1A; simp [eval_diagPoly4] at h; simp [diagTaylor1Vec, h]
        · have h := congrArg (Polynomial.eval x₃) hq2A; simp [eval_diagPoly4] at h; simp [diagTaylor1Vec, h]
      · simp [u, hm]
    have hQ0 := hnoB1 x₃ c ⟨i₀, hx₃⟩ hH0 u hu_ker
    rw [quadForm4, Finset.sum_eq_single ({q₁, q₂} : Finset (Fin 4))] at hQ0
    · rw [coeff_diagShift4_pair hMA_H x₃ hq12, Finset.prod_pair hq12] at hQ0
      simp only [u, true_or, or_true, ↓reduceIte, mul_one, H, map_add, pderiv_C_mul', map_mul, eval_C] at hQ0
      rw [hβB_const x₃, hβA_const x₃] at hQ0; exact hQ0
    · intro S hS hSne
      have hS2 : S.card = 2 := (Finset.mem_filter.mp hS).2
      have hex : ∃ r ∈ S, r ≠ q₁ ∧ r ≠ q₂ := by
        by_contra hall; push Not at hall
        have hsub : S ⊆ {q₁, q₂} := fun r hr ↦ by
          by_cases h1 : r = q₁
          · simp [h1]
          · simp [hall r hr h1]
        exact hSne (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hq12]; omega))
      obtain ⟨r, hrS, hr1, hr2⟩ := hex
      rw [Finset.prod_eq_zero hrS (by simp [u, hr1, hr2]), mul_zero]
    · intro h
      have hmem : ({q₁, q₂} : Finset (Fin 4)) ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hq12⟩
      exact absurd hmem h
  by_cases hβA0 : βA = 0
  · -- Branch 2a!
    obtain ⟨x₃, hx₃⟩ := exists_poly_eval_ne_zero hi0A
    rw [eval_diagPoly4] at hx₃
    have hβB0 : βB = 0 := by have h := hβ_rel x₃ hx₃; dsimp only at h; rw [hβA0, mul_zero, add_zero] at h; exact h
    obtain ⟨G_A, hGA0, hGA1, _, hFA⟩ := eq_sub_mul_of_vanish_eq hMA_A hi01 (fun y hy ↦ by rw [hFA_restr y hy, hβA0]; ring)
    obtain ⟨G_B, hGB0, hGB1, _, hFB⟩ := eq_sub_mul_of_vanish_eq hMA_B hi01 (fun y hy ↦ by rw [hFB_restr y hy, hβB0]; ring)
    exact Or.inr (Or.inl ⟨G_A, G_B, hGA0, hGA1, hGB0, hGB1, hFA, hFB⟩)
  · -- `βA ≠ 0`: `c = -βB / βA` is CONSTANT in `x₃`, and `H := F_B - C (βB / βA) * F_A = C c_H * (X i₀ - X i₁) * (X q₁ - X q₂)`!
    let lam : K := βB / βA
    let H : MvPolynomial (Fin 4) K := F_B - C lam * F_A
    have hMA_H : ∀ m : Fin 4, H.degreeOf m ≤ 1 := fun m ↦
      (degreeOf_sub_le m _ _).trans (max_le (hMA_B m) ((degreeOf_C_mul_le _ _ _).trans (hMA_A m)))
    have hH_van : ∀ y : Fin 4 → K, y i₁ = y i₀ → eval y H = 0 := fun y hy ↦ by
      simp only [H, map_sub, map_mul, eval_C, hFA_restr y hy, hFB_restr y hy]
      dsimp only [lam]; field_simp [hβA0]; ring
    obtain ⟨G, hG0, hG1, hGMA, hHG⟩ := eq_sub_mul_of_vanish_eq hMA_H hi01 hH_van
    -- `diagTaylor1Vec t H i₀ = 0` for all `t` (outside finite root set of `diagPoly4 (pderiv i₀ F_A)` -> everywhere!):
    have hG_diag : ∀ t : K, eval (fun _ ↦ t) G = 0 := by
      have hpoly0 : diagPoly4 G = 0 := by
        by_contra hGne
        obtain ⟨x₃, hx₃⟩ := exists_poly_eval_ne_zero (mul_ne_zero hGne hi0A)
        rw [Polynomial.eval_mul, eval_diagPoly4, eval_diagPoly4] at hx₃
        have hGx : eval (fun _ ↦ x₃) G ≠ 0 := left_ne_zero_of_mul hx₃
        have hAx : diagTaylor1Vec x₃ F_A i₀ ≠ 0 := right_ne_zero_of_mul hx₃
        have hrel := hβ_rel x₃ hAx
        have hHi0 : diagTaylor1Vec x₃ H i₀ = 0 := by
          simp only [diagTaylor1Vec, H, map_sub, pderiv_C_mul', map_mul, eval_C]
          dsimp only [lam]
          dsimp only [diagTaylor1Vec] at hrel hAx ⊢
          field_simp [hβA0, hAx] at hrel ⊢; linear_combination -hrel
        have hpdH : eval (fun _ ↦ x₃) (pderiv i₀ H) = eval (fun _ ↦ x₃) G := by
          rw [hHG, Derivation.leibniz, map_sub, pderiv_X, pderiv_X]
          have h0 : pderiv i₀ G = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; omega)
          simp [hi01.symm, h0, smul_eq_mul]
        exact hGx (hpdH.symm.trans hHi0)
      intro t; have := congrArg (Polynomial.eval t) hpoly0; simpa [eval_diagPoly4] using this
    -- Since `G` is multiaffine, indep of `i₀, i₁`, and `eval (fun _ ↦ t) G = 0`, `G = C c_H * (X q₁ - X q₂)`!
    have hG_eq : G = C (eval (fun _ ↦ 0) (pderiv q₁ G)) * (X q₁ - X q₂) := by
      have hcov : ∀ m : Fin 4, m = i₀ ∨ m = i₁ ∨ m = q₁ ∨ m = q₂ := by
        intro m; by_contra h; push Not at h
        have hcard : ({i₀, i₁, q₁, q₂} : Finset (Fin 4)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hi01, hi0q1, hi0q2]),
              Finset.card_insert_of_notMem (by simp [hi1q1, hi1q2]), Finset.card_pair hq12]
        have huniv : ({i₀, i₁, q₁, q₂} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simp [hcard])
        have hm : m ∈ ({i₀, i₁, q₁, q₂} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ m
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> simp at h
      -- Since `G` vanishes when `y q₂ = y q₁` (because `G` is indep of `i₀, i₁` so `eval y G = eval (fun _ ↦ y q₁) G = 0`!):
      have hG_van : ∀ y : Fin 4 → K, y q₂ = y q₁ → eval y G = 0 := fun y hy ↦ by
        have heq : Function.update (Function.update y i₀ (y q₁)) i₁ (y q₁) = fun _ ↦ y q₁ := funext fun m ↦ by
          rcases hcov m with rfl | rfl | rfl | rfl
          · simp [hi01]
          · simp
          · simp [hi0q1.symm, hi1q1.symm]
          · simp [hi0q2.symm, hi1q2.symm, hy]
        rw [← eval_update_of_deg0 hG0 y (y q₁), ← eval_update_of_deg0 hG1 _ (y q₁), heq, hG_diag]
      obtain ⟨cPoly, hc_q1, hc_q2, _, hGc⟩ := eq_sub_mul_of_vanish_eq hGMA hq12 hG_van
      have hpd : pderiv q₁ G = cPoly := by
        rw [hGc, Derivation.leibniz, map_sub, pderiv_X, pderiv_X]
        have h0 : pderiv q₁ cPoly = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; omega)
        simp [hq12.symm, h0]
      have hc_i0 : cPoly.degreeOf i₀ = 0 := by
        rw [← hpd]; exact Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le' q₁ i₀ G).trans hG0.le)
      have hc_i1 : cPoly.degreeOf i₁ = 0 := by
        rw [← hpd]; exact Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le' q₁ i₁ G).trans hG1.le)
      have hc_const : cPoly = C (eval (fun _ ↦ 0) cPoly) := by
        apply mv_eq_of_eval_eq; intro v; rw [eval_C]
        have h0v : Function.update (Function.update (Function.update (Function.update v i₀ 0) i₁ 0) q₁ 0) q₂ 0 =
            fun _ ↦ 0 := funext fun m ↦ by
          rcases hcov m with rfl | rfl | rfl | rfl <;> simp [hi01, hi0q1, hi0q2, hi1q1, hi1q2, hq12]
        rw [← eval_update_of_deg0 hc_i0 v 0, ← eval_update_of_deg0 hc_i1 _ 0,
            ← eval_update_of_deg0 hc_q1 _ 0, ← eval_update_of_deg0 hc_q2 _ 0, h0v]
      conv_lhs => rw [hGc, hc_const, ← hpd]
      ring
    set c_H := eval (fun _ ↦ 0) (pderiv q₁ G)
    by_cases hcH0 : c_H = 0
    · left; refine ⟨lam, ?_⟩
      rw [hG_eq, hcH0, map_zero, zero_mul, mul_zero] at hHG
      exact sub_eq_zero.mp hHG
    · right; right; refine ⟨lam, c_H, hcH0, hβA0, ?_⟩
      dsimp only [H] at hHG; rw [hHG, hG_eq]; ring

end Branch2Algebra

/-! ## Section 2: Branch 2b `r = 3` Cubic-Curve Closure (`branch2b_top_proportional`) -/

section Branch2bClosure

variable {K : Type*} [Field K]

/-- Cubic-curve `crossPoly4` limit helper for Branch 2b:
Given `F_B = C c_H * (X i₀ - X i₁) * (X q₁ - X q₂)` (`c_H ≠ 0`), along `γ_e(ε) = x₃ + u_e ε + w_e ε² + v_e ε³`,
every face `j` satisfies either:
- `r j = 1`: `α j = L_A(u_j)`, `β j = 0`;
- `r j = 2`: `u_{j,i₀} = u_{j,i₁}`, `L_A(u_j) = 0`, `α j = L_A(w_j) + Q_A(u_j)`, `β j = 0`; or
- `r j = 3`: `u_{j,i₀} = u_{j,i₁}`, `L_A(u_j) = 0`, `L_A(w_j) + Q_A(u_j) = 0`,
  `α j = coeff 3 (F_A)`, `β j = c_H * (w_{j,i₀} - w_{j,i₁}) * (u_{j,q₁} - u_{j,q₂})`! -/
private theorem cubic_curve_cross_2b [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i k : Fin 5, crossPoly4 (polyFn P) i k = 0)
    (hL : layerPoly P = 0) {x₀ x₁ x₂ x₃ : K}
    {i₀ i₁ q₁ q₂ : Fin 4} {c_H : K}
    (hFB : topB P x₀ x₁ x₂ = C c_H * (X i₀ - X i₁) * (X q₁ - X q₂))
    (u w v : Edge5 → K) (r : Fin 5 → ℕ) (α β : Fin 5 → K) (hα : ∀ j, α j ≠ 0)
    (hspec : ∀ j : Fin 5,
      (r j = 1 ∧ linForm4 x₃ (topA P x₀ x₁ x₂) (u ∘ edge5Of j) = α j ∧ β j = 0) ∨
      (r j = 2 ∧ u (edge5Of j i₀) = u (edge5Of j i₁) ∧
        linForm4 x₃ (topA P x₀ x₁ x₂) (u ∘ edge5Of j) = 0 ∧
        linForm4 x₃ (topA P x₀ x₁ x₂) (w ∘ edge5Of j) + quadForm4 x₃ (topA P x₀ x₁ x₂) (u ∘ edge5Of j) = α j ∧
        β j = 0) ∨
      (r j = 3 ∧ u (edge5Of j i₀) = u (edge5Of j i₁) ∧
        linForm4 x₃ (topA P x₀ x₁ x₂) (u ∘ edge5Of j) = 0 ∧
        linForm4 x₃ (topA P x₀ x₁ x₂) (w ∘ edge5Of j) + quadForm4 x₃ (topA P x₀ x₁ x₂) (u ∘ edge5Of j) = 0 ∧
        (aeval (fun m : Fin 4 ↦ Polynomial.C ((u ∘ edge5Of j) m) * Polynomial.X +
          Polynomial.C ((w ∘ edge5Of j) m) * Polynomial.X ^ 2 +
          Polynomial.C ((v ∘ edge5Of j) m) * Polynomial.X ^ 3)
          (diagShift4 x₃ (topA P x₀ x₁ x₂))).coeff 3 = α j ∧
        c_H * (w (edge5Of j i₀) - w (edge5Of j i₁)) * (u (edge5Of j q₁) - u (edge5Of j q₂)) = β j))
    (i k : Fin 5) :
    let z : Fin 5 → K := fun j ↦ -β j / α j
    eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (k.succAbove m)) (topA P x₁ x₂ x₃) =
    eval (fun m ↦ z (k.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃) := by
  let γ : Edge5 → Polynomial K := fun e ↦
    Polynomial.C x₃ + Polynomial.C (u e) * Polynomial.X +
    Polynomial.C (w e) * Polynomial.X ^ 2 + Polynomial.C (v e) * Polynomial.X ^ 3
  have hγ0 : ∀ e : Edge5, (γ e).eval 0 = x₃ := fun e ↦ by simp [γ]
  have hMA_A := isMultiAffine_topA hMA x₀ x₁ x₂
  have hdA := eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂
  refine crossPoly4_w3_curve_limit hMA hcross x₀ x₁ x₂ x₃ γ hγ0 r α β hα ?_ ?_ i k
  · intro j
    obtain ⟨hev, hc0, hc1, hc2, _⟩ := poly_taylor3_expansion hMA_A hdA x₃ (u ∘ edge5Of j) (w ∘ edge5Of j) (v ∘ edge5Of j)
    rcases hspec j with ⟨hr1, hα1, _⟩ | ⟨hr2, _, hu0, hα2, _⟩ | ⟨hr3, _, hu0, hw0, hα3, _⟩
    · rw [hr1]
      obtain ⟨qA, hq0, hqe⟩ := exists_X_pow_mul_of_coeff_lt (r := 1)
        (fun m hm ↦ by rw [Nat.lt_one_iff.mp hm]; exact hc0)
      refine ⟨qA, by rw [hq0, hc1, hα1], fun ε ↦ ?_⟩
      rw [← hqe ε, ← hev ε]; congr 2; funext m; simp [γ]
    · rw [hr2]
      obtain ⟨qA, hq0, hqe⟩ := exists_X_pow_mul_of_coeff_lt (r := 2) (fun m hm ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h1 | rfl
        · rw [Nat.lt_one_iff.mp h1]; exact hc0
        · rw [hc1, hu0])
      refine ⟨qA, by rw [hq0, hc2, hα2], fun ε ↦ ?_⟩
      rw [← hqe ε, ← hev ε]; congr 2; funext m; simp [γ]
    · rw [hr3]
      obtain ⟨qA, hq0, hqe⟩ := exists_X_pow_mul_of_coeff_lt (r := 3) (fun m hm ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h2 | rfl
        · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h1 | rfl
          · rw [Nat.lt_one_iff.mp h1]; exact hc0
          · rw [hc1, hu0]
        · rw [hc2, hw0])
      refine ⟨qA, by rw [hq0, hα3], fun ε ↦ ?_⟩
      rw [← hqe ε, ← hev ε]; congr 2; funext m; simp [γ]
  · intro j
    let d_i : Polynomial K := Polynomial.C (u (edge5Of j i₀) - u (edge5Of j i₁)) +
      Polynomial.C (w (edge5Of j i₀) - w (edge5Of j i₁)) * Polynomial.X +
      Polynomial.C (v (edge5Of j i₀) - v (edge5Of j i₁)) * Polynomial.X ^ 2
    let d_q : Polynomial K := Polynomial.C (u (edge5Of j q₁) - u (edge5Of j q₂)) +
      Polynomial.C (w (edge5Of j q₁) - w (edge5Of j q₂)) * Polynomial.X +
      Polynomial.C (v (edge5Of j q₁) - v (edge5Of j q₂)) * Polynomial.X ^ 2
    have hFB_ev (ε : K) : eval (fun m ↦ (γ (edge5Of j m)).eval ε) (topB P x₀ x₁ x₂) =
        ε ^ 2 * (c_H * d_i.eval ε * d_q.eval ε) := by
      rw [hFB]; simp only [map_mul, map_sub, eval_C, eval_X, γ, d_i, d_q,
        Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      ring
    rcases hspec j with ⟨hr1, _, hβ1⟩ | ⟨hr2, hueq, _, _, hβ2⟩ | ⟨hr3, hueq, _, _, _, hβ3⟩
    · rw [hr1]
      refine ⟨Polynomial.X * (Polynomial.C c_H * d_i * d_q), by simp [hβ1], fun ε ↦ ?_⟩
      rw [hFB_ev ε]; simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]; ring
    · rw [hr2]
      let d_i' : Polynomial K := Polynomial.C (w (edge5Of j i₀) - w (edge5Of j i₁)) +
        Polynomial.C (v (edge5Of j i₀) - v (edge5Of j i₁)) * Polynomial.X
      refine ⟨Polynomial.X * (Polynomial.C c_H * d_i' * d_q), by simp [hβ2], fun ε ↦ ?_⟩
      rw [hFB_ev ε]
      simp only [d_i, d_i', hueq, sub_self, map_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]; ring
    · rw [hr3]
      let d_i' : Polynomial K := Polynomial.C (w (edge5Of j i₀) - w (edge5Of j i₁)) +
        Polynomial.C (v (edge5Of j i₀) - v (edge5Of j i₁)) * Polynomial.X
      refine ⟨Polynomial.C c_H * d_i' * d_q, by simp [d_i', d_q, hβ3], fun ε ↦ ?_⟩
      rw [hFB_ev ε]
      simp only [d_i, d_i', hueq, sub_self, map_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]; ring

/-- Helper: on `{u i₁ = u i₀}`, for a 2-supp polynomial `F_A`, `quadForm4 x₃ F_A u = βA * (u i₀ - u q₁) * (u i₀ - u q₂)`! -/
private lemma quadForm4_eq_beta_of_eq [Infinite K] {F_A : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m : Fin 4, F_A.degreeOf m ≤ 1) (hdA : ∀ t : K, eval (fun _ ↦ t) F_A = 0)
    {i₀ i₁ q₁ q₂ : Fin 4}
    (hi01 : i₀ ≠ i₁) (hi0q1 : i₀ ≠ q₁) (hi0q2 : i₀ ≠ q₂)
    (hi1q1 : i₁ ≠ q₁) (hi1q2 : i₁ ≠ q₂) (hq12 : q₁ ≠ q₂)
    (hq1A : diagPoly4 (pderiv q₁ F_A) = 0) (hq2A : diagPoly4 (pderiv q₂ F_A) = 0)
    (x₃ : K) {u : Fin 4 → K} (hu : u i₁ = u i₀) :
    quadForm4 x₃ F_A u =
      eval (fun _ ↦ 0) (pderiv q₁ (pderiv q₂ F_A)) * (u i₀ - u q₁) * (u i₀ - u q₂) := by
  obtain ⟨_, hrestr⟩ := supp2_restr_eq_beta hMA_A hdA hi01 hi0q1 hi0q2 hi1q1 hi1q2 hq12 hq1A hq2A
  obtain ⟨hev, hc0, hc1, hc2⟩ := poly_taylor2_expansion hMA_A hdA x₃ u (fun _ ↦ 0)
  have hp_eq : aeval (fun m : Fin 4 ↦ Polynomial.C (u m) * Polynomial.X + Polynomial.C (0 : K) * Polynomial.X ^ 2)
      (diagShift4 x₃ F_A) =
      Polynomial.C (eval (fun _ ↦ 0) (pderiv q₁ (pderiv q₂ F_A)) * (u i₀ - u q₁) * (u i₀ - u q₂)) * Polynomial.X ^ 2 := by
    apply Polynomial.funext; intro ε
    rw [← hev ε]
    have hy : (x₃ + u i₁ * ε + 0 * ε ^ 2) = (x₃ + u i₀ * ε + 0 * ε ^ 2) := by rw [hu]
    rw [hrestr _ hy]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
  have hc2' := congrArg (fun p : Polynomial K ↦ p.coeff 2) hp_eq
  rw [hc2, show linForm4 x₃ F_A (fun _ ↦ 0) = 0 from by simp [linForm4], zero_add,
      Polynomial.coeff_C_mul_X_pow] at hc2'
  simpa using hc2'

/-- Helper: exact `adj (1, 2)` `coeff 3` shift under `w ↦ w + lam * e_0` (`e_0` = `(0, 1)`, slot 0 on faces 0 & 1)! -/
private lemma coeff3_shift_slot0 [Infinite K] {F_A : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m : Fin 4, F_A.degreeOf m ≤ 1) (hdA : ∀ t : K, eval (fun _ ↦ t) F_A = 0)
    (hq0A : diagPoly4 (pderiv 0 F_A) = 0) (hq3A : diagPoly4 (pderiv 3 F_A) = 0)
    (x₃ : K) (u w v : Fin 4 → K) (hu12 : u 2 = u 1) (lam : K) :
    let qm (w' : Fin 4 → K) : Fin 4 → Polynomial K := fun m ↦
      Polynomial.C (u m) * Polynomial.X + Polynomial.C (w' m) * Polynomial.X ^ 2 + Polynomial.C (v m) * Polynomial.X ^ 3
    (aeval (qm (fun m ↦ w m + if m = 0 then lam else 0)) (diagShift4 x₃ F_A)).coeff 3 =
    (aeval (qm w) (diagShift4 x₃ F_A)).coeff 3 -
      eval (fun _ ↦ 0) (pderiv 0 (pderiv 3 F_A)) * (u 1 - u 3) * lam := by
  intro qm
  -- Use `poly_taylor3_expansion` for both `w'` and `w`!
  let w' : Fin 4 → K := fun m ↦ w m + if m = 0 then lam else 0
  have h1 := (poly_taylor3_expansion hMA_A hdA x₃ u w' v).2.2.2.2
  have h2 := (poly_taylor3_expansion hMA_A hdA x₃ u w v).2.2.2.2
  rw [h1, h2]
  -- Cancel `linForm4 x₃ F_A v` and the `S.card = 3` sum, leaving only the `S.card = 2` difference!
  have hcard2 : Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2) =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  -- Compute `(q_{0,1} + q_{0,2})` and `q_{0,3}` from `quadForm4_eq_beta_of_eq`!
  set βA := eval (fun _ ↦ 0) (pderiv 0 (pderiv 3 F_A))
  have hq03 : (diagShift4 x₃ F_A).coeff (sqExp4 {0, 3}) = βA := by
    rw [coeff_diagShift4_pair hMA_A x₃ (by decide)]
    exact (supp2_restr_eq_beta hMA_A hdA (i₀ := 1) (i₁ := 2) (q₁ := 0) (q₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq0A hq3A).1 x₃
  have hq01_02 : (diagShift4 x₃ F_A).coeff (sqExp4 {0, 1}) + (diagShift4 x₃ F_A).coeff (sqExp4 {0, 2}) = -βA := by
    have hq := quadForm4_eq_beta_of_eq hMA_A hdA (i₀ := 1) (i₁ := 2) (q₁ := 0) (q₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq0A hq3A x₃ (u := ![1, 1, 1, 0]) rfl
    have hq' := quadForm4_eq_beta_of_eq hMA_A hdA (i₀ := 1) (i₁ := 2) (q₁ := 0) (q₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq0A hq3A x₃ (u := ![0, 1, 1, 0]) rfl
    rw [quadForm4_eq_six_pairs hMA_A] at hq hq'
    rw [coeff_diagShift4_pair hMA_A x₃ (by decide), coeff_diagShift4_pair hMA_A x₃ (by decide)]
    simp at hq hq'
    rw [← eval_zero] at hq'
    dsimp only [βA]
    linear_combination hq - hq'
  -- Expand the `S.card = 2` sum on both sides:
  have hexp (z : Fin 4 → K) :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2),
        (diagShift4 x₃ F_A).coeff (sqExp4 S) * (∑ p ∈ S, u p * ∏ q ∈ S.erase p, z q)) =
      (diagShift4 x₃ F_A).coeff (sqExp4 {0, 1}) * (u 0 * z 1 + u 1 * z 0) +
      (diagShift4 x₃ F_A).coeff (sqExp4 {0, 2}) * (u 0 * z 2 + u 2 * z 0) +
      (diagShift4 x₃ F_A).coeff (sqExp4 {0, 3}) * (u 0 * z 3 + u 3 * z 0) +
      (diagShift4 x₃ F_A).coeff (sqExp4 {1, 2}) * (u 1 * z 2 + u 2 * z 1) +
      (diagShift4 x₃ F_A).coeff (sqExp4 {1, 3}) * (u 1 * z 3 + u 3 * z 1) +
      (diagShift4 x₃ F_A).coeff (sqExp4 {2, 3}) * (u 2 * z 3 + u 3 * z 2) := by
    rw [hcard2]
    have hpair (a b : Fin 4) (hab : a ≠ b) :
        (∑ p ∈ ({a, b} : Finset (Fin 4)), u p * ∏ q ∈ ({a, b} : Finset (Fin 4)).erase p, z q) =
          u a * z b + u b * z a := by
      rw [Finset.sum_pair hab]
      have hea : ({a, b} : Finset (Fin 4)).erase a = {b} := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hxa, h⟩ ↦ h.resolve_left hxa, fun hxb ↦ ⟨hxb ▸ hab.symm, Or.inr hxb⟩⟩
      have heb : ({a, b} : Finset (Fin 4)).erase b = {a} := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hxb, h⟩ ↦ h.resolve_right hxb, fun hxa ↦ ⟨hxa ▸ hab, Or.inl hxa⟩⟩
      rw [hea, heb, Finset.prod_singleton, Finset.prod_singleton]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      show ({0, 1} : Finset (Fin 4)) ≠ {0, 2} by decide, show ({0, 1} : Finset (Fin 4)) ≠ {0, 3} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {1, 2} by decide, show ({0, 1} : Finset (Fin 4)) ≠ {1, 3} by decide,
      show ({0, 1} : Finset (Fin 4)) ≠ {2, 3} by decide, show ({0, 2} : Finset (Fin 4)) ≠ {0, 3} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {1, 2} by decide, show ({0, 2} : Finset (Fin 4)) ≠ {1, 3} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {2, 3} by decide, show ({0, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
      show ({0, 3} : Finset (Fin 4)) ≠ {1, 3} by decide, show ({0, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({1, 2} : Finset (Fin 4)) ≠ {1, 3} by decide, show ({1, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({1, 3} : Finset (Fin 4)) ≠ {2, 3} by decide, or_self, not_false_eq_true]
    rw [hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 0 3 (by decide),
        hpair 1 2 (by decide), hpair 1 3 (by decide), hpair 2 3 (by decide)]
    ring
  rw [hexp w', hexp w]
  have hw'0 : w' 0 = w 0 + lam := by simp [w']
  have hw'1 : w' 1 = w 1 := by simp [w']
  have hw'2 : w' 2 = w 2 := by simp [w']
  have hw'3 : w' 3 = w 3 := by simp [w']
  rw [hw'0, hw'1, hw'2, hw'3, hu12]
  linear_combination (u 1 * lam) * hq01_02 + (u 3 * lam) * hq03

/-- Reusable omit-`j₀` Branch 2b zero-slot helper (used by all 5 omit-`j₀` pairs: `adj (0,1)`, `adj (2,3)`,
`nonadj (0,2)`, `nonadj (0,3)`, `nonadj (1,3)`!). -/
private theorem branch2b_zero_slot_of_witness [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i k : Fin 5, crossPoly4 (polyFn P) i k = 0)
    (hL : layerPoly P = 0) {x₀ x₁ x₂ x₃ : K}
    {i₀ i₁ q₁ q₂ : Fin 4} {c_H : K} (hcH : c_H ≠ 0)
    (hi01 : i₀ ≠ i₁) (hi0q1 : i₀ ≠ q₁) (hi0q2 : i₀ ≠ q₂)
    (hi1q1 : i₁ ≠ q₁) (hi1q2 : i₁ ≠ q₂) (hq12 : q₁ ≠ q₂)
    (hq1A : diagPoly4 (pderiv q₁ (topA P x₀ x₁ x₂)) = 0)
    (hq2A : diagPoly4 (pderiv q₂ (topA P x₀ x₁ x₂)) = 0)
    (ha0 : diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) i₀ ≠ 0)
    (hβA : eval (fun _ ↦ 0) (pderiv q₁ (pderiv q₂ (topA P x₀ x₁ x₂))) ≠ 0)
    (hFB : topB P x₀ x₁ x₂ = C c_H * (X i₀ - X i₁) * (X q₁ - X q₂))
    {j₀ : Fin 5} (u : Edge5 → K)
    -- Solving `m5Lin a w` on all 4 rows `j ≠ j₀`:
    (hsolve4 : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, ∀ j ≠ j₀, m5Lin (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) w j = s j)
    -- Face `j ≠ j₀` conditions: `u_{i₀} = u_{i₁}`, `(u_{i₀}-u_{q₁})(u_{i₀}-u_{q₂}) ≠ 0`, `u_{q₁} - u_{q₂} ≠ 0`
    (hu_eq : ∀ j ≠ j₀, u (edge5Of j i₀) = u (edge5Of j i₁))
    (hu_qa : ∀ j ≠ j₀, (u (edge5Of j i₀) - u (edge5Of j q₁)) * (u (edge5Of j i₀) - u (edge5Of j q₂)) ≠ 0)
    (hu_df : ∀ j ≠ j₀, u (edge5Of j q₁) - u (edge5Of j q₂) ≠ 0)
    -- Face `j₀` condition: either `u_{i₀} ≠ u_{i₁}` (`r = 1`), OR `u_{i₀} = u_{i₁}` and `m5Lin a w j₀ + Q_A(u_{j₀}) ≠ 0` (`r = 2`)
    (hj0_case :
      (u (edge5Of j₀ i₀) ≠ u (edge5Of j₀ i₁)) ∨
      (u (edge5Of j₀ i₀) = u (edge5Of j₀ i₁) ∧
        ∀ w : Edge5 → K,
          (∀ j ≠ j₀, m5Lin (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) w j = -quadForm4 x₃ (topA P x₀ x₁ x₂) (u ∘ edge5Of j)) →
          m5Lin (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) w j₀ + quadForm4 x₃ (topA P x₀ x₁ x₂) (u ∘ edge5Of j₀) ≠ 0)) :
    ∀ z : Fin 5 → K, z j₀ = 0 → (∀ j ≠ j₀, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
          eval (fun m ↦ z (j₀.succAbove m)) (topA P x₁ x₂ x₃) =
        eval (fun m ↦ z (j₀.succAbove m)) (topB P x₁ x₂ x₃) *
          eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃) := by
  classical
  set F_A := topA P x₀ x₁ x₂
  set a := diagTaylor1Vec x₃ F_A
  have hMA_A := isMultiAffine_topA hMA x₀ x₁ x₂
  have hdA := eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂
  have haq1 : a q₁ = 0 := by have := congrArg (Polynomial.eval x₃) hq1A; simpa [eval_diagPoly4, a, diagTaylor1Vec] using this
  have haq2 : a q₂ = 0 := by have := congrArg (Polynomial.eval x₃) hq2A; simpa [eval_diagPoly4, a, diagTaylor1Vec] using this
  have hsum : ∑ m : Fin 4, a m = 0 := sum_diagTaylor1Vec_eq_zero hdA x₃
  have hcov : ∀ m : Fin 4, m = i₀ ∨ m = i₁ ∨ m = q₁ ∨ m = q₂ := by
    intro m; by_contra h; push Not at h
    have hcard : ({i₀, i₁, q₁, q₂} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hi01, hi0q1, hi0q2]),
          Finset.card_insert_of_notMem (by simp [hi1q1, hi1q2]), Finset.card_pair hq12]
    have huniv : ({i₀, i₁, q₁, q₂} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hcard])
    have hm : m ∈ ({i₀, i₁, q₁, q₂} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ m
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp at h
  have hlin_eq (x : Fin 4 → K) : linForm4 x₃ F_A x = a i₀ * (x i₀ - x i₁) := by
    have ha1 : a i₁ = -a i₀ := by
      have hs : ∑ m : Fin 4, a m = a i₀ + a i₁ + a q₁ + a q₂ := by
        have huniv : (Finset.univ : Finset (Fin 4)) = {i₀, i₁, q₁, q₂} := by
          ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hcov m
        rw [huniv, Finset.sum_insert (by simp [hi01, hi0q1, hi0q2]),
            Finset.sum_insert (by simp [hi1q1, hi1q2]), Finset.sum_pair hq12]; ring
      rw [hs, haq1, haq2] at hsum; linear_combination hsum
    rw [linForm4]
    have huniv : (Finset.univ : Finset (Fin 4)) = {i₀, i₁, q₁, q₂} := by
      ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hcov m
    rw [huniv, Finset.sum_insert (by simp [hi01, hi0q1, hi0q2]),
        Finset.sum_insert (by simp [hi1q1, hi1q2]), Finset.sum_pair hq12]
    change a i₀ * x i₀ + (a i₁ * x i₁ + (a q₁ * x q₁ + a q₂ * x q₂)) = _
    rw [ha1, haq1, haq2]; ring
  -- Pick `w` solving `m5Lin a w j = -quadForm4 x₃ F_A (u ∘ edge5Of j)` on all `j ≠ j₀`!
  obtain ⟨w, hw⟩ := hsolve4 (fun j ↦ -quadForm4 x₃ F_A (u ∘ edge5Of j))
  -- Compute `β j = c_H * (w_{j,i₀} - w_{j,i₁}) * (u_{j,q₁} - u_{j,q₂})` and prove `β j ≠ 0` for `j ≠ j₀`:
  have hβ_ne (j : Fin 5) (hj : j ≠ j₀) :
      c_H * (w (edge5Of j i₀) - w (edge5Of j i₁)) * (u (edge5Of j q₁) - u (edge5Of j q₂)) ≠ 0 := by
    have hqa : quadForm4 x₃ F_A (u ∘ edge5Of j) ≠ 0 := by
      rw [quadForm4_eq_beta_of_eq hMA_A hdA hi01 hi0q1 hi0q2 hi1q1 hi1q2 hq12 hq1A hq2A x₃ (hu_eq j hj).symm]
      rw [mul_assoc]; exact mul_ne_zero hβA (hu_qa j hj)
    have hwd : w (edge5Of j i₀) - w (edge5Of j i₁) ≠ 0 := by
      intro h0
      have hwj := hw j hj
      change linForm4 x₃ F_A (w ∘ edge5Of j) = -quadForm4 x₃ F_A (u ∘ edge5Of j) at hwj
      rw [hlin_eq, Function.comp_apply, Function.comp_apply, h0, mul_zero] at hwj
      exact hqa (neg_eq_zero.mp hwj.symm)
    exact mul_ne_zero (mul_ne_zero hcH hwd) (hu_df j hj)
  intro z hzj0 hznz i
  -- Compute the `v`-independent remainder `rem3 j` of `coeff 3 (F_A)` on each face `j ≠ j₀`:
  let rem3 (j : Fin 5) : K :=
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2),
      (diagShift4 x₃ F_A).coeff (sqExp4 S) * (∑ p ∈ S, u (edge5Of j p) * ∏ q ∈ S.erase p, w (edge5Of j q))) +
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 3),
      (diagShift4 x₃ F_A).coeff (sqExp4 S) * ∏ m ∈ S, u (edge5Of j m))
  let β : Fin 5 → K := fun j ↦
    if j = j₀ then 0 else c_H * (w (edge5Of j i₀) - w (edge5Of j i₁)) * (u (edge5Of j q₁) - u (edge5Of j q₂))
  let r : Fin 5 → ℕ := fun j ↦ if j = j₀ then (if u (edge5Of j₀ i₀) = u (edge5Of j₀ i₁) then 2 else 1) else 3
  let α0 : K := if u (edge5Of j₀ i₀) = u (edge5Of j₀ i₁)
    then m5Lin a w j₀ + quadForm4 x₃ F_A (u ∘ edge5Of j₀)
    else linForm4 x₃ F_A (u ∘ edge5Of j₀)
  let α : Fin 5 → K := fun j ↦ if j = j₀ then α0 else -β j / z j
  have hα : ∀ j : Fin 5, α j ≠ 0 := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; dsimp only [α, α0]; simp only [ite_true]
      rcases hj0_case with hne | ⟨heq, hnz⟩
      · rw [if_neg hne, hlin_eq]; exact mul_ne_zero ha0 (sub_ne_zero.mpr hne)
      · rw [if_pos heq]; exact hnz w hw
    · dsimp only [α, β]; simp only [hj, ite_false]
      exact div_ne_zero (neg_ne_zero.mpr (hβ_ne j hj)) (hznz j hj)
  -- Pick `v` solving `m5Lin a v j = α j - rem3 j` on all `j ≠ j₀`!
  obtain ⟨v, hv⟩ := hsolve4 (fun j ↦ α j - rem3 j)
  have hc := cubic_curve_cross_2b hMA hcross hL (x₃ := x₃) hFB u w v r α β hα (fun j ↦ by
    by_cases hj : j = j₀
    · subst hj
      rcases hj0_case with hne | ⟨heq, _⟩
      · left; exact ⟨by simp [r, hne], by simp [α, α0, hne, F_A], by simp [β]⟩
      · right; left
        refine ⟨by simp [r, heq], heq, by rw [hlin_eq]; simp [heq], by simp [α, α0, heq, linForm4, m5Lin, a, F_A], by simp [β]⟩
    · right; right
      have hpt3 := (poly_taylor3_expansion hMA_A hdA x₃ (u ∘ edge5Of j) (w ∘ edge5Of j) (v ∘ edge5Of j)).2.2.2.2
      have hvj := hv j hj
      change linForm4 x₃ F_A (v ∘ edge5Of j) = α j - rem3 j at hvj
      refine ⟨by simp [r, hj], hu_eq j hj, by rw [hlin_eq]; simp [hu_eq j hj],
        by have hwj := hw j hj; change linForm4 x₃ F_A (w ∘ edge5Of j) = -quadForm4 x₃ F_A (u ∘ edge5Of j) at hwj; linear_combination hwj,
        ?_, by simp [β, hj]⟩
      rw [hpt3, hvj]; dsimp only [rem3, Function.comp]; ring) i j₀
  have hzeq : (fun j : Fin 5 ↦ -β j / α j) = z := funext fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; simp [β, hzj0]
    · dsimp only [α]; simp only [hj, ite_false]
      have h1 : β j ≠ 0 := by dsimp only [β]; simp only [hj, ite_false]; exact hβ_ne j hj
      have h2 := hznz j hj
      field_simp [h1, h2]
  rwa [hzeq] at hc

set_option maxHeartbeats 800000 in
/-- **Complete Branch 2b Closure (`branch2b_top_proportional`)**:
For ANY unordered pair `i₀ < i₁` of `Fin 4` (all 6 pairs: `(0,1)`, `(0,2)`, `(0,3)`, `(1,2)`, `(1,3)`, `(2,3)`),
if `F_B = C c_H * (X i₀ - X i₁) * (X q₁ - X q₂)` with `c_H ≠ 0`, `supp(diagTaylor1Vec F_A) = {i₀, i₁}`,
and `βA ≠ 0`, then `topB P x₁ x₂ x₃ ∥ topA P x₁ x₂ x₃` identically on `K⁴`! -/
theorem branch2b_top_proportional [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i k : Fin 5, crossPoly4 (polyFn P) i k = 0)
    (hL : layerPoly P = 0) {x₀ x₁ x₂ x₃ : K}
    {i₀ i₁ q₁ q₂ : Fin 4} (hlt : i₀ < i₁)
    (hi0q1 : i₀ ≠ q₁) (hi0q2 : i₀ ≠ q₂) (hi1q1 : i₁ ≠ q₁) (hi1q2 : i₁ ≠ q₂) (hq12 : q₁ ≠ q₂)
    (hq1A : diagPoly4 (pderiv q₁ (topA P x₀ x₁ x₂)) = 0)
    (hq2A : diagPoly4 (pderiv q₂ (topA P x₀ x₁ x₂)) = 0)
    (ha0 : diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) i₀ ≠ 0)
    (hβA : eval (fun _ ↦ 0) (pderiv q₁ (pderiv q₂ (topA P x₀ x₁ x₂))) ≠ 0)
    {c_H : K} (hcH : c_H ≠ 0)
    (hFB : topB P x₀ x₁ x₂ = C c_H * (X i₀ - X i₁) * (X q₁ - X q₂)) :
    ∀ y w : Fin 4 → K,
      eval y (topB P x₁ x₂ x₃) * eval w (topA P x₁ x₂ x₃) =
      eval w (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) := by
  set F_A := topA P x₀ x₁ x₂
  set a := diagTaylor1Vec x₃ F_A
  have hMA_A := isMultiAffine_topA hMA x₀ x₁ x₂
  have hdA := eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂
  have hsum_all : a 0 + a 1 + a 2 + a 3 = 0 := by
    have := sum_diagTaylor1Vec_eq_zero hdA x₃; rwa [Fin.sum_univ_four] at this
  have hMA_A' := isMultiAffine_topA hMA x₁ x₂ x₃
  have hMA_B' := isMultiAffine_topB hMA x₁ x₂ x₃
  have hdA' := eval_diag_topA_eq_zero hMA hL x₁ x₂ x₃
  have hdB' := eval_diag_topB_eq_zero hMA hL x₁ x₂ x₃
  -- Normalize `(q₁, q₂)` so `q₁ < q₂` (swapping flips `c_H` to `-c_H` and keeps `βA` by `pderiv_comm_b2`!):
  have hswap : ∀ (i₀' i₁' q₁' q₂' : Fin 4), i₀' < i₁' → q₁' < q₂' →
      i₀' ≠ q₁' → i₀' ≠ q₂' → i₁' ≠ q₁' → i₁' ≠ q₂' →
      diagPoly4 (pderiv q₁' F_A) = 0 → diagPoly4 (pderiv q₂' F_A) = 0 →
      a i₀' ≠ 0 → eval (fun _ ↦ 0) (pderiv q₁' (pderiv q₂' F_A)) ≠ 0 →
      ∀ c' : K, c' ≠ 0 → topB P x₀ x₁ x₂ = C c' * (X i₀' - X i₁') * (X q₁' - X q₂') →
      ∀ y w : Fin 4 → K,
        eval y (topB P x₁ x₂ x₃) * eval w (topA P x₁ x₂ x₃) =
        eval w (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) := by
    intro i₀' i₁' q₁' q₂' hlt' hqlt' h0q1 h0q2 h1q1 h1q2 hq1' hq2' ha0' hβA' c' hc' hFB'
    have hq12' : q₁' ≠ q₂' := ne_of_lt hqlt'
    have hi01' : i₀' ≠ i₁' := ne_of_lt hlt'
    have hq1_0 : a q₁' = 0 := by have := congrArg (Polynomial.eval x₃) hq1'; simpa [eval_diagPoly4, a, diagTaylor1Vec] using this
    have hq2_0 : a q₂' = 0 := by have := congrArg (Polynomial.eval x₃) hq2'; simpa [eval_diagPoly4, a, diagTaylor1Vec] using this
    fin_cases i₀' <;> fin_cases i₁' <;> try exact absurd hlt' (by decide)
    -- Case 1: `(0, 1)`, so `{q₁', q₂'} = {2, 3}` ⇒ `q₁' = 2, q₂' = 3`!
    · have hq1e : q₁' = 2 := by fin_cases q₁' <;> fin_cases q₂' <;> simp_all
      have hq2e : q₂' = 3 := by fin_cases q₁' <;> fin_cases q₂' <;> simp_all
      subst hq1e hq2e
      have ha1 : a 1 = -a 0 := by linear_combination hsum_all - hq1_0 - hq2_0
      let u : Edge5 → K := fun e ↦ (![0, 0, 1, 2, 0, 1, 2, 3, 5, 7] : Fin 10 → K) (fin10OfEdge e)
      have hqas : ∀ j : Fin 5, quadForm4 x₃ F_A (u ∘ edge5Of j) =
          eval (fun _ ↦ 0) (pderiv 2 (pderiv 3 F_A)) * (![2, 2, 15, 12, 15] : Fin 5 → K) j := fun j ↦ by
        rw [quadForm4_eq_beta_of_eq hMA_A hdA (i₀ := 0) (i₁ := 1) (q₁ := 2) (q₂ := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq1' hq2' x₃
          (by fin_cases j <;> simp [u, edge5Of, fin10OfEdge])]
        fin_cases j <;> simp [u, edge5Of, fin10OfEdge] <;> ring
      have hrel_w (w : Edge5 → K) : m5Lin a w 0 - m5Lin a w 1 + m5Lin a w 2 = 0 := by
        simp [m5Lin, Fin.sum_univ_four, edge5Of, ha1, hq1_0, hq2_0]; ring
      have hobs0 : ∀ w : Edge5 → K, (∀ j ≠ (0 : Fin 5), m5Lin a w j = -quadForm4 x₃ F_A (u ∘ edge5Of j)) →
          m5Lin a w 0 + quadForm4 x₃ F_A (u ∘ edge5Of 0) ≠ 0 := fun w hw ↦ by
        have h1 := hw 1 (by decide); have h2 := hw 2 (by decide); have hr := hrel_w w
        rw [h1, h2] at hr
        have hm0 : m5Lin a w 0 + quadForm4 x₃ F_A (u ∘ edge5Of 0) =
            15 * eval (fun _ ↦ 0) (pderiv 2 (pderiv 3 F_A)) := by
          have q0 : quadForm4 x₃ F_A (u ∘ edge5Of 0) = eval (fun _ ↦ 0) (pderiv 2 (pderiv 3 F_A)) * 2 := hqas 0
          have q1 : quadForm4 x₃ F_A (u ∘ edge5Of 1) = eval (fun _ ↦ 0) (pderiv 2 (pderiv 3 F_A)) * 2 := hqas 1
          have q2 : quadForm4 x₃ F_A (u ∘ edge5Of 2) = eval (fun _ ↦ 0) (pderiv 2 (pderiv 3 F_A)) * 15 := hqas 2
          linear_combination hr + q0 - q1 + q2
        rw [hm0]; exact mul_ne_zero (by norm_num) hβA'
      have hobs1 : ∀ w : Edge5 → K, (∀ j ≠ (1 : Fin 5), m5Lin a w j = -quadForm4 x₃ F_A (u ∘ edge5Of j)) →
          m5Lin a w 1 + quadForm4 x₃ F_A (u ∘ edge5Of 1) ≠ 0 := fun w hw ↦ by
        have h0 := hw 0 (by decide); have h2 := hw 2 (by decide); have hr := hrel_w w
        rw [h0, h2] at hr
        have hm1 : m5Lin a w 1 + quadForm4 x₃ F_A (u ∘ edge5Of 1) =
            -15 * eval (fun _ ↦ 0) (pderiv 2 (pderiv 3 F_A)) := by
          have q0 : quadForm4 x₃ F_A (u ∘ edge5Of 0) = eval (fun _ ↦ 0) (pderiv 2 (pderiv 3 F_A)) * 2 := hqas 0
          have q1 : quadForm4 x₃ F_A (u ∘ edge5Of 1) = eval (fun _ ↦ 0) (pderiv 2 (pderiv 3 F_A)) * 2 := hqas 1
          have q2 : quadForm4 x₃ F_A (u ∘ edge5Of 2) = eval (fun _ ↦ 0) (pderiv 2 (pderiv 3 F_A)) * 15 := hqas 2
          linear_combination -hr - q0 + q1 - q2
        rw [hm1]; exact mul_ne_zero (by norm_num) hβA'
      have hsol0 : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, ∀ j ≠ (0 : Fin 5), m5Lin a w j = s j := fun s ↦ by
        let s' : Fin 5 → K := Function.update s 0 (s 1 - s 2)
        obtain ⟨w, hw⟩ := m5Lin_solve_adj01 ha0' ha1 hq1_0 hq2_0 (s := s') (by simp [s'])
        exact ⟨w, fun j hj ↦ by rw [hw]; simp [s', hj]⟩
      have hsol1 : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, ∀ j ≠ (1 : Fin 5), m5Lin a w j = s j := fun s ↦ by
        let s' : Fin 5 → K := Function.update s 1 (s 0 + s 2)
        obtain ⟨w, hw⟩ := m5Lin_solve_adj01 ha0' ha1 hq1_0 hq2_0 (s := s') (by simp [s'])
        exact ⟨w, fun j hj ↦ by rw [hw]; simp [s', hj]⟩
      exact proportional_of_two_zero_slot_01 hMA_A' hMA_B' hdA' hdB'
        (branch2b_zero_slot_of_witness hMA hcross hL hc' hi01' h0q1 h0q2 h1q1 h1q2 hq12' hq1' hq2' ha0' hβA' hFB'
          u hsol0 (fun j _ ↦ by fin_cases j <;> simp [u, edge5Of, fin10OfEdge])
          (fun j _ ↦ by fin_cases j <;> simp [u, edge5Of, fin10OfEdge] <;> norm_num)
          (fun j _ ↦ by fin_cases j <;> simp [u, edge5Of, fin10OfEdge] <;> norm_num)
          (Or.inr ⟨by simp [u, edge5Of, fin10OfEdge], hobs0⟩))
        (branch2b_zero_slot_of_witness hMA hcross hL hc' hi01' h0q1 h0q2 h1q1 h1q2 hq12' hq1' hq2' ha0' hβA' hFB'
          u hsol1 (fun j _ ↦ by fin_cases j <;> simp [u, edge5Of, fin10OfEdge])
          (fun j _ ↦ by fin_cases j <;> simp [u, edge5Of, fin10OfEdge] <;> norm_num)
          (fun j _ ↦ by fin_cases j <;> simp [u, edge5Of, fin10OfEdge] <;> norm_num)
          (Or.inr ⟨by simp [u, edge5Of, fin10OfEdge], hobs1⟩))
    -- Case 2: `(0, 2)`, so `q₁' = 1, q₂' = 3`, omit `j₀ = 0` & `j₀ = 3` via `proportional_of_two_zero_slot_03`!
    · have hq1e : q₁' = 1 := by fin_cases q₁' <;> fin_cases q₂' <;> simp_all
      have hq2e : q₂' = 3 := by fin_cases q₁' <;> fin_cases q₂' <;> simp_all
      subst hq1e hq2e
      change a 0 ≠ 0 at ha0'; change a 1 = 0 at hq1_0; change a 3 = 0 at hq2_0
      have hsurj := m5Lin_surjective_of_not_rank4 hsum_all ⟨0, ha0'⟩ (by
        intro h; rcases h with ⟨h2, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h01, _, _⟩
        · exact ha0' (by linear_combination hsum_all - hq1_0 - hq2_0 - h2)
        · exact ha0' h0
        · exact ha0' h0
        · exact ha0' (by linear_combination h01 - hq1_0))
      have hsol (j₀ : Fin 5) : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, ∀ j ≠ j₀, m5Lin a w j = s j := fun s ↦ by
        obtain ⟨w, hw⟩ := hsurj s; exact ⟨w, fun j _ ↦ congrFun hw j⟩
      let u0 : Edge5 → K := fun e ↦ (![-1, 3, 3, -3, 2, -1, -2, 3, -3, 2] : Fin 10 → K) (fin10OfEdge e)
      let u3 : Edge5 → K := fun e ↦ (![3, -3, 3, 1, -1, 3, 0, -3, 1, 3] : Fin 10 → K) (fin10OfEdge e)
      exact proportional_of_two_zero_slot_03 hMA_A' hMA_B' hdA' hdB'
        (branch2b_zero_slot_of_witness hMA hcross hL hc' hi01' h0q1 h0q2 h1q1 h1q2 hq12' hq1' hq2' ha0' hβA' hFB'
          u0 (hsol 0)
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | simp [u0, edge5Of, fin10OfEdge])
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | (simp [u0, edge5Of, fin10OfEdge] <;> norm_num))
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | (simp [u0, edge5Of, fin10OfEdge] <;> norm_num))
          (Or.inl (by simp [u0, edge5Of, fin10OfEdge] <;> norm_num)))
        (branch2b_zero_slot_of_witness hMA hcross hL hc' hi01' h0q1 h0q2 h1q1 h1q2 hq12' hq1' hq2' ha0' hβA' hFB'
          u3 (hsol 3)
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | simp [u3, edge5Of, fin10OfEdge])
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | (simp [u3, edge5Of, fin10OfEdge] <;> norm_num))
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | (simp [u3, edge5Of, fin10OfEdge] <;> norm_num))
          (Or.inl (by simp [u3, edge5Of, fin10OfEdge] <;> norm_num)))
    -- Case 3: `(0, 3)`, so `q₁' = 1, q₂' = 2`, omit `j₀ = 0` & `j₀ = 4` via `proportional_of_two_zero_slot_04`!
    · have hq1e : q₁' = 1 := by fin_cases q₁' <;> fin_cases q₂' <;> simp_all
      have hq2e : q₂' = 2 := by fin_cases q₁' <;> fin_cases q₂' <;> simp_all
      subst hq1e hq2e
      change a 0 ≠ 0 at ha0'; change a 1 = 0 at hq1_0; change a 2 = 0 at hq2_0
      have hsurj := m5Lin_surjective_of_not_rank4 hsum_all ⟨0, ha0'⟩ (by
        intro h; rcases h with ⟨_, h3⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h01, _, _⟩
        · exact ha0' (by linear_combination hsum_all - hq1_0 - hq2_0 - h3)
        · exact ha0' h0
        · exact ha0' h0
        · exact ha0' (by linear_combination h01 - hq1_0))
      have hsol (j₀ : Fin 5) : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, ∀ j ≠ j₀, m5Lin a w j = s j := fun s ↦ by
        obtain ⟨w, hw⟩ := hsurj s; exact ⟨w, fun j _ ↦ congrFun hw j⟩
      let u0 : Edge5 → K := fun e ↦ (![0, 1, 3, 3, 2, 1, 0, -2, 1, 3] : Fin 10 → K) (fin10OfEdge e)
      let u4 : Edge5 → K := fun e ↦ (![-3, 2, -1, -3, -1, 1, -3, -3, 2, -1] : Fin 10 → K) (fin10OfEdge e)
      exact proportional_of_two_zero_slot_04 hMA_A' hMA_B' hdA' hdB'
        (branch2b_zero_slot_of_witness hMA hcross hL hc' hi01' h0q1 h0q2 h1q1 h1q2 hq12' hq1' hq2' ha0' hβA' hFB'
          u0 (hsol 0)
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | simp [u0, edge5Of, fin10OfEdge])
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | (simp [u0, edge5Of, fin10OfEdge] <;> norm_num))
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | (simp [u0, edge5Of, fin10OfEdge] <;> norm_num))
          (Or.inl (by simp [u0, edge5Of, fin10OfEdge] <;> norm_num)))
        (branch2b_zero_slot_of_witness hMA hcross hL hc' hi01' h0q1 h0q2 h1q1 h1q2 hq12' hq1' hq2' ha0' hβA' hFB'
          u4 (hsol 4)
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | simp [u4, edge5Of, fin10OfEdge])
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | (simp [u4, edge5Of, fin10OfEdge] <;> norm_num))
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | (simp [u4, edge5Of, fin10OfEdge] <;> norm_num))
          (Or.inl (by simp [u4, edge5Of, fin10OfEdge] <;> norm_num)))
    -- Case 4: `adj (1, 2)`, so `q₁' = 0, q₂' = 3`! Full `(K \ {0})⁵` via `w ↦ w + λ e_{(0, 1)}` + `proportional_of_shift4_cross`!
    · have hq1e : q₁' = 0 := by fin_cases q₁' <;> fin_cases q₂' <;> simp_all
      have hq2e : q₂' = 3 := by fin_cases q₁' <;> fin_cases q₂' <;> simp_all
      subst hq1e hq2e
      have ha2 : a 2 = -a 1 := by linear_combination hsum_all - hq1_0 - hq2_0
      let u : Edge5 → K := fun e ↦ (![-1, 0, 0, -2, -2, -2, 4, -2, 4, 1] : Fin 10 → K) (fin10OfEdge e)
      have hu12 (j : Fin 5) : u (edge5Of j 1) = u (edge5Of j 2) := by fin_cases j <;> simp [u, edge5Of, fin10OfEdge]
      have hqas (j : Fin 5) : quadForm4 x₃ F_A (u ∘ edge5Of j) =
          eval (fun _ ↦ 0) (pderiv 0 (pderiv 3 F_A)) * (![2, 6, 12, 6, 18] : Fin 5 → K) j := by
        rw [quadForm4_eq_beta_of_eq hMA_A hdA (i₀ := 1) (i₁ := 2) (q₁ := 0) (q₂ := 3)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq1' hq2' x₃ (hu12 j).symm]
        fin_cases j <;> simp [u, edge5Of, fin10OfEdge] <;> ring
      -- Solve `m5Lin a w0 j = -quadForm4 x₃ F_A (u ∘ edge5Of j)` on ALL 5 faces (since `6 - 12 + 6 = 0`!)
      have hrel_q : (-quadForm4 x₃ F_A (u ∘ edge5Of 1)) - (-quadForm4 x₃ F_A (u ∘ edge5Of 2)) +
          (-quadForm4 x₃ F_A (u ∘ edge5Of 3)) = 0 := by
        rw [hqas 1, hqas 2, hqas 3]; simp; ring
      obtain ⟨w0, hw0⟩ := m5Lin_solve_adj12 hq1_0 ha0' ha2 hq2_0
        (s := fun j ↦ -quadForm4 x₃ F_A (u ∘ edge5Of j)) hrel_q
      let e01 : Edge5 → K := fun e ↦ if fin10OfEdge e = 0 then 1 else 0
      have he01_ker : m5Lin a e01 = 0 := funext fun j ↦ by
        fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, e01, edge5Of, fin10OfEdge, hq1_0, ha2, hq2_0]
      have he01_slot (j : Fin 5) : (e01 ∘ edge5Of j) =
          if j = 0 ∨ j = 1 then (fun m ↦ if m = 0 then 1 else 0) else (fun _ ↦ 0) := funext fun m ↦ by
        fin_cases j <;> fin_cases m <;> simp [e01, edge5Of, fin10OfEdge]
      -- Compute `β j` (independent of `lam`, since `e01` is 0 on slots 1 and 2 of EVERY face!):
      let β : Fin 5 → K := fun j ↦ c' * (w0 (edge5Of j 1) - w0 (edge5Of j 2)) * (u (edge5Of j 0) - u (edge5Of j 3))
      have hβ_ne (j : Fin 5) : β j ≠ 0 := by
        have hqa_ne : quadForm4 x₃ F_A (u ∘ edge5Of j) ≠ 0 := by
          rw [hqas j]; fin_cases j <;> exact mul_ne_zero hβA' (by norm_num)
        have hwd : w0 (edge5Of j 1) - w0 (edge5Of j 2) ≠ 0 := by
          intro h0
          have hwj := congrFun hw0 j
          simp only [m5Lin, Fin.sum_univ_four, hq1_0, ha2, hq2_0, zero_mul, zero_add, add_zero] at hwj
          have : a 1 * (w0 (edge5Of j 1) - w0 (edge5Of j 2)) = -quadForm4 x₃ F_A (u ∘ edge5Of j) := by linear_combination hwj
          rw [h0, mul_zero] at this; exact hqa_ne (neg_eq_zero.mp this.symm)
        have hdf : u (edge5Of j 0) - u (edge5Of j 3) ≠ 0 := by
          fin_cases j <;> (simp [u, edge5Of, fin10OfEdge] <;> norm_num)
        exact mul_ne_zero (mul_ne_zero hc' hwd) hdf
      -- Prove `topB P x₁ x₂ x₃ ∥ topA P x₁ x₂ x₃` via `proportional_of_shift4_cross` on `(K \ {0})⁵`!
      refine proportional_of_shift4_cross ?_
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := ∏ j : Fin 5, X j) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_ne_zero j) fun z hz ↦ ?_)
      simp only [map_prod, eval_X, Finset.prod_ne_zero_iff] at hz
      have hznz (j : Fin 5) : z j ≠ 0 := hz j (Finset.mem_univ _)
      let α : Fin 5 → K := fun j ↦ -β j / z j
      have hα (j : Fin 5) : α j ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hβ_ne j)) (hznz j)
      let rem0 (j : Fin 5) : K :=
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2),
          (diagShift4 x₃ F_A).coeff (sqExp4 S) * (∑ p ∈ S, u (edge5Of j p) * ∏ q ∈ S.erase p, w0 (edge5Of j q))) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 3),
          (diagShift4 x₃ F_A).coeff (sqExp4 S) * ∏ m ∈ S, u (edge5Of j m))
      -- Under `w = w0 + lam * e01`, `rem(j, lam)` shifts ONLY on faces 0 & 1; on face 1 the slope is `-βA * (u_{1,1} - u_{1,3}) = 6 * βA ≠ 0`!
      have hslope1 : -(eval (fun _ ↦ 0) (pderiv 0 (pderiv 3 F_A)) * (u (edge5Of 1 1) - u (edge5Of 1 3))) =
          6 * eval (fun _ ↦ 0) (pderiv 0 (pderiv 3 F_A)) := by
        simp [u, edge5Of, fin10OfEdge]; ring
      have hslope1_ne : (6 : K) * eval (fun _ ↦ 0) (pderiv 0 (pderiv 3 F_A)) ≠ 0 := mul_ne_zero (by norm_num) hβA'
      let lam : K := ((α 1 - rem0 1) - (α 2 - rem0 2) + (α 3 - rem0 3)) / (6 * eval (fun _ ↦ 0) (pderiv 0 (pderiv 3 F_A)))
      let w : Edge5 → K := fun e ↦ w0 e + lam * e01 e
      have hw_eq (j : Fin 5) : m5Lin a w j = -quadForm4 x₃ F_A (u ∘ edge5Of j) := by
        have hlin : m5Lin a w j = m5Lin a w0 j + lam * m5Lin a e01 j := by
          simp only [m5Lin, w, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hlin, he01_ker]; simp [congrFun hw0 j]
      let rem_w (j : Fin 5) : K :=
        (aeval (fun m : Fin 4 ↦ Polynomial.C (u (edge5Of j m)) * Polynomial.X +
          Polynomial.C (w (edge5Of j m)) * Polynomial.X ^ 2 + Polynomial.C (0 : K) * Polynomial.X ^ 3)
          (diagShift4 x₃ F_A)).coeff 3
      have hrem_eq (j : Fin 5) : rem_w j =
          if j = 0 ∨ j = 1 then rem0 j - eval (fun _ ↦ 0) (pderiv 0 (pderiv 3 F_A)) * (u (edge5Of j 1) - u (edge5Of j 3)) * lam
          else rem0 j := by
        have hpt0 := (poly_taylor3_expansion hMA_A hdA x₃ (u ∘ edge5Of j) (w0 ∘ edge5Of j) (fun _ ↦ 0)).2.2.2.2
        have hptw := (poly_taylor3_expansion hMA_A hdA x₃ (u ∘ edge5Of j) (w ∘ edge5Of j) (fun _ ↦ 0)).2.2.2.2
        have hl0 : linForm4 x₃ F_A (fun _ ↦ 0) = 0 := by simp [linForm4]
        rw [hl0, zero_add] at hpt0 hptw
        by_cases hj01 : j = 0 ∨ j = 1
        · rw [if_pos hj01]
          have hsh := coeff3_shift_slot0 hMA_A hdA hq1' hq2' x₃ (u ∘ edge5Of j) (w0 ∘ edge5Of j) (fun _ ↦ 0) (hu12 j).symm lam
          dsimp only [Function.comp] at hsh hpt0
          have hw_pt (m : Fin 4) : w0 (edge5Of j m) + (if m = 0 then lam else 0) = w (edge5Of j m) := by
            have he := congrFun (he01_slot j) m
            simp only [hj01, ↓reduceIte, Function.comp_apply] at he
            simp only [w, he]; split_ifs <;> ring
          simp only [hw_pt] at hsh
          dsimp only [rem_w, rem0]; rw [hsh, hpt0]
        · rw [if_neg hj01]
          dsimp only [Function.comp] at hpt0
          have hw_pt (m : Fin 4) : w (edge5Of j m) = w0 (edge5Of j m) := by
            have he := congrFun (he01_slot j) m
            simp only [hj01, ↓reduceIte, Function.comp_apply] at he
            simp [w, he]
          dsimp only [rem_w, rem0]; simp only [hw_pt]; exact hpt0
      have hrel_v : (α 1 - rem_w 1) - (α 2 - rem_w 2) + (α 3 - rem_w 3) = 0 := by
        rw [hrem_eq 1, hrem_eq 2, hrem_eq 3]
        simp only [or_true, ↓reduceIte, show ¬ ((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) by decide,
          show ¬ ((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) by decide]
        have hs1 : -(eval (fun _ ↦ 0) (pderiv 0 (pderiv 3 F_A)) * (u (edge5Of 1 1) - u (edge5Of 1 3)) * lam) =
            (6 * eval (fun _ ↦ 0) (pderiv 0 (pderiv 3 F_A))) * lam := by linear_combination lam * hslope1
        dsimp only [lam] at hs1 ⊢
        rw [mul_div_cancel₀ _ hslope1_ne] at hs1
        linear_combination -hs1
      obtain ⟨v, hv⟩ := m5Lin_solve_adj12 hq1_0 ha0' ha2 hq2_0 (s := fun j ↦ α j - rem_w j) hrel_v
      have hc := cubic_curve_cross_2b hMA hcross hL (x₃ := x₃) hFB' u w v (fun _ ↦ 3) α β hα (fun j ↦ Or.inr (Or.inr ⟨rfl,
        hu12 j,
        by simp only [linForm4, Fin.sum_univ_four, Function.comp_apply]
           change a 0 * u (edge5Of j 0) + a 1 * u (edge5Of j 1) + a 2 * u (edge5Of j 2) + a 3 * u (edge5Of j 3) = 0
           rw [hq1_0, ha2, hq2_0, hu12 j]; ring,
        by have h := hw_eq j; dsimp only [m5Lin] at h; dsimp only [linForm4, Function.comp]; linear_combination h,
        by have hpt := (poly_taylor3_expansion hMA_A hdA x₃ (u ∘ edge5Of j) (w ∘ edge5Of j) (v ∘ edge5Of j)).2.2.2.2
           have hpt0 := (poly_taylor3_expansion hMA_A hdA x₃ (u ∘ edge5Of j) (w ∘ edge5Of j) (fun _ ↦ 0)).2.2.2.2
           have hl0 : linForm4 x₃ F_A (fun _ ↦ 0) = 0 := by simp [linForm4]
           rw [hl0, zero_add] at hpt0
           have hvj := congrFun hv j; dsimp only [m5Lin] at hvj
           rw [hpt, add_assoc, ← hpt0]; change linForm4 x₃ F_A (v ∘ edge5Of j) + rem_w j = α j
           dsimp only [linForm4, Function.comp]; rw [hvj]; ring,
        by dsimp only [β, w]
           have he1 : e01 (edge5Of j 1) = 0 := by fin_cases j <;> simp [e01, edge5Of, fin10OfEdge]
           have he2 : e01 (edge5Of j 2) = 0 := by fin_cases j <;> simp [e01, edge5Of, fin10OfEdge]
           change c' * (w0 (edge5Of j 1) + lam * e01 (edge5Of j 1) - (w0 (edge5Of j 2) + lam * e01 (edge5Of j 2))) *
             (u (edge5Of j 0) - u (edge5Of j 3)) = _
           rw [he1, he2]; ring⟩)) 4 0
      have hzeq : (fun j : Fin 5 ↦ -β j / α j) = z := funext fun j ↦ by
        dsimp only [α]; field_simp [hβ_ne j, hznz j]
      rw [hzeq] at hc
      simp only [map_sub, map_mul, eval_rename]; exact sub_eq_zero.mpr hc
    -- Case 5: `(1, 3)`, so `q₁' = 0, q₂' = 2`, omit `j₀ = 1` & `j₀ = 4` via `proportional_of_two_zero_slot_14`!
    · have hq1e : q₁' = 0 := by fin_cases q₁' <;> fin_cases q₂' <;> simp_all
      have hq2e : q₂' = 2 := by fin_cases q₁' <;> fin_cases q₂' <;> simp_all
      subst hq1e hq2e
      change a 1 ≠ 0 at ha0'; change a 0 = 0 at hq1_0; change a 2 = 0 at hq2_0
      have hsurj := m5Lin_surjective_of_not_rank4 hsum_all ⟨1, ha0'⟩ (by
        intro h; rcases h with ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨_, h1⟩ | ⟨h01, _, _⟩
        · exact ha0' (by linear_combination hsum_all - hq1_0 - hq2_0 - h3)
        · exact ha0' (by linear_combination hsum_all - hq1_0 - hq2_0 - h3)
        · exact ha0' h1
        · exact ha0' (by linear_combination h01 - hq1_0))
      have hsol (j₀ : Fin 5) : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, ∀ j ≠ j₀, m5Lin a w j = s j := fun s ↦ by
        obtain ⟨w, hw⟩ := hsurj s; exact ⟨w, fun j _ ↦ congrFun hw j⟩
      let u1 : Edge5 → K := fun e ↦ (![1, 3, -2, 3, -2, -1, -1, 2, -2, -1] : Fin 10 → K) (fin10OfEdge e)
      let u4 : Edge5 → K := fun e ↦ (![3, 1, 2, 1, 2, -1, 2, 3, 2, -1] : Fin 10 → K) (fin10OfEdge e)
      exact proportional_of_two_zero_slot_14 hMA_A' hMA_B' hdA' hdB'
        (branch2b_zero_slot_of_witness hMA hcross hL hc' hi01' h0q1 h0q2 h1q1 h1q2 hq12' hq1' hq2' ha0' hβA' hFB'
          u1 (hsol 1)
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | simp [u1, edge5Of, fin10OfEdge])
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | (simp [u1, edge5Of, fin10OfEdge] <;> norm_num))
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | (simp [u1, edge5Of, fin10OfEdge] <;> norm_num))
          (Or.inl (by simp [u1, edge5Of, fin10OfEdge] <;> norm_num)))
        (branch2b_zero_slot_of_witness hMA hcross hL hc' hi01' h0q1 h0q2 h1q1 h1q2 hq12' hq1' hq2' ha0' hβA' hFB'
          u4 (hsol 4)
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | simp [u4, edge5Of, fin10OfEdge])
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | (simp [u4, edge5Of, fin10OfEdge] <;> norm_num))
          (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | (simp [u4, edge5Of, fin10OfEdge] <;> norm_num))
          (Or.inl (by simp [u4, edge5Of, fin10OfEdge] <;> norm_num)))
    -- Case 6: `adj (2, 3)`, so `q₁' = 0, q₂' = 1`, omit `j₀ = 3` & `j₀ = 4` via `proportional_of_two_zero_slot_34`!
    · have hq1e : q₁' = 0 := by fin_cases q₁' <;> fin_cases q₂' <;> simp_all
      have hq2e : q₂' = 1 := by fin_cases q₁' <;> fin_cases q₂' <;> simp_all
      subst hq1e hq2e
      have ha3 : a 3 = -a 2 := by linear_combination hsum_all - hq1_0 - hq2_0
      let u : Edge5 → K := fun e ↦ (![3, 5, 0, 0, 7, 1, 1, 2, 2, 2] : Fin 10 → K) (fin10OfEdge e)
      have hqas : ∀ j : Fin 5, quadForm4 x₃ F_A (u ∘ edge5Of j) =
          eval (fun _ ↦ 0) (pderiv 0 (pderiv 1 F_A)) * (![15, 12, 15, 2, 2] : Fin 5 → K) j := fun j ↦ by
        rw [quadForm4_eq_beta_of_eq hMA_A hdA (i₀ := 2) (i₁ := 3) (q₁ := 0) (q₂ := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hq1' hq2' x₃
          (by fin_cases j <;> simp [u, edge5Of, fin10OfEdge])]
        fin_cases j <;> simp [u, edge5Of, fin10OfEdge] <;> ring
      have hrel_w (w : Edge5 → K) : m5Lin a w 2 - m5Lin a w 3 + m5Lin a w 4 = 0 := by
        simp [m5Lin, Fin.sum_univ_four, edge5Of, ha3, hq1_0, hq2_0]; ring
      have hobs3 : ∀ w : Edge5 → K, (∀ j ≠ (3 : Fin 5), m5Lin a w j = -quadForm4 x₃ F_A (u ∘ edge5Of j)) →
          m5Lin a w 3 + quadForm4 x₃ F_A (u ∘ edge5Of 3) ≠ 0 := fun w hw ↦ by
        have h2 := hw 2 (by decide); have h4 := hw 4 (by decide); have hr := hrel_w w
        rw [h2, h4] at hr
        have hm3 : m5Lin a w 3 + quadForm4 x₃ F_A (u ∘ edge5Of 3) =
            -15 * eval (fun _ ↦ 0) (pderiv 0 (pderiv 1 F_A)) := by
          have q2 : quadForm4 x₃ F_A (u ∘ edge5Of 2) = eval (fun _ ↦ 0) (pderiv 0 (pderiv 1 F_A)) * 15 := hqas 2
          have q3 : quadForm4 x₃ F_A (u ∘ edge5Of 3) = eval (fun _ ↦ 0) (pderiv 0 (pderiv 1 F_A)) * 2 := hqas 3
          have q4 : quadForm4 x₃ F_A (u ∘ edge5Of 4) = eval (fun _ ↦ 0) (pderiv 0 (pderiv 1 F_A)) * 2 := hqas 4
          linear_combination -hr - q2 + q3 - q4
        rw [hm3]; exact mul_ne_zero (by norm_num) hβA'
      have hobs4 : ∀ w : Edge5 → K, (∀ j ≠ (4 : Fin 5), m5Lin a w j = -quadForm4 x₃ F_A (u ∘ edge5Of j)) →
          m5Lin a w 4 + quadForm4 x₃ F_A (u ∘ edge5Of 4) ≠ 0 := fun w hw ↦ by
        have h2 := hw 2 (by decide); have h3 := hw 3 (by decide); have hr := hrel_w w
        rw [h2, h3] at hr
        have hm4 : m5Lin a w 4 + quadForm4 x₃ F_A (u ∘ edge5Of 4) =
            15 * eval (fun _ ↦ 0) (pderiv 0 (pderiv 1 F_A)) := by
          have q2 : quadForm4 x₃ F_A (u ∘ edge5Of 2) = eval (fun _ ↦ 0) (pderiv 0 (pderiv 1 F_A)) * 15 := hqas 2
          have q3 : quadForm4 x₃ F_A (u ∘ edge5Of 3) = eval (fun _ ↦ 0) (pderiv 0 (pderiv 1 F_A)) * 2 := hqas 3
          have q4 : quadForm4 x₃ F_A (u ∘ edge5Of 4) = eval (fun _ ↦ 0) (pderiv 0 (pderiv 1 F_A)) * 2 := hqas 4
          linear_combination hr + q2 - q3 + q4
        rw [hm4]; exact mul_ne_zero (by norm_num) hβA'
      have hsol3 : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, ∀ j ≠ (3 : Fin 5), m5Lin a w j = s j := fun s ↦ by
        let s' : Fin 5 → K := Function.update s 3 (s 2 + s 4)
        obtain ⟨w, hw⟩ := m5Lin_solve_adj23 hq1_0 hq2_0 ha0' ha3 (s := s') (by simp [s'])
        exact ⟨w, fun j hj ↦ by rw [hw]; simp [s', hj]⟩
      have hsol4 : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, ∀ j ≠ (4 : Fin 5), m5Lin a w j = s j := fun s ↦ by
        let s' : Fin 5 → K := Function.update s 4 (s 3 - s 2)
        obtain ⟨w, hw⟩ := m5Lin_solve_adj23 hq1_0 hq2_0 ha0' ha3 (s := s') (by simp [s'])
        exact ⟨w, fun j hj ↦ by rw [hw]; simp [s', hj]⟩
      exact proportional_of_two_zero_slot_34 hMA_A' hMA_B' hdA' hdB'
        (branch2b_zero_slot_of_witness hMA hcross hL hc' hi01' h0q1 h0q2 h1q1 h1q2 hq12' hq1' hq2' ha0' hβA' hFB'
          u hsol3 (fun j _ ↦ by fin_cases j <;> simp [u, edge5Of, fin10OfEdge])
          (fun j _ ↦ by fin_cases j <;> simp [u, edge5Of, fin10OfEdge] <;> norm_num)
          (fun j _ ↦ by fin_cases j <;> simp [u, edge5Of, fin10OfEdge] <;> norm_num)
          (Or.inr ⟨by simp [u, edge5Of, fin10OfEdge], hobs3⟩))
        (branch2b_zero_slot_of_witness hMA hcross hL hc' hi01' h0q1 h0q2 h1q1 h1q2 hq12' hq1' hq2' ha0' hβA' hFB'
          u hsol4 (fun j _ ↦ by fin_cases j <;> simp [u, edge5Of, fin10OfEdge])
          (fun j _ ↦ by fin_cases j <;> simp [u, edge5Of, fin10OfEdge] <;> norm_num)
          (fun j _ ↦ by fin_cases j <;> simp [u, edge5Of, fin10OfEdge] <;> norm_num)
          (Or.inr ⟨by simp [u, edge5Of, fin10OfEdge], hobs4⟩))
  rcases lt_or_gt_of_ne hq12 with hqlt | hqgt
  · exact hswap i₀ i₁ q₁ q₂ hlt hqlt hi0q1 hi0q2 hi1q1 hi1q2 hq1A hq2A ha0 hβA c_H hcH hFB
  · exact hswap i₀ i₁ q₂ q₁ hlt hqgt hi0q2 hi0q1 hi1q2 hi1q1 hq2A hq1A ha0
      (by rwa [pderiv_comm_b2 q₂ q₁]) (-c_H) (neg_ne_zero.mpr hcH) (by rw [hFB, map_neg]; ring)

end Branch2bClosure

/-! ## Section 3: Master `stratum2_reduction` -/

section Stratum2Master

variable {K : Type*} [Field K]

/-- Transport of `topB ∥ topA` back across `commonTranslate c P`! -/
private theorem topProp_of_commonTranslate {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (c x₁ x₂ x₃ : K)
    (hprop : ∀ y w : Fin 4 → K,
      eval y (topB (commonTranslate c P) x₁ x₂ x₃) * eval w (topA (commonTranslate c P) x₁ x₂ x₃) =
      eval w (topB (commonTranslate c P) x₁ x₂ x₃) * eval y (topA (commonTranslate c P) x₁ x₂ x₃)) :
    ∀ y w : Fin 4 → K,
      eval y (topB P (x₁ + c) (x₂ + c) (x₃ + c)) * eval w (topA P (x₁ + c) (x₂ + c) (x₃ + c)) =
      eval w (topB P (x₁ + c) (x₂ + c) (x₃ + c)) * eval y (topA P (x₁ + c) (x₂ + c) (x₃ + c)) := by
  intro y w
  have h := hprop (fun m ↦ y m - c) (fun m ↦ w m - c)
  rw [eval_topB_commonTranslate hMA, eval_topA_commonTranslate hMA,
      eval_topB_commonTranslate hMA, eval_topA_commonTranslate hMA] at h
  have hy : (fun m ↦ y m - c + c) = y := funext fun m ↦ sub_add_cancel _ _
  have hw : (fun m ↦ w m - c + c) = w := funext fun m ↦ sub_add_cancel _ _
  rw [hy, hw] at h
  linear_combination h

/-- **Master Pointwise Stratum 2 Reduction (`stratum2_pointwise_reduction`)**:
For ANY `AllDegCandidate P` with `layerPoly P = 0` and `(1, 1)`-proportionality, at EVERY `(x₀, x₁, x₂) ∈ K³`
where `∃ x₃ m, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m ≠ 0`, ONE of the following four holds:
1. `topB P x₀ x₁ x₂ ∥ topA P x₀ x₁ x₂` identically on `K⁴`;
2. `∀ x₃ : K, topB P x₁ x₂ x₃ ∥ topA P x₁ x₂ x₃` identically on `K⁴` (from Branch 1 or Branch 2b!);
3. **Branch 2a** at `(x₀, x₁, x₂)`: `∃ i₀ < i₁, ∀ y, y i₁ = y i₀ → eval y (topA P x₀ x₁ x₂) = 0 ∧ eval y (topB P x₀ x₁ x₂) = 0`;
4. **Branch 2c** at `(x₀, x₁, x₂)`: `∃ q G α β γ δ, ... ∧ topA P x₀ x₁ x₂ = G * (C α + C β * X q) ∧ topB P x₀ x₁ x₂ = G * (C γ + C δ * X q)`. -/
theorem stratum2_pointwise_reduction [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0)
    (hprop1_all : ∀ (x₀ x₁ x₂ x₃ : K) (m₁ m₂ : Fin 4),
      diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₁ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₂ =
      diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₂ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₁)
    {x₀ x₁ x₂ : K} (hAne : ∃ (x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m ≠ 0) :
    (∀ y w : Fin 4 → K, eval y (topB P x₀ x₁ x₂) * eval w (topA P x₀ x₁ x₂) =
      eval w (topB P x₀ x₁ x₂) * eval y (topA P x₀ x₁ x₂)) ∨
    (∀ (x₃ : K) (y w : Fin 4 → K), eval y (topB P x₁ x₂ x₃) * eval w (topA P x₁ x₂ x₃) =
      eval w (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃)) ∨
    (∃ (i₀ i₁ : Fin 4), i₀ < i₁ ∧ ∀ y : Fin 4 → K, y i₁ = y i₀ →
      eval y (topA P x₀ x₁ x₂) = 0 ∧ eval y (topB P x₀ x₁ x₂) = 0) ∨
    (∃ (q : Fin 4) (G : MvPolynomial (Fin 4) K) (α β γ δ : K),
      G.degreeOf q = 0 ∧ (∀ m : Fin 4, G.degreeOf m ≤ 1) ∧ (∀ t : K, eval (fun _ ↦ t) G = 0) ∧
      G ≠ 0 ∧ topA P x₀ x₁ x₂ = G * (C α + C β * X q) ∧ topB P x₀ x₁ x₂ = G * (C γ + C δ * X q)) := by
  have hMA := h.multiAffine
  have hQ := multiAffine4_polyFn hMA
  have hcross : ∀ i k : Fin 5, crossPoly4 (polyFn P) i k = 0 := fun i k ↦
    crossPoly4_eq_zero_of_consistent5 hQ h.consistent i k
  set F_A := topA P x₀ x₁ x₂
  set F_B := topB P x₀ x₁ x₂
  have hMA_A := isMultiAffine_topA hMA x₀ x₁ x₂
  have hMA_B := isMultiAffine_topB hMA x₀ x₁ x₂
  have hdA := eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂
  have hdB := eval_diag_topB_eq_zero hMA hL x₀ x₁ x₂
  -- Helper: lift `∀ t, g.eval t ≠ 0 → topB P x₁ x₂ t ∥ topA P x₁ x₂ t` (for nonzero `g : Polynomial K`) to ALL `t : K`!
  have hlift_x3 (g : Polynomial K) (hg : g ≠ 0)
      (hopen : ∀ t : K, g.eval t ≠ 0 → ∀ y w : Fin 4 → K,
        eval y (topB P x₁ x₂ t) * eval w (topA P x₁ x₂ t) =
        eval w (topB P x₁ x₂ t) * eval y (topA P x₁ x₂ t)) :
      ∀ (t : K) (y w : Fin 4 → K),
        eval y (topB P x₁ x₂ t) * eval w (topA P x₁ x₂ t) =
        eval w (topB P x₁ x₂ t) * eval y (topA P x₁ x₂ t) := by
    intro t y w
    let profP (u : Fin 4 → K) (s : K) : Vertex 4 → Polynomial K := fun v ↦
      if Cube.weight v = 0 then Polynomial.C x₁
      else if Cube.weight v = 1 then Polynomial.C x₂
      else if Cube.weight v = 2 then Polynomial.X
      else if Cube.weight v = 3 then Polynomial.C (u (lagW3Idx v))
      else Polynomial.C s
    let pA (u : Fin 4 → K) : Polynomial K := aeval (profP u 0) (pderiv top4V P)
    let pB (u : Fin 4 → K) : Polynomial K := aeval (profP u 0) P
    have hpA_ev (u : Fin 4 → K) (s : K) : (pA u).eval s = eval u (topA P x₁ x₂ s) := by
      dsimp only [pA]; rw [eval_topA]
      have haux : ∀ (G : MvPolynomial (Vertex 4) K), (aeval (profP u 0) G).eval s =
          eval (topProfile x₁ x₂ s u 0) G := fun G ↦ by
        induction G using MvPolynomial.induction_on with
        | C a => simp [Polynomial.algebraMap_eq]
        | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
        | mul_X f₁ v h₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, h₁, eval_X, profP, topProfile]
          split_ifs <;> simp
      exact haux (pderiv top4V P)
    have hpB_ev (u : Fin 4 → K) (s : K) : (pB u).eval s = eval u (topB P x₁ x₂ s) := by
      dsimp only [pB]; rw [eval_topB]
      have haux : ∀ (G : MvPolynomial (Vertex 4) K), (aeval (profP u 0) G).eval s =
          eval (topProfile x₁ x₂ s u 0) G := fun G ↦ by
        induction G using MvPolynomial.induction_on with
        | C a => simp [Polynomial.algebraMap_eq]
        | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
        | mul_X f₁ v h₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, h₁, eval_X, profP, topProfile]
          split_ifs <;> simp
      exact haux P
    have hD0 : pB y * pA w - pB w * pA y = 0 := by
      by_contra hDne
      obtain ⟨s, hs⟩ := exists_poly_eval_ne_zero (mul_ne_zero hDne hg)
      rw [Polynomial.eval_mul] at hs
      have h1 := left_ne_zero_of_mul hs
      have h2 := right_ne_zero_of_mul hs
      apply h1
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, hpA_ev, hpB_ev]
      exact sub_eq_zero.mpr (hopen s h2 y w)
    have hev := congrArg (Polynomial.eval t) hD0
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, hpA_ev, hpB_ev] at hev
    exact sub_eq_zero.mp hev
  -- Helper: apply `branch1_top_proportional` via `commonTranslate c P` at any `(t, c, u₀)`:
  have hB1_at (t c : K) (u₀ : Fin 4 → K)
      (htA : ∃ m₀, diagTaylor1Vec t F_A m₀ ≠ 0)
      (htB : ∀ m, diagTaylor1Vec t (F_B + C c * F_A) m = 0)
      (hker : linForm4 t F_A u₀ = 0) (hQB : quadForm4 t (F_B + C c * F_A) u₀ ≠ 0) :
      ∀ y w : Fin 4 → K, eval y (topB P x₁ x₂ t) * eval w (topA P x₁ x₂ t) =
        eval w (topB P x₁ x₂ t) * eval y (topA P x₁ x₂ t) := by
    let Q := commonTranslate c P
    have hQMA : IsMultiAffine Q := fun v ↦ by
      dsimp only [Q]; rw [commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ one_ne_zero)]
      exact hMA v
    have hQcand : AllDegCandidate Q := allDegCandidate_commonTranslate c h
    have hQcross : ∀ i k : Fin 5, crossPoly4 (polyFn Q) i k = 0 := fun i k ↦
      crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hQMA) hQcand.consistent i k
    have hQL : layerPoly Q = 0 := layerPoly_commonTranslate_eq_zero c hL
    have hQA_eq (a₀ a₁ a₂ : K) : topA Q (a₀ - c) (a₁ - c) (a₂ - c) =
        aeval (fun m ↦ X m + C c) (topA P a₀ a₁ a₂) := by
      apply mv_eq_of_eval_eq; intro y
      rw [eval_topA_commonTranslate hMA, eval_aeval_eq, sub_add_cancel, sub_add_cancel, sub_add_cancel]
      congr 2; funext m; simp
    have hQB_eq (a₀ a₁ a₂ : K) : topB Q (a₀ - c) (a₁ - c) (a₂ - c) =
        aeval (fun m ↦ X m + C c) (topB P a₀ a₁ a₂ + C c * topA P a₀ a₁ a₂) := by
      apply mv_eq_of_eval_eq; intro y
      rw [eval_topB_commonTranslate hMA, eval_aeval_eq, sub_add_cancel, sub_add_cancel, sub_add_cancel]
      simp only [map_add, map_mul, eval_C, eval_X]
    have hd1_shift (G : MvPolynomial (Fin 4) K) (hGMA : ∀ m, G.degreeOf m ≤ 1) (s : K) (m : Fin 4) :
        diagTaylor1Vec (s - c) (aeval (fun i ↦ X i + C c) G) m = diagTaylor1Vec s G m := by
      have hGsh : diagShift4 (s - c) (aeval (fun i ↦ X i + C c) G) = diagShift4 s G := by
        apply mv_eq_of_eval_eq; intro u
        rw [eval_diagShift4, eval_aeval_eq, eval_diagShift4]; congr 2; funext i; simp; ring
      have h1 := coeff_diagShift4_singleton (isMultiAffine_diagShift4 hGMA c) (s - c) m
      have h2 := coeff_diagShift4_singleton hGMA s m
      have hGeq : aeval (fun i ↦ X i + C c) G = diagShift4 c G := rfl
      rw [← hGeq] at h1
      rw [← h1, hGsh, h2]
    have hMA_H : ∀ m, (F_B + C c * F_A).degreeOf m ≤ 1 := fun m ↦
      (degreeOf_add_le m _ _).trans (max_le (hMA_B m) ((degreeOf_C_mul_le _ _ _).trans (hMA_A m)))
    have hQA_d1 (s : K) (m : Fin 4) : diagTaylor1Vec (s - c) (topA Q (x₀ - c) (x₁ - c) (x₂ - c)) m =
        diagTaylor1Vec s F_A m := by rw [hQA_eq]; exact hd1_shift F_A hMA_A s m
    have hQB_d1 (s : K) (m : Fin 4) : diagTaylor1Vec (s - c) (topB Q (x₀ - c) (x₁ - c) (x₂ - c)) m =
        diagTaylor1Vec s (F_B + C c * F_A) m := by rw [hQB_eq]; exact hd1_shift (F_B + C c * F_A) hMA_H s m
    have hQprop1 : ∀ (s : K) (m₁ m₂ : Fin 4),
        diagTaylor1Vec s (topA Q (x₀ - c) (x₁ - c) (x₂ - c)) m₁ *
          diagTaylor1Vec s (topB Q (x₀ - c) (x₁ - c) (x₂ - c)) m₂ =
        diagTaylor1Vec s (topA Q (x₀ - c) (x₁ - c) (x₂ - c)) m₂ *
          diagTaylor1Vec s (topB Q (x₀ - c) (x₁ - c) (x₂ - c)) m₁ := fun s m₁ m₂ ↦ by
      have hs : s = (s + c) - c := by ring
      rw [hs, hQA_d1, hQB_d1, hQA_d1, hQB_d1]
      simp only [diagTaylor1Vec, map_add, pderiv_C_mul', map_mul, eval_C]
      have hp := hprop1_all x₀ x₁ x₂ (s + c) m₁ m₂
      dsimp only [diagTaylor1Vec] at hp
      linear_combination hp
    have hQB_quad : quadForm4 (t - c) (topB Q (x₀ - c) (x₁ - c) (x₂ - c)) u₀ =
        quadForm4 t (F_B + C c * F_A) u₀ := by
      rw [quadForm4, quadForm4]
      have hsh_eq : diagShift4 (t - c) (topB Q (x₀ - c) (x₁ - c) (x₂ - c)) = diagShift4 t (F_B + C c * F_A) := by
        apply mv_eq_of_eval_eq; intro u
        rw [eval_diagShift4, hQB_eq, eval_aeval_eq, eval_diagShift4]; congr 2; funext m; simp; ring
      rw [hsh_eq]
    have hres := branch1_top_proportional hQMA hQcross hQL (x₀ := x₀ - c) (x₁ := x₁ - c) (x₂ := x₂ - c) (x₃ := t - c)
      (by obtain ⟨m₀, hm₀⟩ := htA; exact ⟨m₀, by rw [hQA_d1]; exact hm₀⟩)
      (fun m ↦ by rw [hQB_d1]; exact htB m) hQprop1
      (u₀ := u₀) (by rw [linForm4] at hker ⊢; simpa only [hQA_d1] using hker)
      (by rw [hQB_quad]; exact hQB)
    have ht' := topProp_of_commonTranslate hMA c (x₁ - c) (x₂ - c) (t - c) hres
    rwa [sub_add_cancel, sub_add_cancel, sub_add_cancel] at ht'
  -- Check whether Branch 1 triggers at SOME `(x₃, c, u₀)`!
  by_cases hB1 : ∃ (x₃ c : K) (u₀ : Fin 4 → K),
      (∃ m₀, diagTaylor1Vec x₃ F_A m₀ ≠ 0) ∧
      (∀ m, diagTaylor1Vec x₃ (F_B + C c * F_A) m = 0) ∧
      linForm4 x₃ F_A u₀ = 0 ∧ quadForm4 x₃ (F_B + C c * F_A) u₀ ≠ 0
  · right; left
    obtain ⟨x₃, c, u₀, ⟨m₀, hm₀⟩, hB0, hker, hQB⟩ := hB1
    -- Lift `u₀` polynomially to ALL `t : K` via `u_poly(t)`!
    let p : Polynomial K := diagPoly4 (pderiv m₀ F_A)
    let q : Polynomial K := diagPoly4 (pderiv m₀ F_B)
    let uPoly : Fin 4 → Polynomial K := fun m ↦
      if m = m₀ then -(∑ r ∈ Finset.univ.erase m₀, diagPoly4 (pderiv r F_A) * Polynomial.C (u₀ r))
      else Polynomial.C (u₀ m) * p
    have huPoly_ev (t : K) : linForm4 t F_A (fun m ↦ (uPoly m).eval t) = 0 := by
      rw [linForm4, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)]
      simp only [uPoly, ↓reduceIte, Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        eval_diagPoly4, Polynomial.eval_C, p]
      have hterm : ∑ x ∈ Finset.univ.erase m₀, diagTaylor1Vec t F_A x *
          Polynomial.eval t (if x = m₀ then -(∑ r ∈ Finset.univ.erase m₀, diagPoly4 (pderiv r F_A) * Polynomial.C (u₀ r))
           else Polynomial.C (u₀ x) * diagPoly4 (pderiv m₀ F_A)) =
          diagTaylor1Vec t F_A m₀ * ∑ r ∈ Finset.univ.erase m₀, eval (fun _ ↦ t) (pderiv r F_A) * u₀ r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [if_neg (Finset.mem_erase.mp hr).1, Polynomial.eval_mul, Polynomial.eval_C, eval_diagPoly4]
        dsimp only [diagTaylor1Vec]; ring
      rw [hterm]; dsimp only [diagTaylor1Vec]; ring
    have huPoly_x3 (m : Fin 4) : (uPoly m).eval x₃ = p.eval x₃ * u₀ m := by
      by_cases hm : m = m₀
      · rw [hm]
        simp only [uPoly, ↓reduceIte, Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          eval_diagPoly4, Polynomial.eval_C, p]
        rw [linForm4, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀)] at hker
        dsimp only [diagTaylor1Vec] at hker; linear_combination -hker
      · simp only [uPoly, hm, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C]; ring
    -- Build `Qpair` explicitly from the 6 pairs of `Fin 4`:
    let Qpair (G : MvPolynomial (Fin 4) K) : Polynomial K :=
      diagPoly4 (pderiv 0 (pderiv 1 G)) * (uPoly 0 * uPoly 1) +
      diagPoly4 (pderiv 0 (pderiv 2 G)) * (uPoly 0 * uPoly 2) +
      diagPoly4 (pderiv 0 (pderiv 3 G)) * (uPoly 0 * uPoly 3) +
      diagPoly4 (pderiv 1 (pderiv 2 G)) * (uPoly 1 * uPoly 2) +
      diagPoly4 (pderiv 1 (pderiv 3 G)) * (uPoly 1 * uPoly 3) +
      diagPoly4 (pderiv 2 (pderiv 3 G)) * (uPoly 2 * uPoly 3)
    have hQpair_ev (G : MvPolynomial (Fin 4) K) (hGMA : ∀ m, G.degreeOf m ≤ 1) (t : K) :
        (Qpair G).eval t = quadForm4 t G (fun m ↦ (uPoly m).eval t) := by
      rw [quadForm4_eq_six_pairs hGMA]
      simp only [Qpair, Polynomial.eval_add, Polynomial.eval_mul, eval_diagPoly4]
    let g : Polynomial K := p * (p * Qpair F_B - q * Qpair F_A)
    have hg_ne : g ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval x₃) h0
      simp only [g, Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_sub, hQpair_ev F_B hMA_B,
        hQpair_ev F_A hMA_A] at hev
      have hp_x3 : p.eval x₃ ≠ 0 := by rwa [eval_diagPoly4]
      have hq_x3 : q.eval x₃ = -c * p.eval x₃ := by
        have hm0' := hB0 m₀
        simp only [diagTaylor1Vec, map_add, pderiv_C_mul', map_mul, eval_C] at hm0'
        simp only [p, q, eval_diagPoly4]; linear_combination hm0'
      have hquad_scale (G : MvPolynomial (Fin 4) K) (hGMA : ∀ m, G.degreeOf m ≤ 1) :
          quadForm4 x₃ G (fun m ↦ (uPoly m).eval x₃) = (p.eval x₃) ^ 2 * quadForm4 x₃ G u₀ := by
        rw [quadForm4_eq_six_pairs hGMA, quadForm4_eq_six_pairs hGMA]
        simp only [huPoly_x3]; ring
      rw [hquad_scale F_B hMA_B, hquad_scale F_A hMA_A, hq_x3] at hev
      have hcomb : quadForm4 x₃ (F_B + C c * F_A) u₀ = quadForm4 x₃ F_B u₀ + c * quadForm4 x₃ F_A u₀ := by
        have hMA_H : ∀ m, (F_B + C c * F_A).degreeOf m ≤ 1 := fun m ↦
          (degreeOf_add_le m _ _).trans (max_le (hMA_B m) ((degreeOf_C_mul_le _ _ _).trans (hMA_A m)))
        rw [quadForm4_eq_six_pairs hMA_H, quadForm4_eq_six_pairs hMA_B, quadForm4_eq_six_pairs hMA_A]
        simp only [map_add, pderiv_C_mul', map_mul, eval_C]; ring
      have hfac : (p.eval x₃) ^ 4 * quadForm4 x₃ (F_B + C c * F_A) u₀ = 0 := by
        rw [hcomb]; linear_combination hev
      exact mul_ne_zero (pow_ne_zero 4 hp_x3) hQB hfac
    refine hlift_x3 g hg_ne fun t ht ↦ ?_
    simp only [g, Polynomial.eval_mul, Polynomial.eval_sub] at ht
    have hpt : diagTaylor1Vec t F_A m₀ ≠ 0 := by
      have h1 := left_ne_zero_of_mul ht; rwa [eval_diagPoly4] at h1
    let ct : K := -diagTaylor1Vec t F_B m₀ / diagTaylor1Vec t F_A m₀
    have htB : ∀ m, diagTaylor1Vec t (F_B + C ct * F_A) m = 0 := fun m ↦ by
      simp only [diagTaylor1Vec, map_add, pderiv_C_mul', map_mul, eval_C]
      have hp := hprop1_all x₀ x₁ x₂ t m₀ m
      dsimp only [ct, diagTaylor1Vec] at hp hpt ⊢; field_simp [hpt]; linear_combination hp
    have htQB : quadForm4 t (F_B + C ct * F_A) (fun m ↦ (uPoly m).eval t) ≠ 0 := by
      have hMA_H : ∀ m, (F_B + C ct * F_A).degreeOf m ≤ 1 := fun m ↦
        (degreeOf_add_le m _ _).trans (max_le (hMA_B m) ((degreeOf_C_mul_le _ _ _).trans (hMA_A m)))
      rw [quadForm4_eq_six_pairs hMA_H]
      simp only [map_add, pderiv_C_mul', map_mul, eval_C]
      have hR := right_ne_zero_of_mul ht
      rw [hQpair_ev F_B hMA_B, hQpair_ev F_A hMA_A] at hR
      intro h0; apply hR
      have hmul : diagTaylor1Vec t F_A m₀ * (quadForm4 t F_B (fun m ↦ (uPoly m).eval t) +
          ct * quadForm4 t F_A (fun m ↦ (uPoly m).eval t)) = 0 := by
        have hsum0 : quadForm4 t F_B (fun m ↦ (uPoly m).eval t) +
            ct * quadForm4 t F_A (fun m ↦ (uPoly m).eval t) = 0 := by
          rw [quadForm4_eq_six_pairs hMA_B, quadForm4_eq_six_pairs hMA_A]; linear_combination h0
        rw [hsum0, mul_zero]
      dsimp only [ct, p, q, diagTaylor1Vec] at hmul hpt ⊢
      rw [eval_diagPoly4, eval_diagPoly4]
      field_simp [hpt] at hmul; linear_combination hmul
    exact hB1_at t ct (fun m ↦ (uPoly m).eval t) ⟨m₀, hpt⟩ htB (huPoly_ev t) htQB
  · -- Branch 2: `hnoB1` holds at EVERY `(x₃, c)` with `∃ m₀, diagTaylor1Vec x₃ F_A m₀ ≠ 0`!
    push Not at hB1
    have hnoB1 : ∀ (x₃ c : K), (∃ m₀, diagTaylor1Vec x₃ F_A m₀ ≠ 0) →
        (∀ m : Fin 4, diagTaylor1Vec x₃ (F_B + C c * F_A) m = 0) →
        ∀ u : Fin 4 → K, linForm4 x₃ F_A u = 0 → quadForm4 x₃ (F_B + C c * F_A) u = 0 :=
      fun x₃ c hA0 hB0 u hu ↦ hB1 x₃ c u hA0 hB0 hu
    -- Split by the number of zero `diagPoly4 (pderiv m F_A)`!
    have hne_any : ∃ m : Fin 4, diagPoly4 (pderiv m F_A) ≠ 0 := by
      obtain ⟨x₃, m, hm⟩ := hAne
      exact ⟨m, fun h0 ↦ hm (by have := congrArg (Polynomial.eval x₃) h0; simpa [eval_diagPoly4, diagTaylor1Vec] using this)⟩
    have hsum_poly : ∑ m : Fin 4, diagPoly4 (pderiv m F_A) = 0 := by
      apply Polynomial.funext; intro t
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero]
      simpa only [eval_diagPoly4, diagTaylor1Vec] using sum_diagTaylor1Vec_eq_zero hdA t
    by_cases h4 : ∀ m : Fin 4, diagPoly4 (pderiv m F_A) ≠ 0
    · obtain ⟨lam, hlam⟩ := supp4_exactTopProp hMA_A hMA_B hdA hdB h4 (hprop1_all x₀ x₁ x₂) hnoB1
      left; intro y w; dsimp only [F_A, F_B] at hlam ⊢
      rw [hlam]; simp only [map_mul, eval_C]; ring
    · push Not at h4; obtain ⟨q₁, hq₁⟩ := h4
      by_cases h3 : ∀ m : Fin 4, m ≠ q₁ → diagPoly4 (pderiv m F_A) ≠ 0
      · rcases supp3_normalForm hMA_A hMA_B hdA hdB hq₁ h3 (hprop1_all x₀ x₁ x₂) hnoB1 with ⟨lam, hlam⟩ | h2c
        · left; intro y w; dsimp only [F_A, F_B] at hlam ⊢
          rw [hlam]; simp only [map_mul, eval_C]; ring
        · right; right; right; exact ⟨q₁, h2c⟩
      · push Not at h3; obtain ⟨q₂, hq21, hq₂⟩ := h3
        -- Exactly 2 nonzero indices `i₀ < i₁` (since `∑ = 0` and `∃ m, ≠ 0`)!
        have hex2 : ∃ i₀ i₁ : Fin 4, i₀ < i₁ ∧ i₀ ≠ q₁ ∧ i₀ ≠ q₂ ∧ i₁ ≠ q₁ ∧ i₁ ≠ q₂ := by
          fin_cases q₁ <;> fin_cases q₂ <;> first
            | exact absurd rfl hq21
            | exact ⟨0, 1, by decide⟩ | exact ⟨0, 2, by decide⟩ | exact ⟨0, 3, by decide⟩
            | exact ⟨1, 2, by decide⟩ | exact ⟨1, 3, by decide⟩ | exact ⟨2, 3, by decide⟩
        obtain ⟨i₀, i₁, hlt, hi0q1, hi0q2, hi1q1, hi1q2⟩ := hex2
        have hi01 : i₀ ≠ i₁ := ne_of_lt hlt
        have hq12 : q₁ ≠ q₂ := hq21.symm
        have hcard4 : ({i₀, i₁, q₁, q₂} : Finset (Fin 4)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hi01, hi0q1, hi0q2]),
              Finset.card_insert_of_notMem (by simp [hi1q1, hi1q2]), Finset.card_pair hq12]
        have huniv4 : ({i₀, i₁, q₁, q₂} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simp [hcard4])
        have hi0A : diagPoly4 (pderiv i₀ F_A) ≠ 0 := by
          intro h0
          have hi1A : diagPoly4 (pderiv i₁ F_A) = 0 := by
            rw [← huniv4, Finset.sum_insert (by simp [hi01, hi0q1, hi0q2]),
                Finset.sum_insert (by simp [hi1q1, hi1q2]), Finset.sum_pair hq12, h0, hq₁, hq₂] at hsum_poly
            simpa using hsum_poly
          obtain ⟨m, hm⟩ := hne_any
          have hm4 : m ∈ ({i₀, i₁, q₁, q₂} : Finset (Fin 4)) := by rw [huniv4]; exact Finset.mem_univ m
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm4
          rcases hm4 with rfl | rfl | rfl | rfl <;> exact hm (by assumption)
        rcases supp2_normalForm hMA_A hMA_B hdA hdB hi01 hi0q1 hi0q2 hi1q1 hi1q2 hq12 hi0A hq₁ hq₂
            (hprop1_all x₀ x₁ x₂) hnoB1 with ⟨lam, hlam⟩ | ⟨G_A, G_B, _, _, _, _, hFA, hFB⟩ | ⟨lam, c_H, hcH, hβA, hH⟩
        · left; intro y w; dsimp only [F_A, F_B] at hlam ⊢
          rw [hlam]; simp only [map_mul, eval_C]; ring
        · right; right; left
          refine ⟨i₀, i₁, hlt, fun y hy ↦
            ⟨by dsimp only [F_A]; rw [hFA]; simp [hy], by dsimp only [F_B]; rw [hFB]; simp [hy]⟩⟩
        · -- Branch 2b! Apply `branch2b_top_proportional` on `Q = commonTranslate (-lam) P` for ALL `t` with `d1_A(t, i₀) ≠ 0`, then lift!
          right; left
          refine hlift_x3 (diagPoly4 (pderiv i₀ F_A)) hi0A fun t ht ↦ ?_
          rw [eval_diagPoly4] at ht
          let Q := commonTranslate (-lam) P
          have hQMA : IsMultiAffine Q := fun v ↦ by
            dsimp only [Q]; rw [commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ -lam) (fun _ ↦ one_ne_zero)]
            exact hMA v
          have hQcand : AllDegCandidate Q := allDegCandidate_commonTranslate (-lam) h
          have hQcross : ∀ i k : Fin 5, crossPoly4 (polyFn Q) i k = 0 := fun i k ↦
            crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hQMA) hQcand.consistent i k
          have hQL : layerPoly Q = 0 := layerPoly_commonTranslate_eq_zero (-lam) hL
          have hQA_eq : topA Q (x₀ + lam) (x₁ + lam) (x₂ + lam) =
              aeval (fun m ↦ X m + C (-lam)) F_A := by
            apply mv_eq_of_eval_eq; intro y
            rw [eval_topA_commonTranslate hMA, eval_aeval_eq, add_neg_cancel_right, add_neg_cancel_right, add_neg_cancel_right]
            congr 2; funext m; simp
          have hQB_eq : topB Q (x₀ + lam) (x₁ + lam) (x₂ + lam) =
              C c_H * (X i₀ - X i₁) * (X q₁ - X q₂) := by
            apply mv_eq_of_eval_eq; intro y
            rw [eval_topB_commonTranslate hMA, add_neg_cancel_right, add_neg_cancel_right, add_neg_cancel_right]
            have h1 := congrArg (eval (fun m ↦ y m + -lam)) hH
            simp only [map_sub, map_mul, eval_C, eval_X] at h1 ⊢
            linear_combination h1
          have hd1_sh (s : K) (m : Fin 4) :
              diagTaylor1Vec (s + lam) (topA Q (x₀ + lam) (x₁ + lam) (x₂ + lam)) m = diagTaylor1Vec s F_A m := by
            have hsh : diagShift4 (s + lam) (topA Q (x₀ + lam) (x₁ + lam) (x₂ + lam)) = diagShift4 s F_A := by
              apply mv_eq_of_eval_eq; intro u
              rw [eval_diagShift4, hQA_eq, eval_aeval_eq, eval_diagShift4]; congr 2; funext m; simp; ring
            rw [← coeff_diagShift4_singleton (isMultiAffine_topA hQMA _ _ _) (s + lam) m, hsh,
                coeff_diagShift4_singleton hMA_A s m]
          have hq1Q : diagPoly4 (pderiv q₁ (topA Q (x₀ + lam) (x₁ + lam) (x₂ + lam))) = 0 := by
            apply Polynomial.funext; intro s
            rw [eval_diagPoly4, Polynomial.eval_zero]
            have hs : s = (s - lam) + lam := by ring
            rw [hs]; change diagTaylor1Vec ((s - lam) + lam) _ q₁ = 0; rw [hd1_sh]
            have := congrArg (Polynomial.eval (s - lam)) hq₁; simpa [eval_diagPoly4, diagTaylor1Vec] using this
          have hq2Q : diagPoly4 (pderiv q₂ (topA Q (x₀ + lam) (x₁ + lam) (x₂ + lam))) = 0 := by
            apply Polynomial.funext; intro s
            rw [eval_diagPoly4, Polynomial.eval_zero]
            have hs : s = (s - lam) + lam := by ring
            rw [hs]; change diagTaylor1Vec ((s - lam) + lam) _ q₂ = 0; rw [hd1_sh]
            have := congrArg (Polynomial.eval (s - lam)) hq₂; simpa [eval_diagPoly4, diagTaylor1Vec] using this
          have hβQ : eval (fun _ ↦ 0) (pderiv q₁ (pderiv q₂ (topA Q (x₀ + lam) (x₁ + lam) (x₂ + lam)))) ≠ 0 := by
            have hsh : diagShift4 (0 : K) (topA Q (x₀ + lam) (x₁ + lam) (x₂ + lam)) = diagShift4 (-lam) F_A := by
              apply mv_eq_of_eval_eq; intro u
              rw [eval_diagShift4, hQA_eq, eval_aeval_eq, eval_diagShift4]; congr 2; funext m; simp
            rw [← coeff_diagShift4_pair (isMultiAffine_topA hQMA _ _ _) 0 hq12, hsh,
                coeff_diagShift4_pair hMA_A (-lam) hq12]
            rw [(supp2_restr_eq_beta hMA_A hdA hi01 hi0q1 hi0q2 hi1q1 hi1q2 hq12 hq₁ hq₂).1 (-lam)]
            exact hβA
          have hres := branch2b_top_proportional hQMA hQcross hQL
            (x₀ := x₀ + lam) (x₁ := x₁ + lam) (x₂ := x₂ + lam) (x₃ := t + lam)
            hlt hi0q1 hi0q2 hi1q1 hi1q2 hq12 hq1Q hq2Q (by rw [hd1_sh]; exact ht) hβQ hcH hQB_eq
          have ht' := topProp_of_commonTranslate hMA (-lam) (x₁ + lam) (x₂ + lam) (t + lam) hres
          rwa [add_neg_cancel_right, add_neg_cancel_right, add_neg_cancel_right] at ht'

/-- Helper: partial derivative of `topA P x₀ x₁ x₂` (resp. `topB P x₀ x₁ x₂`) at `m : Fin 4`
equals evaluating `pderiv (lagW3 m) (pderiv top4V P)` (resp. `pderiv (lagW3 m) P`) at `topProfile`! -/
private lemma eval_pderiv_topA {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) (m : Fin 4) :
    eval y (pderiv m (topA P x₀ x₁ x₂)) = eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) (pderiv top4V P)) := by
  have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ m) y 1
  simp only [eval_topA] at h1
  have hMA' : (pderiv top4V P).degreeOf (lagW3 m) ≤ 1 := by
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
    have hmP : d + Finsupp.single top4V 1 ∈ P.support := by
      rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
    calc d (lagW3 m) ≤ (d + Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) (lagW3 m) := by
          rw [Finsupp.add_apply]; exact Nat.le_add_right _ _
      _ ≤ P.degreeOf (lagW3 m) := monomial_le_degreeOf (lagW3 m) hmP
      _ ≤ 1 := hMA (lagW3 m)
  have g1 := eval_update_of_degreeOf_le_one hMA' (topProfile x₀ x₁ x₂ y 0) 1
  have hwl3 : Cube.weight (lagW3 m) = 3 := by fin_cases m <;> decide
  have hp (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
      Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
    funext v; by_cases hv : v = lagW3 m
    · subst hv; simp [topProfile, hwl3, lagW3Idx_lagW3]
    · simp only [Function.update_of_ne hv, topProfile]
      split_ifs with h0' h1' h2' h3'
      · rfl
      · rfl
      · rfl
      · have hne : lagW3Idx v ≠ m := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
        exact Function.update_of_ne hne c y
      · rfl
  rw [hp 1, hp 0] at h1
  linear_combination -h1 + g1

private lemma eval_pderiv_topB {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) (m : Fin 4) :
    eval y (pderiv m (topB P x₀ x₁ x₂)) = eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) P) := by
  have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topB hMA x₀ x₁ x₂ m) y 1
  simp only [eval_topB] at h1
  have g1 := eval_update_of_degreeOf_le_one (hMA (lagW3 m)) (topProfile x₀ x₁ x₂ y 0) 1
  have hwl3 : Cube.weight (lagW3 m) = 3 := by fin_cases m <;> decide
  have hp (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
      Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
    funext v; by_cases hv : v = lagW3 m
    · subst hv; simp [topProfile, hwl3, lagW3Idx_lagW3]
    · simp only [Function.update_of_ne hv, topProfile]
      split_ifs with h0' h1' h2' h3'
      · rfl
      · rfl
      · rfl
      · have hne : lagW3Idx v ≠ m := fun he ↦ hv (by rw [← he, lagW3_lagW3Idx h3'])
        exact Function.update_of_ne hne c y
      · rfl
  rw [hp 1, hp 0] at h1
  linear_combination -h1 + g1

/-- **Global Stratum 2 Reduction (`stratum2_exists_topOmega_eq_zero`)**:
Every Stratum-2 `AllDegCandidate P` with `layerPoly P = 0` has a SINGLE uniform slot `m : Fin 4`
such that `∂_m (topA P x₀ x₁ x₂) ≢ 0` AND the top-layer Wronskian
`Ω_m(topA, topB) := ∂_m(topA) * topB - ∂_m(topB) * topA` vanishes identically on ALL of `K³ × K⁴`! -/
theorem stratum2_exists_topOmega_eq_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0)
    (hAne : ∃ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m ≠ 0)
    (hprop1_all : ∀ (x₀ x₁ x₂ x₃ : K) (m₁ m₂ : Fin 4),
      diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₁ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₂ =
      diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₂ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₁) :
    ∃ m : Fin 4,
      (∃ (x₀ x₁ x₂ : K), pderiv m (topA P x₀ x₁ x₂) ≠ 0) ∧
      (∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K),
        eval y (pderiv m (topA P x₀ x₁ x₂)) * eval y (topB P x₀ x₁ x₂) =
        eval y (pderiv m (topB P x₀ x₁ x₂)) * eval y (topA P x₀ x₁ x₂)) := by
  classical
  have hMA := h.multiAffine
  let sub7 : Vertex 4 → MvPolynomial (Fin 7) K := fun v ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then X ⟨3 + (lagW3Idx v).1, by omega⟩
    else 0
  have hsub7_ev (v : Fin 7 → K) (G : MvPolynomial (Vertex 4) K) :
      eval v (aeval sub7 G) = eval (topProfile (v 0) (v 1) (v 2) (fun m ↦ v ⟨3 + m.1, by omega⟩) 0) G := by
    rw [eval_aeval_eq]; congr 2; funext u; dsimp only [sub7, topProfile]
    split_ifs <;> simp
  let om7 (m : Fin 4) : MvPolynomial (Fin 7) K :=
    aeval sub7 (pderiv (lagW3 m) (pderiv top4V P)) * aeval sub7 P -
    aeval sub7 (pderiv (lagW3 m) P) * aeval sub7 (pderiv top4V P)
  have hom7_ev (m : Fin 4) (v : Fin 7 → K) :
      eval v (om7 m) =
        eval (fun r ↦ v ⟨3 + r.1, by omega⟩) (pderiv m (topA P (v 0) (v 1) (v 2))) *
          eval (fun r ↦ v ⟨3 + r.1, by omega⟩) (topB P (v 0) (v 1) (v 2)) -
        eval (fun r ↦ v ⟨3 + r.1, by omega⟩) (pderiv m (topB P (v 0) (v 1) (v 2))) *
          eval (fun r ↦ v ⟨3 + r.1, by omega⟩) (topA P (v 0) (v 1) (v 2)) := by
    dsimp only [om7]; simp only [map_sub, map_mul, hsub7_ev, eval_pderiv_topA hMA, eval_pderiv_topB hMA,
      eval_topA, eval_topB]
  let S : Finset (Fin 4) := Finset.univ.filter (fun m ↦ ∃ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) ≠ 0)
  obtain ⟨x₀₀, x₁₀, x₂₀, x₃₀, m₀, hm₀⟩ := hAne
  have hm₀S : m₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀₀, x₁₀, x₂₀, fun h0 ↦ by
    apply hm₀; dsimp only [diagTaylor1Vec]; rw [h0, map_zero]⟩
  by_contra hnone; push Not at hnone
  have hom_ne : ∀ m ∈ S, om7 m ≠ 0 := fun m hm h0 ↦ by
    obtain ⟨x₀', x₁', x₂', hx'⟩ := (Finset.mem_filter.mp hm).2
    obtain ⟨a₀, a₁, a₂, y, hne⟩ := hnone m ⟨x₀', x₁', x₂', hx'⟩
    let v : Fin 7 → K := fun i ↦
      if i.1 = 0 then a₀ else if i.1 = 1 then a₁ else if i.1 = 2 then a₂ else y ⟨i.1 - 3, by omega⟩
    have hev := congrArg (eval v) h0
    rw [map_zero, hom7_ev] at hev
    have hv0 : v 0 = a₀ := rfl
    have hv1 : v 1 = a₁ := rfl
    have hv2 : v 2 = a₂ := rfl
    have hvy : (fun r : Fin 4 ↦ v ⟨3 + r.1, by omega⟩) = y := funext fun r ↦ by
      dsimp only [v]; split_ifs <;> try omega
      congr 1; ext; simp
    rw [hv0, hv1, hv2, hvy] at hev
    exact hne (sub_eq_zero.mp hev)
  -- Build the 4-variable polynomial for `diagTaylor1Vec (X 3) (topA P (X 0) (X 1) (X 2)) m₀`:
  let sub4 : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then X 3
    else 0
  let d1P : MvPolynomial (Fin 4) K := aeval sub4 (pderiv (lagW3 m₀) (pderiv top4V P))
  have hd1P_ev (v : Fin 4 → K) : eval v d1P = diagTaylor1Vec (v 3) (topA P (v 0) (v 1) (v 2)) m₀ := by
    dsimp only [d1P, diagTaylor1Vec]; rw [eval_pderiv_topA hMA, eval_aeval_eq]
    congr 2; funext u; dsimp only [sub4, topProfile]; split_ifs <;> simp
  have hd1P_ne : d1P ≠ 0 := fun h0 ↦ hm₀ (by
    have := congrArg (eval ![x₀₀, x₁₀, x₂₀, x₃₀]) h0
    rw [map_zero, hd1P_ev] at this; simpa using this)
  -- Embed into `Fin 25`: `0..2 = x₀,x₁,x₂`, `3 = x₃`, `4 = x₃'`, `5+4m..8+4m = y_m`, `21..24 = y_shift`:
  let embD1 : Fin 4 → Fin 25 := fun i ↦ ⟨i.1, by omega⟩
  let embM (m : Fin 4) : Fin 7 → Fin 25 := fun i ↦
    if i.1 < 3 then ⟨i.1, by omega⟩ else ⟨5 + 4 * m.1 + (i.1 - 3), by omega⟩
  let embSh : Fin 7 → Fin 25 := fun i ↦
    if i.1 = 0 then ⟨1, by omega⟩
    else if i.1 = 1 then ⟨2, by omega⟩
    else if i.1 = 2 then ⟨4, by omega⟩
    else ⟨21 + (i.1 - 3), by omega⟩
  have hinjD1 : Function.Injective embD1 := fun a b h ↦ Fin.ext (by simpa [embD1] using congrArg Fin.val h)
  have hinjM (m : Fin 4) : Function.Injective (embM m) := by revert m; decide
  have hinjSh : Function.Injective embSh := by decide
  let bigProd : MvPolynomial (Fin 25) K :=
    rename embD1 d1P * rename embSh (om7 m₀) * ∏ m ∈ S, rename (embM m) (om7 m)
  have hbig_ne : bigProd ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_)
    · intro h0; exact hd1P_ne (MvPolynomial.rename_injective embD1 hinjD1 (by simpa using h0))
    · intro h0; exact hom_ne m₀ hm₀S (MvPolynomial.rename_injective embSh hinjSh (by simpa using h0))
    · intro h0; exact hom_ne m hm (MvPolynomial.rename_injective (embM m) (hinjM m) (by simpa using h0))
  obtain ⟨v, hv⟩ := CubeType.exists_eval_ne_zero_iff.mpr hbig_ne
  simp only [bigProd, map_mul, map_prod, eval_rename] at hv
  have hvD1 : diagTaylor1Vec (v 3) (topA P (v 0) (v 1) (v 2)) m₀ ≠ 0 := by
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hv)
    rwa [hd1P_ev] at h1
  have hvSh : eval (v ∘ embSh) (om7 m₀) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hv)
  have hvM (m : Fin 4) (hm : m ∈ S) : eval (v ∘ embM m) (om7 m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hv) m hm
  have h012 (q : Fin 4) : (v ∘ embM q) 0 = v 0 ∧ (v ∘ embM q) 1 = v 1 ∧ (v ∘ embM q) 2 = v 2 := ⟨rfl, rfl, rfl⟩
  have hkill_prop (a₀ a₁ a₂ : K) (y : Fin 4 → K) (m : Fin 4)
      (hpr : ∀ u w : Fin 4 → K, eval u (topB P a₀ a₁ a₂) * eval w (topA P a₀ a₁ a₂) =
        eval w (topB P a₀ a₁ a₂) * eval u (topA P a₀ a₁ a₂)) :
      eval y (pderiv m (topA P a₀ a₁ a₂)) * eval y (topB P a₀ a₁ a₂) -
      eval y (pderiv m (topB P a₀ a₁ a₂)) * eval y (topA P a₀ a₁ a₂) = 0 := by
    have hA1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA a₀ a₁ a₂ m) y 1
    have hA0 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA a₀ a₁ a₂ m) y 0
    have hB1 := eval_update_of_degreeOf_le_one (isMultiAffine_topB hMA a₀ a₁ a₂ m) y 1
    have hB0 := eval_update_of_degreeOf_le_one (isMultiAffine_topB hMA a₀ a₁ a₂ m) y 0
    have h1 := hpr (Function.update y m 1) y
    have h0 := hpr (Function.update y m 0) y
    linear_combination -eval y (topB P a₀ a₁ a₂) * (hA1 - hA0) + eval y (topA P a₀ a₁ a₂) * (hB1 - hB0) - h1 + h0
  rcases stratum2_pointwise_reduction h hL hprop1_all ⟨v 3, m₀, hvD1⟩ with hC1 | hC2 | hC3 | hC4
  · apply hvM m₀ hm₀S; rw [hom7_ev, (h012 m₀).1, (h012 m₀).2.1, (h012 m₀).2.2]
    exact hkill_prop (v 0) (v 1) (v 2) _ m₀ hC1
  · apply hvSh; rw [hom7_ev]
    exact hkill_prop (v 1) (v 2) (v 4) _ m₀ (hC2 (v 4))
  · obtain ⟨i₀, i₁, hlt, hvan⟩ := hC3
    obtain ⟨G_A, hGA0, _, _, hFA⟩ := eq_sub_mul_of_vanish_eq (isMultiAffine_topA hMA (v 0) (v 1) (v 2))
      (ne_of_lt hlt) (fun y hy ↦ (hvan y hy).1)
    obtain ⟨G_B, hGB0, _, _, hFB⟩ := eq_sub_mul_of_vanish_eq (isMultiAffine_topB hMA (v 0) (v 1) (v 2))
      (ne_of_lt hlt) (fun y hy ↦ (hvan y hy).2)
    have hpdA : pderiv i₀ (topA P (v 0) (v 1) (v 2)) = G_A := by
      rw [hFA, Derivation.leibniz, map_sub, pderiv_X, pderiv_X]
      have h0 : pderiv i₀ G_A = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; omega)
      simp [(ne_of_lt hlt).symm, h0]
    have hpdB : pderiv i₀ (topB P (v 0) (v 1) (v 2)) = G_B := by
      rw [hFB, Derivation.leibniz, map_sub, pderiv_X, pderiv_X]
      have h0 : pderiv i₀ G_B = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; omega)
      simp [(ne_of_lt hlt).symm, h0]
    have hGA_ne : G_A ≠ 0 := fun h0 ↦ hvD1 (by
      dsimp only [diagTaylor1Vec]; rw [hFA, h0, mul_zero, map_zero, map_zero])
    have hi0S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v 0, v 1, v 2, by rw [hpdA]; exact hGA_ne⟩
    apply hvM i₀ hi0S; rw [hom7_ev, (h012 i₀).1, (h012 i₀).2.1, (h012 i₀).2.2, hpdA, hpdB, hFA, hFB]
    simp only [map_mul, map_sub, eval_X]; ring
  · obtain ⟨q, G, α, β, γ, δ, hGq, hGMA, hGdiag, hGne, hFA, hFB⟩ := hC4
    have hlin_ne : C α + C β * X q ≠ 0 := fun h0 ↦ hvD1 (by
      dsimp only [diagTaylor1Vec]; rw [hFA, h0, mul_zero, map_zero, map_zero])
    have hex_m : ∃ m : Fin 4, m ≠ q ∧ pderiv m G ≠ 0 := by
      by_contra hall; push Not at hall
      apply hGne
      apply mv_eq_of_eval_eq; intro y; rw [map_zero]
      have hupd (m : Fin 4) (u : Fin 4 → K) : eval (Function.update u m 0) G = eval u G := by
        by_cases hmq : m = q
        · subst hmq; exact eval_update_of_deg0 hGq u 0
        · have hp0 := hall m hmq
          have u1 := eval_update_of_degreeOf_le_one (hGMA m) u 0
          have u2 := eval_update_of_degreeOf_le_one (hGMA m) u (u m)
          rw [Function.update_eq_self] at u2; rw [hp0, map_zero, mul_zero, zero_add] at u1 u2; rw [u1, ← u2]
      have h0eq : Function.update (Function.update (Function.update (Function.update y 0 0) 1 0) 2 0) 3 0 =
          fun _ ↦ 0 := funext fun m ↦ by fin_cases m <;> simp
      rw [← hupd 0 y, ← hupd 1 _, ← hupd 2 _, ← hupd 3 _, h0eq, hGdiag 0]
    obtain ⟨m, hmq, hmG⟩ := hex_m
    have hpdA : pderiv m (topA P (v 0) (v 1) (v 2)) = pderiv m G * (C α + C β * X q) := by
      rw [hFA, Derivation.leibniz, map_add, pderiv_C, pderiv_C_mul', pderiv_X]
      simp [hmq.symm, smul_eq_mul, mul_comm]
    have hpdB : pderiv m (topB P (v 0) (v 1) (v 2)) = pderiv m G * (C γ + C δ * X q) := by
      rw [hFB, Derivation.leibniz, map_add, pderiv_C, pderiv_C_mul', pderiv_X]
      simp [hmq.symm, smul_eq_mul, mul_comm]
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v 0, v 1, v 2, by
      rw [hpdA]; exact mul_ne_zero hmG hlin_ne⟩
    apply hvM m hmS; rw [hom7_ev, (h012 m).1, (h012 m).2.1, (h012 m).2.2, hpdA, hpdB, hFA, hFB]
    simp only [map_mul]; ring

end Stratum2Master

end IntegrableSystems.BHCC.GlobalO1LevelProp
