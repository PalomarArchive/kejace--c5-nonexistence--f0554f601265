module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaClosure

/-!
# Pure-Kernel Bézout Unbounded-Pole Engine for Leaf `(α)` (`d ≤ 16`)

This module connects `BezoutPole` (`not_isCoprime_of_series_no_pole`), `LeafAlphaKill`
(`dvd_linear_step_of_b0_zero`, `eval_omega6Poly_rank1`, `not_omega6W2_dvd_both_topAB`), and
`LeafAlphaClosure` (`exists_ratio_of_wronskianAlphaBeta_eq_zero`) into a pure-kernel
**Linear Bézout Pole Divisibility Theorem** for Leaf `(α)`:

1. **`clearedUpper1` & `upperA4_one_expand` / `upperB4_one_expand`:**
   Exact polynomial decomposition of `upperA4 (polyFn P) 1` and `upperB4 (polyFn P) 1` linearly in
   `(lowerA4 (polyFn P) 0, lowerB4 (polyFn P) 0)`, yielding the exact cross-identity
   `M * (lowerB4 0 + c * lowerA4 0) = N * lowerA4 0` in `MvPolynomial (InitialVertex 4) K`.
2. **`leafAlpha_linear_pole_divisibility`:**
   Specializing to the 1-parameter `W₁`-perturbation `W₁(Q₅) = (u₀, x₁ + t, x₁, x₁, x₁)` and
   applying `dvd_linear_step_of_b0_zero` with the prime cubic `p = rename (lowerInitSub 0) omega6W2`:
   for EVERY `AllDegCandidate P` in Leaf `(α)` and EVERY `(x₀, x₁, c)` with `α(x₀, x₁, ·) ≠ 0`
   and `β(x₀, x₁, ·) = -c · α(x₀, x₁, ·)`, EITHER:
   - `p ∣ M₀` (the `t = 0` coefficient of `M`), OR
   - `wronskianSub P ⟨lagW3 0, _⟩` vanishes identically on `{W₀ = x₀, W₁ = (u₀, x₁, x₁, x₁)}`, OR
   - `omega6W2` DIVIDES BOTH `aeval (w1ConstSub x₀ x₁) (pderiv lagW1_0 (topASub P))` AND
     `aeval (w1ConstSub x₀ x₁) (pderiv lagW1_0 (topBSub P))`!
3. **`vanish_of_eval_rank1_triple` & `eval_omega6Poly_rank1_01`:**
   The zero-square-root 3-variable multiaffine faithfulness lemma on `(a*b, a*c, b*c)` and the
   exact rank-1 slice `![a, b, c, a*b, a*c, b*c] ∈ V(Ω₆)` used to analyze `p ∣ M₀`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

section LeafAlphaBezout

variable {K : Type*} [Field K]

/-- Weight-1 vertex `![true, false, false, false]` in `NonTop4`. -/
def lagW1_0 : NonTop4 := ⟨![true, false, false, false], by decide⟩

/-- Weight-0 vertex `![false, false, false, false]` in `NonTop4`. -/
def v0Sub : NonTop4 := ⟨![false, false, false, false], by decide⟩

/-- Weight-3 vertex `lagW3 0` in `NonTop4`. -/
def w3_0Sub : NonTop4 := ⟨lagW3 0, lagW3_ne_top4V 0⟩

/-- Profile on `NonTop4` with `W₀ = x₀`, `W₁ = (u₀, x₁, x₁, x₁)`, `W₂ = w`, `W₃ = y`. -/
def w1OneFreeProfile (x₀ x₁ u₀ : K) (w : Fin 6 → K) (y : Fin 4 → K) (v : NonTop4) : K :=
  if Cube.weight v.1 = 0 then x₀
  else if v = lagW1_0 then u₀
  else if Cube.weight v.1 = 1 then x₁
  else if Cube.weight v.1 = 2 then w (lagW2Idx v.1)
  else y (lagW3Idx v.1)

/-- Polynomial substitution on `NonTop4` setting `W₀ = x₀`, `W₁ = x₁⁴`, and keeping `W₂, W₃` free. -/
noncomputable def w1ConstSub (x₀ x₁ : K) (v : NonTop4) : MvPolynomial NonTop4 K :=
  if Cube.weight v.1 = 0 then C x₀
  else if Cube.weight v.1 = 1 then C x₁
  else X v

/-- Rank-1 slice `![a, b, c, a*b, a*c, b*c] ∈ V(Ω₆)` over ANY field `K`. -/
theorem eval_omega6Poly_rank1_01 (a b c : K) :
    eval ![a, b, c, a * b, a * c, b * c] (omega6Poly (K := K)) = 0 := by
  have h := eval_omega6Poly_rank1 (0 : K) ![1, a, b, c]
  simpa using h

/-- **Zero-Square-Root 3-Variable Multiaffine Faithfulness (`vanish_of_eval_rank1_triple`):**
Over ANY infinite field `K`, if a multiaffine polynomial `G : MvPolynomial (Fin 3) K` vanishes on
`(a * b, a * c, b * c)` for all `a b c : K`, then `G = 0`! -/
theorem vanish_of_eval_rank1_triple [Infinite K] {G : MvPolynomial (Fin 3) K}
    (hG : ∀ i : Fin 3, G.degreeOf i ≤ 1)
    (hv : ∀ a b c : K, eval ![a * b, a * c, b * c] G = 0) : G = 0 := by
  let H : MvPolynomial (Fin 3) K := aeval ![X 0 * X 1, X 0 * X 2, X 1 * X 2] G
  have hH0 : H = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun s _ ↦ by
      dsimp only [H]; rw [eval_aeval_eq]
      have hfn : (fun i : Fin 3 ↦ MvPolynomial.eval s
          ((![X 0 * X 1, X 0 * X 2, X 1 * X 2] : Fin 3 → MvPolynomial (Fin 3) K) i)) =
          ![s 0 * s 1, s 0 * s 2, s 1 * s 2] := by funext i; fin_cases i <;> simp
      rw [hfn]; exact hv (s 0) (s 1) (s 2)
  ext d
  rw [AddMonoidAlgebra.coeff_zero]
  by_cases hd : ∀ i : Fin 3, d i ≤ 1
  · let target : Fin 3 →₀ ℕ :=
      Finsupp.single 0 (d 0 + d 1) + Finsupp.single 1 (d 0 + d 2) + Finsupp.single 2 (d 1 + d 2)
    have hc0 : H.coeff target = 0 := by rw [hH0, AddMonoidAlgebra.coeff_zero]; rfl
    have hHsum : H = ∑ m ∈ G.support, C (G.coeff m) *
        monomial (Finsupp.single 0 (m 0 + m 1) + Finsupp.single 1 (m 0 + m 2) + Finsupp.single 2 (m 1 + m 2)) 1 := by
      dsimp only [H]
      conv_lhs => rw [G.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
      congr 1
      have hprod3 : (∏ x ∈ m.support, (aeval (![X 0 * X 1, X 0 * X 2, X 1 * X 2] : Fin 3 → MvPolynomial (Fin 3) K)
          (X x : MvPolynomial (Fin 3) K)) ^ m x) =
          ((X 0 * X 1 : MvPolynomial (Fin 3) K) ^ m 0) * ((X 0 * X 2 : MvPolynomial (Fin 3) K) ^ m 1) *
            ((X 1 * X 2 : MvPolynomial (Fin 3) K) ^ m 2) := by
        rw [Finset.prod_subset (Finset.subset_univ m.support) (fun x _ hx ↦ by
          have hx0 : m x = 0 := Finsupp.notMem_support_iff.mp hx
          simp only [hx0, pow_zero])]
        rw [Fin.prod_univ_three]; simp
      simp_rw [map_pow]
      rw [hprod3, mul_pow, mul_pow, mul_pow]
      have hmon : (X 0 : MvPolynomial (Fin 3) K) ^ m 0 * X 1 ^ m 0 * (X 0 ^ m 1 * X 2 ^ m 1) *
          (X 1 ^ m 2 * X 2 ^ m 2) =
          X 0 ^ (m 0 + m 1) * X 1 ^ (m 0 + m 2) * X 2 ^ (m 1 + m 2) := by
        rw [pow_add, pow_add, pow_add]; ring
      rw [hmon, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
    rw [hHsum, MvPolynomial.coeff_sum] at hc0
    have huniq : ∀ m ∈ G.support,
        (C (G.coeff m) * monomial (Finsupp.single (0 : Fin 3) (m 0 + m 1) +
          Finsupp.single 1 (m 0 + m 2) + Finsupp.single 2 (m 1 + m 2)) 1).coeff target =
        if m = d then G.coeff m else 0 := by
      intro m _
      rw [C_mul_monomial, mul_one, coeff_monomial]
      have hiff : (Finsupp.single (0 : Fin 3) (m 0 + m 1) + Finsupp.single 1 (m 0 + m 2) +
          Finsupp.single 2 (m 1 + m 2) = target) ↔ m = d := by
        constructor
        · intro heq
          have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq
          have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq
          have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq
          simp only [target, Finsupp.add_apply, Finsupp.single_apply] at h0 h1 h2
          norm_num at h0 h1 h2
          ext i; fin_cases i
          · change m 0 = d 0; omega
          · change m 1 = d 1; omega
          · change m 2 = d 2; omega
        · rintro rfl; rfl
      by_cases hmd : m = d
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hmd) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hmd h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hmd),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hmd)]
    rw [Finset.sum_congr rfl huniq] at hc0
    by_cases hdm : d ∈ G.support
    · rw [Finset.sum_eq_single_of_mem d hdm (fun m _ hne ↦ by simp [hne])] at hc0
      simpa using hc0
    · exact MvPolynomial.notMem_support_iff.mp hdm
  · push Not at hd; obtain ⟨i, hi⟩ := hd
    by_contra hne
    have hle := (monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hne)).trans (hG i)
    omega

/-- Denominator-cleared evaluation of any multiaffine `Q : MvPolynomial NonTop4 K` (independent of
`w3_0Sub`) on upper face `1`, clearing `lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4`. -/
noncomputable def clearedUpper1 (P : MvPolynomial (Vertex 4) K) (Q : MvPolynomial NonTop4 K) :
    MvPolynomial (InitialVertex 4) K :=
  ∑ m ∈ Q.support, C (Q.coeff m) *
    (if m ⟨lagW3 1, lagW3_ne_top4V 1⟩ = 0 then lowerA4 (polyFn P) 2 else -lowerB4 (polyFn P) 2) *
    (if m ⟨lagW3 2, lagW3_ne_top4V 2⟩ = 0 then lowerA4 (polyFn P) 3 else -lowerB4 (polyFn P) 3) *
    (if m ⟨lagW3 3, lagW3_ne_top4V 3⟩ = 0 then lowerA4 (polyFn P) 4 else -lowerB4 (polyFn P) 4) *
    ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3),
      if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then
        (X ⟨Fin.insertNth (1 : Fin 5) true v.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ (m v)
      else 1

private theorem missCoord_upper1_lagW3 (k : Fin 4) :
    missCoord (Fin.insertNth (1 : Fin 5) true (lagW3 k)) = (1 : Fin 5).succAbove k := by
  revert k; decide

private theorem weight_insertNth_true_lt4_iff (v : NonTop4) :
    Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 ↔ Cube.weight v.1 < 3 := by
  revert v; decide

private theorem weight_ge3_eq_lagW3 (v : NonTop4) (hv : ¬ Cube.weight v.1 < 3) :
    v = w3_0Sub ∨ v = ⟨lagW3 1, lagW3_ne_top4V 1⟩ ∨
    v = ⟨lagW3 2, lagW3_ne_top4V 2⟩ ∨ v = ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by
  revert v hv; decide

private theorem lagW3_weight_lt3_false (k : Fin 4) :
    ¬ Cube.weight (lagW3 k) < 3 := by
  revert k; decide

private theorem eval_clearedUpper1_gen
    (LA LB : Fin 5 → MvPolynomial (InitialVertex 4) K)
    {j2 j3 j4 : Fin 5} (hj2 : j2 = 2) (hj3 : j3 = 3) (hj4 : j4 = 4)
    {Q : MvPolynomial NonTop4 K}
    (hQMA : ∀ v : NonTop4, Q.degreeOf v ≤ 1)
    (hnot0 : w3_0Sub ∉ Q.vars)
    (a : InitialData 4 K)
    (hA2 : eval a (LA 2) ≠ 0)
    (hA3 : eval a (LA 3) ≠ 0)
    (hA4 : eval a (LA 4) ≠ 0) :
    eval a (∑ m ∈ Q.support, C (Q.coeff m) *
      (if m ⟨lagW3 1, lagW3_ne_top4V 1⟩ = 0 then LA j2 else -LB j2) *
      (if m ⟨lagW3 2, lagW3_ne_top4V 2⟩ = 0 then LA j3 else -LB j3) *
      (if m ⟨lagW3 3, lagW3_ne_top4V 3⟩ = 0 then LA j4 else -LB j4) *
      ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3),
        if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then
          (X ⟨Fin.insertNth (1 : Fin 5) true v.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ (m v)
        else 1) =
      eval a (LA 2) * eval a (LA 3) * eval a (LA 4) *
        eval (fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
          else -eval a (LB (missCoord (Fin.insertNth (1 : Fin 5) true v.1))) /
                eval a (LA (missCoord (Fin.insertNth (1 : Fin 5) true v.1)))) Q := by
  subst hj2; subst hj3; subst hj4
  let prof : NonTop4 → K := fun v ↦
    if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
    else -eval a (LB (missCoord (Fin.insertNth (1 : Fin 5) true v.1))) /
          eval a (LA (missCoord (Fin.insertNth (1 : Fin 5) true v.1)))
  rw [map_sum]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le (v : NonTop4) : m v ≤ 1 := (monomial_le_degreeOf v hm).trans (hQMA v)
  have hm0 : m w3_0Sub = 0 := by
    by_contra hne
    exact hnot0 ((mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩)
  have hprof_k (k : Fin 4) :
      prof ⟨lagW3 k, lagW3_ne_top4V k⟩ =
        -eval a (LB ((1 : Fin 5).succAbove k)) /
          eval a (LA ((1 : Fin 5).succAbove k)) := by
    dsimp only [prof]
    have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (lagW3 k)) < 4 := by
      revert k; decide
    simp only [hnot, ↓reduceDIte, missCoord_upper1_lagW3]
  have hterm (k : Fin 4) (j : Fin 5) (hj : (1 : Fin 5).succAbove k = j)
      (hAj : eval a (LA j) ≠ 0) :
      eval a (if m ⟨lagW3 k, lagW3_ne_top4V k⟩ = 0 then LA j else -LB j) =
        eval a (LA j) * (prof ⟨lagW3 k, lagW3_ne_top4V k⟩) ^ (m ⟨lagW3 k, lagW3_ne_top4V k⟩) := by
    have hle := hm_le ⟨lagW3 k, lagW3_ne_top4V k⟩
    rw [hprof_k k, hj]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · simp [h0]
    · simp only [h1, Nat.one_ne_zero, ↓reduceIte, pow_one, map_neg]
      rw [mul_div_cancel₀ _ hAj]
  have hprod_eval : eval prof (monomial m (Q.coeff m)) =
      Q.coeff m *
        (prof ⟨lagW3 1, lagW3_ne_top4V 1⟩ ^ m ⟨lagW3 1, lagW3_ne_top4V 1⟩) *
        (prof ⟨lagW3 2, lagW3_ne_top4V 2⟩ ^ m ⟨lagW3 2, lagW3_ne_top4V 2⟩) *
        (prof ⟨lagW3 3, lagW3_ne_top4V 3⟩ ^ m ⟨lagW3 3, lagW3_ne_top4V 3⟩) *
        ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3), (prof v) ^ (m v) := by
    rw [eval_monomial, Finsupp.prod]
    rw [Finset.prod_subset (Finset.subset_univ m.support) (fun v _ hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero])]
    have hpart : (Finset.univ : Finset NonTop4) =
        (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3) ∪
        {w3_0Sub, ⟨lagW3 1, lagW3_ne_top4V 1⟩, ⟨lagW3 2, lagW3_ne_top4V 2⟩, ⟨lagW3 3, lagW3_ne_top4V 3⟩} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, true_and, true_iff]
      by_cases hv : Cube.weight v.1 < 3
      · exact Or.inl hv
      · exact Or.inr (weight_ge3_eq_lagW3 v hv)
    have hdisj : Disjoint (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3)
        {w3_0Sub, ⟨lagW3 1, lagW3_ne_top4V 1⟩, ⟨lagW3 2, lagW3_ne_top4V 2⟩, ⟨lagW3 3, lagW3_ne_top4V 3⟩} := by
      rw [Finset.disjoint_left]
      intro v hv hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact lagW3_weight_lt3_false 0 hv
      · exact lagW3_weight_lt3_false 1 hv
      · exact lagW3_weight_lt3_false 2 hv
      · exact lagW3_weight_lt3_false 3 hv
    have h4 : (∏ v ∈ ({w3_0Sub, ⟨lagW3 1, lagW3_ne_top4V 1⟩, ⟨lagW3 2, lagW3_ne_top4V 2⟩,
          ⟨lagW3 3, lagW3_ne_top4V 3⟩} : Finset NonTop4), (prof v) ^ (m v)) =
        (prof ⟨lagW3 1, lagW3_ne_top4V 1⟩ ^ m ⟨lagW3 1, lagW3_ne_top4V 1⟩) *
        (prof ⟨lagW3 2, lagW3_ne_top4V 2⟩ ^ m ⟨lagW3 2, lagW3_ne_top4V 2⟩) *
        (prof ⟨lagW3 3, lagW3_ne_top4V 3⟩ ^ m ⟨lagW3 3, lagW3_ne_top4V 3⟩) := by
      have hn01 : w3_0Sub ≠ ⟨lagW3 1, lagW3_ne_top4V 1⟩ := by decide
      have hn02 : w3_0Sub ≠ ⟨lagW3 2, lagW3_ne_top4V 2⟩ := by decide
      have hn03 : w3_0Sub ≠ ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by decide
      have hn12 : (⟨lagW3 1, lagW3_ne_top4V 1⟩ : NonTop4) ≠ ⟨lagW3 2, lagW3_ne_top4V 2⟩ := by decide
      have hn13 : (⟨lagW3 1, lagW3_ne_top4V 1⟩ : NonTop4) ≠ ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by decide
      have hn23 : (⟨lagW3 2, lagW3_ne_top4V 2⟩ : NonTop4) ≠ ⟨lagW3 3, lagW3_ne_top4V 3⟩ := by decide
      rw [Finset.prod_insert (by simp [hn01, hn02, hn03]),
          Finset.prod_insert (by simp [hn12, hn13]),
          Finset.prod_insert (by simp [hn23]),
          Finset.prod_singleton, hm0, pow_zero, one_mul, mul_assoc]
    conv_lhs => rw [hpart, Finset.prod_union hdisj, h4]
    ring
  have hprod_lt3 : eval a (∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3),
        if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then
          (X ⟨Fin.insertNth (1 : Fin 5) true v.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ (m v)
        else 1) =
      ∏ v ∈ (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 < 3), (prof v) ^ (m v) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 :=
      (weight_insertNth_true_lt4_iff v).mpr hv
    simp only [hw, ↓reduceDIte, map_pow, eval_X, prof]
  rw [map_mul, map_mul, map_mul, map_mul, eval_C, hprod_lt3, hprod_eval,
    hterm 1 2 (by decide) hA2, hterm 2 3 (by decide) hA3, hterm 3 4 (by decide) hA4]
  ring

theorem eval_clearedUpper1 {P : MvPolynomial (Vertex 4) K} {Q : MvPolynomial NonTop4 K}
    (hQMA : ∀ v : NonTop4, Q.degreeOf v ≤ 1)
    (hnot0 : w3_0Sub ∉ Q.vars)
    (a : InitialData 4 K)
    (hA2 : eval a (lowerA4 (polyFn P) 2) ≠ 0)
    (hA3 : eval a (lowerA4 (polyFn P) 3) ≠ 0)
    (hA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0) :
    eval a (clearedUpper1 P Q) =
      eval a (lowerA4 (polyFn P) 2) * eval a (lowerA4 (polyFn P) 3) * eval a (lowerA4 (polyFn P) 4) *
        eval (fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
          else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1))) /
                eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1)))) Q := by
  unfold clearedUpper1
  refine eval_clearedUpper1_gen (lowerA4 (polyFn P)) (lowerB4 (polyFn P))
    ?_ ?_ ?_ hQMA hnot0 a hA2 hA3 hA4
  · rfl
  · rfl
  · rfl

/-- Exact linear expansion of `upperA4 (polyFn P) 1` and `upperB4 (polyFn P) 1` in
`(lowerA4 (polyFn P) 0, lowerB4 (polyFn P) 0)`. -/
theorem upperAB4_one_expand [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    upperA4 (polyFn P) 1 =
      lowerA4 (polyFn P) 0 * clearedUpper1 P (evalZeroVar w3_0Sub (topASub P)) -
      lowerB4 (polyFn P) 0 * clearedUpper1 P (pderiv w3_0Sub (topASub P)) ∧
    upperB4 (polyFn P) 1 =
      lowerA4 (polyFn P) 0 * clearedUpper1 P (evalZeroVar w3_0Sub (topBSub P)) -
      lowerB4 (polyFn P) 0 * clearedUpper1 P (pderiv w3_0Sub (topBSub P)) := by
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  have hA_ne : topASub P ≠ 0 := fun h0 ↦
    wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine w3_0Sub
      (by simp [wronskianSub, h0])
  have hG_ne : (∏ k : Fin 5, lowerA4 (polyFn P) k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      rw [lowerA4_eq_rename_topASub h.multiAffine k]
      intro h0
      exact hA_ne (rename_injective _ (lowerInitSub_injective k) (by rw [h0, map_zero]))
  have hexpand (Q : MvPolynomial NonTop4 K) (hQ1 : ∀ v : NonTop4, Q.degreeOf v ≤ 1)
      (U : MvPolynomial (InitialVertex 4) K)
      (hU : ∀ a : InitialData 4 K, (∀ k : Fin 5, k ≠ 1 → eval a (lowerA4 (polyFn P) k) ≠ 0) →
        eval a U = (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
          eval (fun v : NonTop4 ↦
            if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
            else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1))) /
                  eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1)))) Q) :
      U = lowerA4 (polyFn P) 0 * clearedUpper1 P (evalZeroVar w3_0Sub Q) -
          lowerB4 (polyFn P) 0 * clearedUpper1 P (pderiv w3_0Sub Q) := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a haG ↦ ?_)
    rw [map_prod, Finset.prod_ne_zero_iff] at haG
    have hAk (k : Fin 5) : eval a (lowerA4 (polyFn P) k) ≠ 0 := haG k (Finset.mem_univ k)
    have hpd_MA : ∀ v : NonTop4, (pderiv w3_0Sub Q).degreeOf v ≤ 1 := fun v ↦
      (degreeOf_pderiv_le' w3_0Sub v Q).trans (hQ1 v)
    have hev0_MA : ∀ v : NonTop4, (evalZeroVar w3_0Sub Q).degreeOf v ≤ 1 := fun v ↦ by
      by_cases hv : v = w3_0Sub
      · subst hv
        have h0 : (evalZeroVar w3_0Sub Q).degreeOf w3_0Sub = 0 :=
          Classical.byContradiction fun hne ↦ notMem_vars_evalZeroVar w3_0Sub Q
            (mem_vars_iff_degreeOf_ne_zero.mpr hne)
        omega
      · have hsub : evalZeroVar w3_0Sub Q = Q - X w3_0Sub * pderiv w3_0Sub Q := by
          linear_combination -(eq_X_mul_pderiv_add_evalZeroVar (hQ1 w3_0Sub))
        rw [hsub, sub_eq_add_neg]
        refine (degreeOf_add_le v _ _).trans (max_le (hQ1 v) ?_)
        rw [degreeOf_neg]
        refine (degreeOf_mul_le v _ _).trans ?_
        rw [MvPolynomial.degreeOf_X_of_ne hv, zero_add]
        exact hpd_MA v
    rw [map_sub, map_sub, map_mul, map_mul,
      hU a (fun k _ ↦ hAk k),
      eval_clearedUpper1 hev0_MA (notMem_vars_evalZeroVar w3_0Sub Q) a (hAk 2) (hAk 3) (hAk 4),
      eval_clearedUpper1 hpd_MA (notMem_vars_pderiv_of_degreeOf_le_one (hQ1 w3_0Sub)) a (hAk 2) (hAk 3) (hAk 4)]
    have hprod_e1 : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) =
        eval a (lowerA4 (polyFn P) 0) * eval a (lowerA4 (polyFn P) 2) *
          eval a (lowerA4 (polyFn P) 3) * eval a (lowerA4 (polyFn P) 4) := by
      have hset : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
      rw [hset]
      simp [Finset.prod_insert, mul_assoc]
    rw [hprod_e1]
    set prof : NonTop4 → K := fun v ↦
      if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then a ⟨_, hw⟩
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth (1 : Fin 5) true v.1)))
    have hQeq := congrArg (MvPolynomial.eval prof) (eq_X_mul_pderiv_add_evalZeroVar (hQ1 w3_0Sub))
    rw [map_add, map_mul, eval_X] at hQeq
    have hprof0 : prof w3_0Sub = -eval a (lowerB4 (polyFn P) 0) / eval a (lowerA4 (polyFn P) 0) := by
      dsimp only [prof, w3_0Sub]
      have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (lagW3 0)) < 4 := by decide
      simp only [hnot, ↓reduceDIte, missCoord_upper1_lagW3]
      rfl
    rw [hQeq, hprof0]
    have hA0 := hAk 0
    field_simp [hA0]
    ring
  exact ⟨hexpand (topASub P) hA1 (upperA4 (polyFn P) 1)
      (fun a ha ↦ eval_upperA4_of_lowerA4_ne_zero h.multiAffine a 1 ha),
    hexpand (topBSub P) hB1 (upperB4 (polyFn P) 1)
      (fun a ha ↦ eval_upperB4_of_lowerA4_ne_zero h.multiAffine a 1 ha)⟩

/-- Exact linear Bézout multiplier `M` for `crossPoly4 (polyFn P) 1 0 = 0`. -/
noncomputable def leafAlphaBezoutM (P : MvPolynomial (Vertex 4) K) :
    MvPolynomial (InitialVertex 4) K :=
  clearedUpper1 P (pderiv w3_0Sub (topASub P)) * upperB4 (polyFn P) 0 -
  clearedUpper1 P (pderiv w3_0Sub (topBSub P)) * upperA4 (polyFn P) 0

/-- The 1-parameter `W₁`-perturbation `σ : InitialVertex 4 → Polynomial (MvPolynomial (InitialVertex 4) K)`
setting `W₀ = x₀`, `e₁ = x₁ + t`, `e₂ = e₃ = e₄ = x₁`, and leaving `e₀`, `W₂`, `W₃` free. -/
noncomputable def w1PerturbSub (x₀ x₁ : K) (w : InitialVertex 4) :
    Polynomial (MvPolynomial (InitialVertex 4) K) :=
  if w = ⟨![false, false, false, false, false], by decide⟩ then Polynomial.C (C x₀)
  else if w = ⟨![false, true, false, false, false], by decide⟩ then Polynomial.C (C x₁) + Polynomial.X
  else if Cube.weight w.1 = 1 ∧ w ≠ ⟨![true, false, false, false, false], by decide⟩ then Polynomial.C (C x₁)
  else Polynomial.C (X w)

private theorem e1_eq_lowerInit0_lagW1_0 :
    (⟨![false, true, false, false, false], by decide⟩ : InitialVertex 4) = lowerInitSub 0 lagW1_0 := by
  decide

private theorem v0_eq_lowerInit0_v0Sub :
    (⟨![false, false, false, false, false], by decide⟩ : InitialVertex 4) = lowerInitSub 0 v0Sub := by
  decide

private theorem lowerInit0_ne_e0 (v : NonTop4) :
    lowerInitSub 0 v ≠ ⟨![true, false, false, false, false], by decide⟩ := by
  revert v; decide

private theorem w1PerturbSub_lowerInit0 (x₀ x₁ : K) (v : NonTop4) :
    w1PerturbSub x₀ x₁ (lowerInitSub 0 v) =
      if v = lagW1_0 then Polynomial.C (C x₁) + Polynomial.X
      else Polynomial.C (rename (lowerInitSub 0) (w1ConstSub x₀ x₁ v)) := by
  dsimp only [w1PerturbSub, w1ConstSub]
  have hw_eq : Cube.weight (lowerInitSub 0 v).1 = Cube.weight v.1 := by revert v; decide
  by_cases hv1 : v = lagW1_0
  · subst hv1
    have h0 : lowerInitSub 0 lagW1_0 ≠ ⟨![false, false, false, false, false], by decide⟩ := by decide
    simp only [h0, e1_eq_lowerInit0_lagW1_0, ↓reduceIte]
  · have hne1 : lowerInitSub 0 v ≠ ⟨![false, true, false, false, false], by decide⟩ := fun h ↦
      hv1 (lowerInitSub_injective 0 (h.trans e1_eq_lowerInit0_lagW1_0))
    simp only [hv1, hne1, ↓reduceIte]
    by_cases hv0 : Cube.weight v.1 = 0
    · have hv_eq : v = v0Sub := by revert v hv0; decide
      subst hv_eq
      have hwv0 : Cube.weight v0Sub.1 = 0 := by decide
      simp only [← v0_eq_lowerInit0_v0Sub, hwv0, ↓reduceIte, rename_C]
    · have hne0 : lowerInitSub 0 v ≠ ⟨![false, false, false, false, false], by decide⟩ := fun h ↦ by
        have hv_eq : v = v0Sub := lowerInitSub_injective 0 (h.trans v0_eq_lowerInit0_v0Sub)
        subst hv_eq; exact hv0 (by decide)
      by_cases hw1 : Cube.weight v.1 = 1
      · have hne_e0 := lowerInit0_ne_e0 v
        simp only [hne0, hw_eq, hw1, Nat.reduceEqDiff, ↓reduceIte, rename_C]
        exact if_pos ⟨trivial, hne_e0⟩
      · simp only [hne0, hv0, hw_eq, hw1, false_and, ↓reduceIte, rename_X]

private theorem evalPoly_lowerInit0 [Infinite K] (x₀ x₁ : K) (F : MvPolynomial NonTop4 K)
    (hF1 : F.degreeOf lagW1_0 ≤ 1) :
    aeval (w1PerturbSub x₀ x₁) (rename (lowerInitSub 0) F) =
      Polynomial.C (rename (lowerInitSub 0) (aeval (w1ConstSub x₀ x₁) F)) +
      Polynomial.C (rename (lowerInitSub 0) (aeval (w1ConstSub x₀ x₁) (pderiv lagW1_0 F))) *
        Polynomial.X := by
  have h1 := eq_X_mul_pderiv_add_evalZeroVar hF1
  have hnot_eval (Q : MvPolynomial NonTop4 K) (hnot : lagW1_0 ∉ Q.vars) :
      aeval (w1PerturbSub x₀ x₁) (rename (lowerInitSub 0) Q) =
        Polynomial.C (rename (lowerInitSub 0) (aeval (w1ConstSub x₀ x₁) Q)) := by
    rw [aeval_rename]
    let φC : MvPolynomial (InitialVertex 4) K →ₐ[K] Polynomial (MvPolynomial (InitialVertex 4) K) :=
      Polynomial.CAlgHom
    change aeval (w1PerturbSub x₀ x₁ ∘ lowerInitSub 0) Q =
      (φC.comp ((rename (lowerInitSub 0)).comp (aeval (w1ConstSub x₀ x₁)))) Q
    have hcongr (g₁ g₂ : MvPolynomial NonTop4 K →ₐ[K] Polynomial (MvPolynomial (InitialVertex 4) K))
        (R0 : MvPolynomial NonTop4 K) (heq : ∀ v ∈ R0.vars, g₁ (X v) = g₂ (X v)) :
        g₁ R0 = g₂ R0 := by
      conv_lhs => rw [R0.as_sum, map_sum]
      conv_rhs => rw [R0.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [monomial_eq, map_mul, map_mul, Finsupp.prod, map_prod, map_prod]
      have hC : g₁ (C (R0.coeff m)) = g₂ (C (R0.coeff m)) := by
        rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      rw [hC]
      congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [map_pow, map_pow, heq v ((mem_vars_iff_mem_support _).mpr ⟨m, hm, hv⟩)]
    refine hcongr _ _ Q fun v hv ↦ ?_
    have hne : v ≠ lagW1_0 := fun heq ↦ hnot (heq ▸ hv)
    simp [φC, Function.comp_apply, w1PerturbSub_lowerInit0, hne]
  conv_lhs => rw [h1, map_add, map_mul, map_add, map_mul, rename_X, aeval_X, w1PerturbSub_lowerInit0]
  simp only [↓reduceIte,
    hnot_eval (pderiv lagW1_0 F) (notMem_vars_pderiv_of_degreeOf_le_one hF1),
    hnot_eval (evalZeroVar lagW1_0 F) (notMem_vars_evalZeroVar lagW1_0 F)]
  have hF_const : aeval (w1ConstSub x₀ x₁) F =
      C x₁ * aeval (w1ConstSub x₀ x₁) (pderiv lagW1_0 F) +
      aeval (w1ConstSub x₀ x₁) (evalZeroVar lagW1_0 F) := by
    conv_lhs => rw [h1]
    rw [map_add, map_mul, aeval_X]
    have hw1 : Cube.weight lagW1_0.1 = 1 := by decide
    have hwc : w1ConstSub x₀ x₁ lagW1_0 = C x₁ := by
      simp only [w1ConstSub, hw1, Nat.reduceEqDiff, ↓reduceIte]
    rw [hwc]
  rw [hF_const, map_add, map_mul, rename_C, Polynomial.C_add, Polynomial.C_mul]
  ring

private theorem prime_omega6_lower0 :
    Prime (rename (lowerInitSub 0) (omega6W2 (K := K))) := by
  have hirr : Irreducible (rename (lowerInitSub 0) (omega6W2 (K := K))) :=
    irreducible_rename_of_injective (lowerInitSub_injective 0) irreducible_omega6W2
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

private theorem eval_w1ConstSub_eq_w1DiagProfile (x₀ x₁ : K) (a : NonTop4 → K) :
    (fun v : NonTop4 ↦ eval a (w1ConstSub x₀ x₁ v)) =
      w1DiagProfile x₀ x₁ (fun s ↦ a (lagW2Sub s)) (fun m ↦ a ⟨lagW3 m, lagW3_ne_top4V m⟩) := by
  funext v
  dsimp only [w1ConstSub, w1DiagProfile]
  by_cases h0 : Cube.weight v.1 = 0
  · simp [h0]
  · by_cases h1 : Cube.weight v.1 = 1
    · simp [h1]
    · by_cases h2 : Cube.weight v.1 = 2
      · simp only [h2, Nat.reduceEqDiff, ↓reduceIte, eval_X, lagW2Sub]
        congr 1; apply Subtype.ext
        have : ∀ u : Vertex 4, Cube.weight u = 2 → lagW2 (lagW2Idx u) = u := by decide
        exact (this v.1 h2).symm
      · have h3 : Cube.weight v.1 = 3 := by
          have := Cube.CountingCompletion.weight_le v.1
          have h4 : Cube.weight v.1 ≠ 4 := fun h ↦ v.2 ((weight_eq_four_iff v.1).mp h)
          omega
        simp only [h3, Nat.reduceEqDiff, ↓reduceIte, eval_X]
        congr 1; apply Subtype.ext
        have : ∀ u : Vertex 4, Cube.weight u = 3 → lagW3 (lagW3Idx u) = u := by decide
        exact (this v.1 h3).symm

/-- **Pure-Kernel Linear Bézout Pole Divisibility Theorem (`leafAlpha_linear_pole_divisibility`):**
For EVERY `AllDegCandidate P` in Leaf `(α)` (`hS0..hS3`) and EVERY `(x₀, x₁, c : K)` with
`α(x₀, x₁, ·) ≠ 0` and `β(x₀, x₁, ·) = -c · α(x₀, x₁, ·)`, EITHER:
1. `rename (lowerInitSub 0) omega6W2 ∣ (aeval (w1PerturbSub x₀ x₁) (leafAlphaBezoutM P)).coeff 0`, OR
2. `wronskianSub P w3_0Sub` vanishes identically on `{W₀ = x₀, W₁ = (u₀, x₁, x₁, x₁)}`, OR
3. `omega6W2` DIVIDES BOTH `aeval (w1ConstSub x₀ x₁) (pderiv lagW1_0 (topASub P))` AND
   `aeval (w1ConstSub x₀ x₁) (pderiv lagW1_0 (topBSub P))`!! -/
theorem leafAlpha_linear_pole_divisibility [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hS0 : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (hS1 : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (hS2 : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (hS3 : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0)
    (x₀ x₁ c : K)
    (hα_ne : ∃ y₀ : Fin 4 → K, eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P) ≠ 0)
    (hprop : ∀ y : Fin 4 → K,
      eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) =
        -c * eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P)) :
    (rename (lowerInitSub 0) (omega6W2 (K := K)) ∣
      (aeval (w1PerturbSub x₀ x₁) (leafAlphaBezoutM P)).coeff 0) ∨
    (∀ (u₀ : K) (w : Fin 6 → K) (y : Fin 4 → K),
      eval (w1OneFreeProfile x₀ x₁ u₀ w y) (wronskianSub P w3_0Sub) = 0) ∨
    (omega6W2 ∣ aeval (w1ConstSub x₀ x₁) (pderiv lagW1_0 (topASub P)) ∧
     omega6W2 ∣ aeval (w1ConstSub x₀ x₁) (pderiv lagW1_0 (topBSub P))) := by
  let R := MvPolynomial (InitialVertex 4) K
  let p : R := rename (lowerInitSub 0) omega6W2
  have hp : Prime p := prime_omega6_lower0
  let M : Polynomial R := aeval (w1PerturbSub x₀ x₁) (leafAlphaBezoutM P)
  by_cases hM0 : p ∣ M.coeff 0
  · exact Or.inl hM0
  · right
    have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
      degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
    have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
      degreeOf_restrictNonTop_le h.multiAffine v
    let α_sub : MvPolynomial NonTop4 K :=
      aeval (Sum.elim (fun i ↦ C (![x₀, x₁] i)) (fun m ↦ X ⟨lagW3 m, lagW3_ne_top4V m⟩)) (w1DiagAlpha P)
    let α_R : R := rename (lowerInitSub 0) α_sub
    have hA0_fac : aeval (w1ConstSub x₀ x₁) (topASub P) = omega6W2 * α_sub := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun a _ ↦ ?_)
      rw [map_sub, map_mul, eval_aeval_eq, eval_w1ConstSub_eq_w1DiagProfile, omega6W2, eval_rename]
      have hα_eval : eval a α_sub =
          eval (Sum.elim ![x₀, x₁] (fun m ↦ a ⟨lagW3 m, lagW3_ne_top4V m⟩)) (w1DiagAlpha P) := by
        dsimp only [α_sub]; rw [eval_aeval_eq]
        refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
        cases v <;> simp
      rw [hα_eval, eval_w1DiagAlpha]
      have hfac := w1Diag_eq_mul_omega6 hA1 x₀ x₁ (fun m ↦ a ⟨lagW3 m, lagW3_ne_top4V m⟩)
        (fun t w3 w4 w5 ↦ (hS0 x₀ x₁ t w3 w4 w5 _).1)
        (fun t w1 w2 w5 ↦ (hS1 x₀ x₁ t w1 w2 w5 _).1)
        (fun t w0 w2 w4 ↦ (hS2 x₀ x₁ t w0 w2 w4 _).1)
        (fun t w0 w1 w3 ↦ (hS3 x₀ x₁ t w0 w1 w3 _).1) (fun s ↦ a (lagW2Sub s))
      have hcomp : a ∘ lagW2Sub = fun s ↦ a (lagW2Sub s) := rfl
      rw [hfac, hcomp]; ring
    have hB0_fac : aeval (w1ConstSub x₀ x₁) (topBSub P) = C (-c) * (omega6W2 * α_sub) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun a _ ↦ ?_)
      rw [map_sub, map_mul, map_mul, eval_C, eval_aeval_eq, eval_w1ConstSub_eq_w1DiagProfile,
        omega6W2, eval_rename]
      have hα_eval : eval a α_sub =
          eval (Sum.elim ![x₀, x₁] (fun m ↦ a ⟨lagW3 m, lagW3_ne_top4V m⟩)) (w1DiagAlpha P) := by
        dsimp only [α_sub]; rw [eval_aeval_eq]
        refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
        cases v <;> simp
      rw [hα_eval]
      have hfac := w1Diag_eq_mul_omega6 hB1 x₀ x₁ (fun m ↦ a ⟨lagW3 m, lagW3_ne_top4V m⟩)
        (fun t w3 w4 w5 ↦ (hS0 x₀ x₁ t w3 w4 w5 _).2)
        (fun t w1 w2 w5 ↦ (hS1 x₀ x₁ t w1 w2 w5 _).2)
        (fun t w0 w2 w4 ↦ (hS2 x₀ x₁ t w0 w2 w4 _).2)
        (fun t w0 w1 w3 ↦ (hS3 x₀ x₁ t w0 w1 w3 _).2) (fun s ↦ a (lagW2Sub s))
      have hcomp : a ∘ lagW2Sub = fun s ↦ a (lagW2Sub s) := rfl
      rw [hfac, hcomp, ← eval_w1DiagBeta, hprop]
      ring
    have hα_ndvd : ¬ p ∣ α_R := by
      rintro ⟨q, hq⟩
      obtain ⟨y₀, hy₀⟩ := hα_ne
      let a₀ : InitialData 4 K := fun w ↦
        if Cube.weight w.1 = 2 then 0
        else if hmem : ∃ m : Fin 4, w = lowerInitSub 0 ⟨lagW3 m, lagW3_ne_top4V m⟩ then y₀ hmem.choose
        else 0
      have hev := congrArg (MvPolynomial.eval a₀) hq
      rw [map_mul] at hev
      have hp0 : eval a₀ p = 0 := by
        dsimp only [p, omega6W2]; rw [eval_rename, eval_rename]
        have hzero : (fun s : Fin 6 ↦ a₀ (lowerInitSub 0 (lagW2Sub s))) = ![0, 0, 0, 0, 0, 0] := by
          funext s
          have hw2 : Cube.weight (lowerInitSub 0 (lagW2Sub s)).1 = 2 := by
            have : ∀ i : Fin 6, Cube.weight (lowerInitSub 0 (lagW2Sub i)).1 = 2 := by decide
            exact this s
          have ha0_s : a₀ (lowerInitSub 0 (lagW2Sub s)) = 0 := by
            simp only [a₀, hw2, ↓reduceIte]
          rw [ha0_s]
          fin_cases s <;> rfl
        change eval (fun s : Fin 6 ↦ a₀ (lowerInitSub 0 (lagW2Sub s))) omega6Poly = 0
        rw [hzero, eval_omega6Poly]; simp
      have hα0 : eval a₀ α_R = eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P) := by
        dsimp only [α_R, α_sub]; rw [eval_rename, eval_aeval_eq]
        refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
        cases v with
        | inl i => simp
        | inr m =>
          simp only [Sum.elim_inr, eval_X, Function.comp_apply, a₀]
          have hw3 : Cube.weight (lowerInitSub 0 ⟨lagW3 m, lagW3_ne_top4V m⟩).1 ≠ 2 := by
            have : ∀ k : Fin 4, Cube.weight (lowerInitSub 0 ⟨lagW3 k, lagW3_ne_top4V k⟩).1 = 3 := by decide
            rw [this m]; decide
          have hex : ∃ k : Fin 4, lowerInitSub 0 ⟨lagW3 m, lagW3_ne_top4V m⟩ =
              lowerInitSub 0 ⟨lagW3 k, lagW3_ne_top4V k⟩ := ⟨m, rfl⟩
          simp only [hw3, ↓reduceIte, hex, ↓reduceDIte]
          have hch : hex.choose = m := by
            have h1 := lowerInitSub_injective 0 hex.choose_spec
            have h2 := congrArg (fun u : NonTop4 ↦ lagW3Idx u.1) h1
            have h3 : ∀ k : Fin 4, lagW3Idx (lagW3 k) = k := by decide
            simpa [h3] using h2.symm
          rw [hch]
      rw [hp0, zero_mul, hα0] at hev
      exact hy₀ hev
    -- Exact polynomial identity in `Polynomial R`: `M * (C d₁ * X) = N * (C (p * α_R) + C a₁ * X)`!
    let a₁_sub := aeval (w1ConstSub x₀ x₁) (pderiv lagW1_0 (topASub P))
    let b₁_sub := aeval (w1ConstSub x₀ x₁) (pderiv lagW1_0 (topBSub P))
    let a₁ : R := rename (lowerInitSub 0) a₁_sub
    let b₁ : R := rename (lowerInitSub 0) b₁_sub
    let d₁ : R := b₁ + C c * a₁
    let N_mv : MvPolynomial (InitialVertex 4) K :=
      (clearedUpper1 P (evalZeroVar w3_0Sub (topASub P)) +
        C c * clearedUpper1 P (pderiv w3_0Sub (topASub P))) * upperB4 (polyFn P) 0 -
      (clearedUpper1 P (evalZeroVar w3_0Sub (topBSub P)) +
        C c * clearedUpper1 P (pderiv w3_0Sub (topBSub P))) * upperA4 (polyFn P) 0
    let N : Polynomial R := aeval (w1PerturbSub x₀ x₁) N_mv
    have hcross_mv : leafAlphaBezoutM P * (lowerB4 (polyFn P) 0 + C c * lowerA4 (polyFn P) 0) =
        N_mv * lowerA4 (polyFn P) 0 := by
      have hcr := crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent 1 0
      rw [crossPoly4, (upperAB4_one_expand h).1, (upperAB4_one_expand h).2] at hcr
      dsimp only [leafAlphaBezoutM, N_mv]
      linear_combination hcr
    have hA0_poly : aeval (w1PerturbSub x₀ x₁) (lowerA4 (polyFn P) 0) =
        Polynomial.C (p * α_R) + Polynomial.C a₁ * Polynomial.X := by
      rw [lowerA4_eq_rename_topASub h.multiAffine 0, evalPoly_lowerInit0 x₀ x₁ _ (hA1 lagW1_0),
        hA0_fac, map_mul]
    have hD0_poly : aeval (w1PerturbSub x₀ x₁) (lowerB4 (polyFn P) 0 + C c * lowerA4 (polyFn P) 0) =
        Polynomial.C d₁ * Polynomial.X := by
      rw [map_add, map_mul, aeval_C,
        lowerB4_eq_rename_topBSub h.multiAffine 0, evalPoly_lowerInit0 x₀ x₁ _ (hB1 lagW1_0),
        lowerA4_eq_rename_topASub h.multiAffine 0, evalPoly_lowerInit0 x₀ x₁ _ (hA1 lagW1_0),
        hB0_fac, hA0_fac, map_mul, map_mul, map_mul, rename_C]
      have halg : algebraMap K (Polynomial R) c = Polynomial.C (C c) := rfl
      rw [halg]
      dsimp only [d₁, a₁, b₁, p, α_R]
      simp only [map_neg, Polynomial.C_add, Polynomial.C_mul]
      ring
    have hcross_poly : M * (Polynomial.C d₁ * Polynomial.X) =
        N * (Polynomial.C (p * α_R) + Polynomial.C a₁ * Polynomial.X) := by
      have hmap := congrArg (aeval (w1PerturbSub x₀ x₁)) hcross_mv
      rw [map_mul, map_mul, hA0_poly, hD0_poly] at hmap
      exact hmap
    obtain ⟨hd₁_dvd, ha₁_dvd_of_ne⟩ := dvd_linear_step_of_b0_zero hp hα_ndvd hM0 hcross_poly
    by_cases hd₁0 : d₁ = 0
    · -- `d₁ = 0` ⇒ `topBSub P + C c * topASub P` vanishes on `{W₀ = x₀, W₁ = (u₀, x₁, x₁, x₁)}`
      -- ⇒ `wronskianSub P w3_0Sub` vanishes identically on `{W₀ = x₀, W₁ = (u₀, x₁, x₁, x₁)}`!
      left
      have hsub0 : b₁_sub + C c * a₁_sub = 0 := by
        apply rename_injective (lowerInitSub 0) (lowerInitSub_injective 0)
        rw [map_add, map_mul, rename_C, map_zero]
        exact hd₁0
      have hcomb_van (u₀ : K) (w : Fin 6 → K) (y : Fin 4 → K) :
          eval (w1OneFreeProfile x₀ x₁ u₀ w y) (topBSub P) +
            c * eval (w1OneFreeProfile x₀ x₁ u₀ w y) (topASub P) = 0 := by
        let prof_x1 := w1DiagProfile x₀ x₁ w y
        have hupd : w1OneFreeProfile x₀ x₁ u₀ w y = update prof_x1 lagW1_0 u₀ := by
          funext v
          by_cases hv : v = lagW1_0
          · subst hv; rw [update_self]
            have hw1 : Cube.weight lagW1_0.1 = 1 := by decide
            simp only [w1OneFreeProfile, hw1, Nat.reduceEqDiff, ↓reduceIte]
          · rw [update_of_ne hv]
            dsimp only [w1OneFreeProfile, prof_x1, w1DiagProfile]
            simp [hv]
        rw [hupd]
        have hA_lin := eval_update_of_degreeOf_le_one (hA1 lagW1_0) prof_x1 u₀
        have hB_lin := eval_update_of_degreeOf_le_one (hB1 lagW1_0) prof_x1 u₀
        have hA_x1 := eval_update_of_degreeOf_le_one (hA1 lagW1_0) prof_x1 x₁
        have hB_x1 := eval_update_of_degreeOf_le_one (hB1 lagW1_0) prof_x1 x₁
        have hpx1_eq : update prof_x1 lagW1_0 x₁ = prof_x1 := by
          funext v
          by_cases hv : v = lagW1_0
          · subst hv; rw [update_self]
            have hw1 : Cube.weight lagW1_0.1 = 1 := by decide
            simp only [prof_x1, w1DiagProfile, hw1, Nat.reduceEqDiff, ↓reduceIte]
          · rw [update_of_ne hv]
        rw [hpx1_eq] at hA_x1 hB_x1
        have hval_x1 : eval prof_x1 (topBSub P) + c * eval prof_x1 (topASub P) = 0 := by
          have hA_ev := w1Diag_eq_mul_omega6 hA1 x₀ x₁ y
            (fun t w3 w4 w5 ↦ (hS0 x₀ x₁ t w3 w4 w5 _).1)
            (fun t w1 w2 w5 ↦ (hS1 x₀ x₁ t w1 w2 w5 _).1)
            (fun t w0 w2 w4 ↦ (hS2 x₀ x₁ t w0 w2 w4 _).1)
            (fun t w0 w1 w3 ↦ (hS3 x₀ x₁ t w0 w1 w3 _).1) w
          have hB_ev := w1Diag_eq_mul_omega6 hB1 x₀ x₁ y
            (fun t w3 w4 w5 ↦ (hS0 x₀ x₁ t w3 w4 w5 _).2)
            (fun t w1 w2 w5 ↦ (hS1 x₀ x₁ t w1 w2 w5 _).2)
            (fun t w0 w2 w4 ↦ (hS2 x₀ x₁ t w0 w2 w4 _).2)
            (fun t w0 w1 w3 ↦ (hS3 x₀ x₁ t w0 w1 w3 _).2) w
          dsimp only [prof_x1]
          rw [hA_ev, hB_ev, ← eval_w1DiagAlpha, ← eval_w1DiagBeta, hprop y]
          ring
        have hderiv_x1 : eval prof_x1 (pderiv lagW1_0 (topBSub P)) +
            c * eval prof_x1 (pderiv lagW1_0 (topASub P)) = 0 := by
          have hev := congrArg (MvPolynomial.eval prof_x1) hsub0
          rw [map_zero, map_add, map_mul, eval_C] at hev
          dsimp only [a₁_sub, b₁_sub] at hev
          rw [eval_aeval_eq, eval_aeval_eq, eval_w1ConstSub_eq_w1DiagProfile] at hev
          have hprof_eq : w1DiagProfile x₀ x₁ (fun s ↦ prof_x1 (lagW2Sub s))
              (fun m ↦ prof_x1 ⟨lagW3 m, lagW3_ne_top4V m⟩) = prof_x1 := by
            funext v
            dsimp only [prof_x1, w1DiagProfile, lagW2Sub]
            by_cases h0 : Cube.weight v.1 = 0
            · simp [h0]
            · by_cases h1 : Cube.weight v.1 = 1
              · simp [h1]
              · by_cases h2 : Cube.weight v.1 = 2
                · have hw2 : Cube.weight (lagW2 (lagW2Idx v.1)) = 2 := by
                    have : ∀ s : Fin 6, Cube.weight (lagW2 s) = 2 := by decide
                    exact this _
                  have hidx2 : lagW2Idx (lagW2 (lagW2Idx v.1)) = lagW2Idx v.1 := by
                    have : ∀ s : Fin 6, lagW2Idx (lagW2 s) = s := by decide
                    exact this _
                  simp [h2, hw2, hidx2]
                · have hw3 : Cube.weight (lagW3 (lagW3Idx v.1)) = 3 := weight_lagW3 _
                  have hidx3 : lagW3Idx (lagW3 (lagW3Idx v.1)) = lagW3Idx v.1 := by
                    have : ∀ m : Fin 4, lagW3Idx (lagW3 m) = m := by decide
                    exact this _
                  simp [h0, h1, h2, hw3, hidx3]
          rwa [hprof_eq] at hev
        linear_combination hB_lin + c * hA_lin - hB_x1 - c * hA_x1 + hval_x1 + (u₀ - x₁) * hderiv_x1
      intro u₀ w y
      have h0 := hcomb_van u₀ w (update y 0 0)
      have h1 := hcomb_van u₀ w (update y 0 1)
      have hupd_prof (t : K) : w1OneFreeProfile x₀ x₁ u₀ w (update y 0 t) =
          update (w1OneFreeProfile x₀ x₁ u₀ w y) w3_0Sub t := by
        funext v
        by_cases hv : v = w3_0Sub
        · subst hv; rw [update_self]
          have hw3 : Cube.weight w3_0Sub.1 = 3 := weight_lagW3 0
          have hne1 : w3_0Sub ≠ lagW1_0 := by decide
          have hidx0 : lagW3Idx w3_0Sub.1 = 0 := by decide
          dsimp only [w1OneFreeProfile]
          simp [hw3, hne1, hidx0]
        · rw [update_of_ne hv]
          dsimp only [w1OneFreeProfile]
          split_ifs with h0' h1' h2' h3'
          · rfl
          · rfl
          · rfl
          · rfl
          · have hne0 : lagW3Idx v.1 ≠ 0 := fun hidx ↦ by
              have hw3 : Cube.weight v.1 = 3 := by
                have := Cube.CountingCompletion.weight_le v.1
                have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
                omega
              have heq : v = w3_0Sub := by
                apply Subtype.ext
                have hlag : lagW3 (lagW3Idx v.1) = v.1 := by
                  have : ∀ u : Vertex 4, Cube.weight u = 3 → lagW3 (lagW3Idx u) = u := by decide
                  exact this v.1 hw3
                rw [← hlag, hidx]; rfl
              exact hv heq
            exact update_of_ne hne0 t y
      rw [hupd_prof 0] at h0
      rw [hupd_prof 1] at h1
      have hA_0 := eval_update_of_degreeOf_le_one (hA1 w3_0Sub) (w1OneFreeProfile x₀ x₁ u₀ w y) 0
      have hA_1 := eval_update_of_degreeOf_le_one (hA1 w3_0Sub) (w1OneFreeProfile x₀ x₁ u₀ w y) 1
      have hB_0 := eval_update_of_degreeOf_le_one (hB1 w3_0Sub) (w1OneFreeProfile x₀ x₁ u₀ w y) 0
      have hB_1 := eval_update_of_degreeOf_le_one (hB1 w3_0Sub) (w1OneFreeProfile x₀ x₁ u₀ w y) 1
      have hpd_rel : eval (w1OneFreeProfile x₀ x₁ u₀ w y) (pderiv w3_0Sub (topBSub P)) +
          c * eval (w1OneFreeProfile x₀ x₁ u₀ w y) (pderiv w3_0Sub (topASub P)) = 0 := by
        linear_combination (h1 - h0) - (hB_1 - hB_0) - c * (hA_1 - hA_0)
      have hval_rel := hcomb_van u₀ w y
      rw [wronskianSub, map_sub, map_mul, map_mul]
      linear_combination eval (w1OneFreeProfile x₀ x₁ u₀ w y) (pderiv w3_0Sub (topASub P)) * hval_rel -
        eval (w1OneFreeProfile x₀ x₁ u₀ w y) (topASub P) * hpd_rel
    · -- `d₁ ≠ 0` ⇒ `p ∣ a₁` and `p ∣ b₁`, hence `omega6W2 ∣ a₁_sub` and `omega6W2 ∣ b₁_sub`!
      right
      have ha₁_dvd : p ∣ a₁ := ha₁_dvd_of_ne hd₁0
      have hb₁_dvd : p ∣ b₁ := by
        have hsub : b₁ = d₁ - C c * a₁ := by dsimp only [d₁]; ring
        rw [hsub]
        exact dvd_sub hd₁_dvd (dvd_mul_of_dvd_right ha₁_dvd (C c))
      have hdvd_of_rename (F : MvPolynomial NonTop4 K)
          (hd : rename (lowerInitSub 0) (omega6W2 (K := K)) ∣ rename (lowerInitSub 0) F) :
          omega6W2 ∣ F := by
        by_cases hF0 : F = 0
        · rw [hF0]; exact dvd_zero _
        · by_contra hnd
          exact not_dvd_rename_of_not_dvd (lowerInitSub_injective 0) hF0 hnd hd
      exact ⟨hdvd_of_rename a₁_sub ha₁_dvd, hdvd_of_rename b₁_sub hb₁_dvd⟩

end LeafAlphaBezout

end IntegrableSystems.BHCC.GlobalO1LevelInf
