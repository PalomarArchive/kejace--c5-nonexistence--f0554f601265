/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1HZero

/-!
# World II, Subcase S2, `Sing {1}`: Theorem 1 & 1C — Global `constG0` / Polar Kill

Pure-kernel Lean 4 formalization of **Theorem 1 (1A, 1B, 1C)** — the global exclusion of the
entire `constG0` branch (`S_κ(b, s, w) B|_{𝒢₀} + P_κ(b, s, w) A|_{𝒢₀} ≡ 0` with `(S_κ, P_κ) ≠ (0, 0)`,
covering polar `A|_{𝒢₀} ≡ 0`, scalar constant `κ = k ∈ K`, and arbitrary nonconstant rational
`κ(b, s, w)` including `core`'s commuting `k(w)`) on `O1SingCell1` (`SingW3SuppEq Q {1}`),
across ALL four `Dom = ∅` strata (`w01`, `cancel`, `w02`, `core`).

## Proof Architecture
1. **Section 1 — Pure Algebraic Engines (characteristic-free / `[CharZero K]`):**
   - `mobius_root_kill` & `rat_root_kill`: Elementary finite-roots Möbius/rational-function
     injectivity lemmas (zero `AlgebraicClosure` or `FractionRing` needed).
   - `multiaffine3_eq_zero_of_diag`: Multiaffine `F(l₁, l₂, l₃)` vanishing on `l₂ = l₃` and
     `l₁ = l₂` vanishes identically.
   - `exists_eval_ne_zero_on_rat_graph`: Coprime `S_κ, P_κ ∈ K[b, s, w]` cannot both vanish on
     the rational graph `{w = P₃(0, b, s) / S₃(0, b, s)}`.
   - `eq_zero_of_uncollapse_wronskian_zero`: Polynomial uncollapsing step along equal lags when
     all 11 weight-≤ 2 Wronskians vanish.
2. **Section 2 — 5-Cube Collapses (`d0a01Collapse5`, `d0a04Collapse5`), Specializations (`S₁`, `S₂`),
   Axis Lemma, and `W_{l₀}|_{TP}(w,v,v) = 0 ⇒ h₀₂ + h₀₃ = 0 ⇒ l₃` Alive on `Fam₀`:**
   - All 5-cube incidences kernel-checked by `decide`.
   - `axis_indep_of_clearedGradX_zero`: 4-line polynomial Axis Lemma on `L₀`.
   - `s1Alive_y3_of_tp_wvv_of_hNe`: Differentiates `W_{l₀}|_{TP}(w, v, v) = 0` at the generic layer
     to get `h₀₂ + h₀₃ = 0`, forcing `rename s1Collapse4 (wronskianSub Q (w3Sub 3)) ≠ 0` when `H ≢ 0`.
3. **Section 3 — Shared 5-Step Global Engine (`d0a01` + `S₁` + `d0a04` + `S₂` + `TP0` Finish):**
   - `d0a01_cleared_linear_rel`: From `ConstG0 Q S_κ P_κ`, peels `Ψ₁` (via `hW1_s1` + Fact E),
     applies `(0, 1)` cross identity on `d0a01Collapse5`, and peels `a₀₁ = edgeY5 0 1` from `Ψ₀`.
   - `d0a04_cleared_linear_rel`: Under `hW3_s1`, peels `Ψ₄` via private `l₃`-pivots
     `(edgeY5 1 4, edgeY5 2 4, edgeY5 3 4)`, applies `(0, 4)` cross identity on `d0a04Collapse5`,
     and peels `a₀₄ = edgeY5 0 4` from `Ψ₀`.
   - `false_of_tp_wvv_and_wwv_of_constKw`: Multiaffine Step 5 finish against **Theorem TP0**.
4. **Section 4 — Theorems 1A, 1B, 1C, Nonconstant-`κ` Reduction (§2.2–§2.3), and Master Theorem 1:**
   - `false_of_polarG0` (**Theorem 1A**: `A|_{𝒢₀} ≡ 0`).
   - `false_of_constScalarG0` (**Theorem 1B**: `B|_{𝒢₀} + k A|_{𝒢₀} ≡ 0`, `k ∈ K`).
   - `false_of_core_ratKwG0` (**Theorem 1C**: `S_k(w) B|_{𝒢₀} + P_k(w) A|_{𝒢₀} ≡ 0` with `τ(Y; z,z,z,z) = f(z)`).
   - `false_of_constG0_allDeg` (**Master Theorem 1**, `[CharZero K]`, `AllDegCandidate`, `¬ InactiveLagHessZero Q`).
   - `false_of_constG0_singData` (**Master Theorem 1**, `SingData Q`, unconditional — combines with
     `World2S2ZSing1HZero.false_of_sing1_hZero` so `¬ InactiveLagHessZero Q` is not even needed!).
   - Explicit corollaries for `core`, `w02`, `w01`, `cancel`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelInf
open IntegrableSystems.BHCC.GlobalO1Branch2W2

/-! ## Section 1. Pure Algebraic Engines -/

section PolarPureAlgebra

variable {K : Type*} [Field K]

/-- **8-line Möbius Root Kill:** If a nonzero univariate polynomial `P : Polynomial K` vanishes on
`-(b₀ + t * b₁) / (a₀ + t * a₁)` for every `t : K` with `a₀ + t * a₁ ≠ 0` (where `(a₀, a₁) ≠ (0, 0)`),
then the Möbius determinant vanishes: `a₁ * b₀ - a₀ * b₁ = 0`. -/
theorem mobius_root_kill [Infinite K] {P : Polynomial K} (hP : P ≠ 0)
    {a₀ a₁ b₀ b₁ : K} (ha : a₀ ≠ 0 ∨ a₁ ≠ 0)
    (hvan : ∀ t : K, a₀ + t * a₁ ≠ 0 → P.eval (-(b₀ + t * b₁) / (a₀ + t * a₁)) = 0) :
    a₁ * b₀ - a₀ * b₁ = 0 := by
  classical
  by_contra hdet
  let D : Polynomial K := Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X
  have hD_ne : D ≠ 0 := by
    intro h0
    have c0 := congrArg (fun f : Polynomial K ↦ f.coeff 0) h0
    have c1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) h0
    simp [D] at c0 c1
    rcases ha with h | h <;> exact h (by assumption)
  have hlin_ne (c : K) :
      Polynomial.C (b₀ + c * a₀) + Polynomial.C (b₁ + c * a₁) * Polynomial.X ≠ 0 := by
    intro h0
    have c0 := congrArg (fun f : Polynomial K ↦ f.coeff 0) h0
    have c1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) h0
    simp at c0 c1
    exact hdet (by linear_combination a₁ * c0 - a₀ * c1)
  let bad : Finset K :=
    D.roots.toFinset ∪
    P.roots.toFinset.biUnion fun c ↦
      (Polynomial.C (b₀ + c * a₀) + Polynomial.C (b₁ + c * a₁) * Polynomial.X).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have hDt : a₀ + t * a₁ ≠ 0 := by
    intro h0; apply ht
    refine Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr ?_))
    simp [D]; linear_combination h0
  set z := -(b₀ + t * b₁) / (a₀ + t * a₁)
  have hz_mem : z ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hvan t hDt))
  have ht_root : (Polynomial.C (b₀ + z * a₀) + Polynomial.C (b₁ + z * a₁) * Polynomial.X).eval t = 0 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, z]
    field_simp [hDt]; ring
  apply ht
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hz_mem,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hlin_ne z)).mpr ht_root)⟩)

/-- **Rational-Function Root Kill:** If a nonzero polynomial `P : Polynomial K` vanishes on
`p.eval t / q.eval t` for all `t : K` with `q.eval t ≠ 0` (`q ≠ 0`), then
`p.derivative * q - p * q.derivative = 0`. -/
theorem rat_root_kill [Infinite K] {P p q : Polynomial K} (hP : P ≠ 0) (hq : q ≠ 0)
    (hvan : ∀ t : K, q.eval t ≠ 0 → P.eval (p.eval t / q.eval t) = 0) :
    p.derivative * q - p * q.derivative = 0 := by
  classical
  by_contra hw
  have hlin_ne (c : K) : p - Polynomial.C c * q ≠ 0 := by
    intro h0
    have hpeq : p = Polynomial.C c * q := sub_eq_zero.mp h0
    apply hw; rw [hpeq, Polynomial.derivative_C_mul]; ring
  let bad : Finset K :=
    q.roots.toFinset ∪
    P.roots.toFinset.biUnion fun c ↦ (p - Polynomial.C c * q).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have hqt : q.eval t ≠ 0 := fun h ↦ ht
    (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h)))
  set z := p.eval t / q.eval t
  have hz_mem : z ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hvan t hqt))
  have ht_root : (p - Polynomial.C z * q).eval t = 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, z]
    field_simp [hqt]; ring
  apply ht
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hz_mem,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hlin_ne z)).mpr ht_root)⟩)

/-- **Step 5 Multiaffine Vanishing Lemma:**
A multiaffine polynomial `F(l₁, l₂, l₃)` over an infinite field `K` (of `char ≠ 2`, e.g. `[CharZero K]`)
vanishing on `l₂ = l₃` and on `l₁ = l₂` is identically zero. -/
theorem multiaffine3_eq_zero_of_diag [CharZero K] {F : MvPolynomial (Fin 3) K}
    (h0 : F.degreeOf 0 ≤ 1) (h1 : F.degreeOf 1 ≤ 1) (h2 : F.degreeOf 2 ≤ 1)
    (hwvv : ∀ w v : K, eval ![w, v, v] F = 0)
    (hwwv : ∀ w v : K, eval ![w, w, v] F = 0) :
    F = 0 := by
  -- Expand `F(l₁, l₂, l₃)` at `0` using `multiaffine_taylor1` three times!
  have hdeg_pd {G : MvPolynomial (Fin 3) K} (i j : Fin 3) (hG : G.degreeOf j ≤ 1) :
      (pderiv i G).degreeOf j ≤ 1 := (degreeOf_pderiv_le' i j G).trans hG
  have hexp (a b c : K) :
      eval ![a, b, c] F =
        eval 0 F +
        eval 0 (pderiv 0 F) * a +
        eval 0 (pderiv 1 F) * b +
        eval 0 (pderiv 2 F) * c +
        eval 0 (pderiv 0 (pderiv 1 F)) * a * b +
        eval 0 (pderiv 0 (pderiv 2 F)) * a * c +
        eval 0 (pderiv 1 (pderiv 2 F)) * b * c +
        eval 0 (pderiv 0 (pderiv 1 (pderiv 2 F))) * a * b * c := by
    have hu2 : ![a, b, c] = update ![a, b, 0] 2 c := by funext i; fin_cases i <;> rfl
    have hu20 : update ![a, b, 0] 2 0 = ![a, b, 0] := by funext i; fin_cases i <;> rfl
    have hu1 : ![a, b, 0] = update ![a, 0, 0] 1 b := by funext i; fin_cases i <;> rfl
    have hu10 : update ![a, 0, 0] 1 0 = ![a, 0, 0] := by funext i; fin_cases i <;> rfl
    have hu0 : ![a, 0, 0] = update (0 : Fin 3 → K) 0 a := by funext i; fin_cases i <;> rfl
    have hu00 : update (0 : Fin 3 → K) 0 0 = 0 := by funext i; fin_cases i <;> rfl
    rw [hu2, multiaffine_taylor1 h2 _ c 0, hu20]
    rw [hu1, multiaffine_taylor1 h1 _ b 0, multiaffine_taylor1 (hdeg_pd 2 1 h1) _ b 0, hu10]
    rw [hu0, multiaffine_taylor1 h0 _ a 0, multiaffine_taylor1 (hdeg_pd 1 0 h0) _ a 0,
      multiaffine_taylor1 (hdeg_pd 2 0 h0) _ a 0,
      multiaffine_taylor1 (hdeg_pd 1 0 (hdeg_pd 2 0 h0)) _ a 0, hu00]
    ring
  set c0 := eval 0 F
  set c1 := eval 0 (pderiv 0 F)
  set c2 := eval 0 (pderiv 1 F)
  set c3 := eval 0 (pderiv 2 F)
  set c12 := eval 0 (pderiv 0 (pderiv 1 F))
  set c13 := eval 0 (pderiv 0 (pderiv 2 F))
  set c23 := eval 0 (pderiv 1 (pderiv 2 F))
  set c123 := eval 0 (pderiv 0 (pderiv 1 (pderiv 2 F)))
  have e000 := hwvv 0 0; rw [hexp] at e000
  have e100 := hwvv 1 0; rw [hexp] at e100
  have e011 := hwvv 0 1; rw [hexp] at e011
  have e022 := hwvv 0 2; rw [hexp] at e022
  have e111 := hwvv 1 1; rw [hexp] at e111
  have e122 := hwvv 1 2; rw [hexp] at e122
  have e001 := hwwv 0 1; rw [hexp] at e001
  have e110 := hwwv 1 0; rw [hexp] at e110
  have h2ne : (2 : K) ≠ 0 := by norm_num
  have hc0 : c0 = 0 := by linear_combination e000
  have hc1 : c1 = 0 := by linear_combination e100 - e000
  have hc3 : c3 = 0 := by linear_combination e001 - e000
  have hc23 : c23 = 0 := by
    have h : 2 * c23 = 0 := by linear_combination e022 - 2 * e011 + e000
    exact (mul_eq_zero.mp h).resolve_left h2ne
  have hc2 : c2 = 0 := by linear_combination e011 - e000 - hc3 - hc23
  have hc12 : c12 = 0 := by linear_combination e110 - e000 - hc1 - hc2
  have hc123 : c123 = 0 := by
    have h : 2 * c123 = 0 := by
      linear_combination (e122 - e022) - 2 * (e111 - e011) + (e100 - e000)
    exact (mul_eq_zero.mp h).resolve_left h2ne
  have hc13 : c13 = 0 := by
    linear_combination e111 - e011 - hc1 - hc12 - hc123
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun x _ ↦ ?_
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rw [hx, hexp]
  change c0 + c1 * x 0 + c2 * x 1 + c3 * x 2 + c12 * x 0 * x 1 + c13 * x 0 * x 2 +
    c23 * x 1 * x 2 + c123 * x 0 * x 1 * x 2 = 0
  rw [hc0, hc1, hc2, hc3, hc12, hc13, hc23, hc123]; ring

/-- Divisibility of `S^d * F` by `S * X 2 - P` when `F : MvPolynomial (Fin 3) K` vanishes on
`{w = P(b, s) / S(b, s)}` (`2 ∉ S.vars, P.vars`, `S ≠ 0`). Pure ring algebra — no `FractionRing`! -/
private theorem dvd_pow_mul_of_rat_graph_vanish [Infinite K]
    {S P F : MvPolynomial (Fin 3) K} (hS_ne : S ≠ 0)
    (hS2 : (2 : Fin 3) ∉ S.vars) (hP2 : (2 : Fin 3) ∉ P.vars)
    (hvan : ∀ a b : K, eval ![a, b, 0] S ≠ 0 →
      eval ![a, b, eval ![a, b, 0] P / eval ![a, b, 0] S] F = 0) :
    (S * X 2 - P) ∣ S ^ (F.degreeOf 2) * F := by
  let d := F.degreeOf 2
  -- Write `S^d * F = (S * X 2 - P) * Q + R` where `2 ∉ R.vars` by term-by-term congruence!
  have hmon_dvd (k : ℕ) (hk : k ≤ d) :
      ∃ q : MvPolynomial (Fin 3) K,
        S ^ d * X (2 : Fin 3) ^ k = (S * X 2 - P) * q + S ^ (d - k) * P ^ k := by
    obtain ⟨q₀, hq₀⟩ : (S * X 2 - P) ∣ (S * X 2) ^ k - P ^ k := sub_dvd_pow_sub_pow (S * X 2) P k
    refine ⟨S ^ (d - k) * q₀, ?_⟩
    have hsplit : S ^ d = S ^ (d - k) * S ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
    calc S ^ d * X (2 : Fin 3) ^ k
        = S ^ (d - k) * (S * X 2) ^ k := by rw [hsplit, mul_pow]; ring
      _ = S ^ (d - k) * ((S * X 2) ^ k - P ^ k) + S ^ (d - k) * P ^ k := by ring
      _ = (S * X 2 - P) * (S ^ (d - k) * q₀) + S ^ (d - k) * P ^ k := by rw [hq₀]; ring
  have hdecomp : ∃ Q R : MvPolynomial (Fin 3) K,
      (2 : Fin 3) ∉ R.vars ∧ S ^ d * F = (S * X 2 - P) * Q + R := by
    have hterm : ∀ m ∈ F.support, ∃ q r : MvPolynomial (Fin 3) K,
        (2 : Fin 3) ∉ r.vars ∧
        S ^ d * monomial m (F.coeff m) = (S * X 2 - P) * q + r := by
      intro m hm
      have hmk : m 2 ≤ d := MvPolynomial.le_degreeOf_of_mem_support 2 hm
      obtain ⟨q₀, hq₀⟩ := hmon_dvd (m 2) hmk
      let m' : Fin 3 →₀ ℕ := m - Finsupp.single 2 (m 2)
      have hm_eq : m = m' + Finsupp.single 2 (m 2) := by
        ext j; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : j = 2
        · subst hj; simp
        · simp [Ne.symm hj]
      have hmon_split : monomial m (F.coeff m) = monomial m' (F.coeff m) * X (2 : Fin 3) ^ m 2 := by
        rw [X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← hm_eq]
      have hm'_not2 : (2 : Fin 3) ∉ (monomial m' (F.coeff m)).vars := by
        intro h2
        obtain ⟨s, hs, hs2⟩ := (mem_vars_iff_mem_support 2).mp h2
        have hs_eq : s = m' := by
          by_contra hne
          have hc := mem_support_iff.mp hs
          rw [coeff_monomial, ite_eq_right (Ne.symm hne)] at hc
          exact hc rfl
        rw [hs_eq] at hs2
        have : m' 2 = 0 := by simp [m']
        exact Finsupp.mem_support_iff.mp hs2 this
      refine ⟨monomial m' (F.coeff m) * q₀, monomial m' (F.coeff m) * (S ^ (d - m 2) * P ^ m 2), ?_, ?_⟩
      · intro h2
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with hA | hB
        · exact hm'_not2 hA
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hB) with hB1 | hB2
          · exact hS2 (MvPolynomial.vars_pow S _ hB1)
          · exact hP2 (MvPolynomial.vars_pow P _ hB2)
      · rw [hmon_split]
        calc S ^ d * (monomial m' (F.coeff m) * X (2 : Fin 3) ^ m 2)
            = monomial m' (F.coeff m) * (S ^ d * X (2 : Fin 3) ^ m 2) := by ring
          _ = monomial m' (F.coeff m) * ((S * X 2 - P) * q₀ + S ^ (d - m 2) * P ^ m 2) := by rw [hq₀]
          _ = (S * X 2 - P) * (monomial m' (F.coeff m) * q₀) +
                monomial m' (F.coeff m) * (S ^ (d - m 2) * P ^ m 2) := by ring
    classical
    choose qf rf hrf_not hrf_eq using hterm
    refine ⟨∑ m ∈ F.support.attach, qf m.1 m.2, ∑ m ∈ F.support.attach, rf m.1 m.2, ?_, ?_⟩
    · intro h2
      obtain ⟨m, _, hm2⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ h2)
      exact hrf_not m.1 m.2 hm2
    · conv_lhs => rw [F.as_sum]
      rw [Finset.mul_sum, ← Finset.sum_attach F.support, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ hrf_eq m.1 m.2
  obtain ⟨Q, R, hR2, hSR⟩ := hdecomp
  have hR0 : R = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hS_ne fun x hx ↦ ?_
    have hx_eq : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    have hSx : eval ![x 0, x 1, 0] S ≠ 0 := by
      rwa [show eval ![x 0, x 1, 0] S = eval x S from eval_congr_vars fun i hi ↦ by
        fin_cases i
        · rfl
        · rfl
        · exact absurd hi hS2]
    set r := eval ![x 0, x 1, 0] P / eval ![x 0, x 1, 0] S
    have hev := congrArg (MvPolynomial.eval ![x 0, x 1, r]) hSR
    simp only [map_add, map_mul, map_sub, map_pow, eval_X] at hev
    have hSr : eval ![x 0, x 1, r] S = eval ![x 0, x 1, 0] S :=
      eval_congr_vars fun i hi ↦ by
        fin_cases i
        · rfl
        · rfl
        · exact absurd hi hS2
    have hPr : eval ![x 0, x 1, r] P = eval ![x 0, x 1, 0] P :=
      eval_congr_vars fun i hi ↦ by
        fin_cases i
        · rfl
        · rfl
        · exact absurd hi hP2
    have hRr : eval ![x 0, x 1, r] R = eval x R :=
      eval_congr_vars fun i hi ↦ by
        fin_cases i
        · rfl
        · rfl
        · exact absurd hi hR2
    rw [hvan (x 0) (x 1) hSx, mul_zero, hSr, hPr, hRr] at hev
    have hlin0 : eval ![x 0, x 1, 0] S * r - eval ![x 0, x 1, 0] P = 0 := by
      dsimp only [r]; field_simp [hSx]; ring
    change (0 : K) = (eval ![x 0, x 1, 0] S * r - eval ![x 0, x 1, 0] P) * _ + eval x R at hev
    rw [hlin0, zero_mul, zero_add] at hev
    exact hev.symm
  rw [hR0, add_zero] at hSR
  exact ⟨Q, hSR⟩

/-- Coprime `S_κ, P_κ : MvPolynomial (Fin 3) K` cannot both vanish on `{w = P(b, s) / S(b, s)}`. -/
private theorem exists_eval_ne_zero_on_rat_graph [Infinite K]
    {S P S_κ P_κ : MvPolynomial (Fin 3) K} (hS_ne : S ≠ 0)
    (hS2 : (2 : Fin 3) ∉ S.vars) (hP2 : (2 : Fin 3) ∉ P.vars)
    (hcop : ∀ r : MvPolynomial (Fin 3) K, r ∣ P_κ → r ∣ S_κ → IsUnit r) :
    ∃ a b : K, eval ![a, b, 0] S ≠ 0 ∧
      (eval ![a, b, eval ![a, b, 0] P / eval ![a, b, 0] S] S_κ ≠ 0 ∨
        eval ![a, b, eval ![a, b, 0] P / eval ![a, b, 0] S] P_κ ≠ 0) := by
  by_contra hnot
  push Not at hnot
  have hS_dvd := dvd_pow_mul_of_rat_graph_vanish hS_ne hS2 hP2 (fun a b h ↦ (hnot a b h).1)
  have hP_dvd := dvd_pow_mul_of_rat_graph_vanish hS_ne hS2 hP2 (fun a b h ↦ (hnot a b h).2)
  let M : MvPolynomial (Fin 3) K := S * X 2 - P
  have hM_has2 : (2 : Fin 3) ∈ M.vars := by
    by_contra h2
    obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hS_ne
    have h0 := eval_congr_vars (a := update g 2 0) (b := update g 2 1) (p := M) fun i hi ↦ by
      fin_cases i
      · simp
      · simp
      · exact absurd hi h2
    simp only [M, map_sub, map_mul, eval_X, update_self] at h0
    have hS0 : eval (update g 2 0) S = eval g S :=
      eval_congr_vars fun i hi ↦ update_of_ne (fun h ↦ hS2 (by subst h; exact hi)) 0 g
    have hS1 : eval (update g 2 1) S = eval g S :=
      eval_congr_vars fun i hi ↦ update_of_ne (fun h ↦ hS2 (by subst h; exact hi)) 1 g
    have hP0 : eval (update g 2 0) P = eval g P :=
      eval_congr_vars fun i hi ↦ update_of_ne (fun h ↦ hP2 (by subst h; exact hi)) 0 g
    have hP1 : eval (update g 2 1) P = eval g P :=
      eval_congr_vars fun i hi ↦ update_of_ne (fun h ↦ hP2 (by subst h; exact hi)) 1 g
    rw [hS0, hS1, hP0, hP1] at h0
    exact hg (by linear_combination -h0)
  have hM_ne : M ≠ 0 := fun h0 ↦ by rw [h0, MvPolynomial.vars_0] at hM_has2; exact Finset.notMem_empty _ hM_has2
  obtain ⟨f, hf_prime, hf_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors M hM_ne
  obtain ⟨r, hr_mem, hr_has2⟩ : ∃ r ∈ f, (2 : Fin 3) ∈ r.vars := by
    by_contra hnone; push Not at hnone
    obtain ⟨u_unit, hu_eq⟩ := hf_assoc
    have hprod_not : (2 : Fin 3) ∉ (f.prod : MvPolynomial (Fin 3) K).vars := by
      clear u_unit hu_eq hf_prime
      induction f using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.prod_cons]; intro hm
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hnone a (Multiset.mem_cons_self a s) h1
        · exact ih (fun b hb ↦ hnone b (Multiset.mem_cons_of_mem hb)) h2
    have hu_not : (2 : Fin 3) ∉ (u_unit : MvPolynomial (Fin 3) K).vars := by
      intro hm
      have hdeg_pos : 0 < (u_unit : MvPolynomial (Fin 3) K).totalDegree := by
        obtain ⟨m, hm_supp, hm2⟩ := (mem_vars_iff_mem_support 2).mp hm
        have hpos : 0 < m 2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm2)
        have hle : m 2 ≤ (u_unit : MvPolynomial (Fin 3) K).totalDegree :=
          le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm2)
            (Finset.le_sup (f := fun s : Fin 3 →₀ ℕ ↦ s.sum fun _ e ↦ e) hm_supp)
        omega
      obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp u_unit.isUnit
      have hinv_ne : inv ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hinv, h0, mul_zero])
      have hu_ne : (u_unit : MvPolynomial (Fin 3) K) ≠ 0 := u_unit.ne_zero
      -- Use `polyInVar` in variable 2: `polyInVar 2 g u_unit * polyInVar 2 g inv = 1`, so `natDegree = 0`!
      obtain ⟨m, hm_supp, hm2⟩ := (mem_vars_iff_mem_support 2).mp hm
      have h2pos : 0 < m 2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm2)
      -- Even simpler: `totalDegree = 0` via `eval` at `update g 2 t` is constant because `u * inv = 1`!
      have hconst : ∀ g : Fin 3 → K, ∀ t : K,
          eval (update g 2 t) (u_unit : MvPolynomial (Fin 3) K) = eval (update g 2 0) (u_unit : MvPolynomial (Fin 3) K) := by
        intro g t
        have hmul1 : polyInVar 2 g (u_unit : MvPolynomial (Fin 3) K) * polyInVar 2 g inv = 1 := by
          rw [polyInVar, polyInVar, ← map_mul, hinv, map_one]
        have hdeg0 : (polyInVar 2 g (u_unit : MvPolynomial (Fin 3) K)).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨polyInVar 2 g inv, hmul1⟩)
        have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have ht1 := eval_polyInVar 2 g (u_unit : MvPolynomial (Fin 3) K) t
        have ht0 := eval_polyInVar 2 g (u_unit : MvPolynomial (Fin 3) K) 0
        rw [← ht1, ← ht0, hC, Polynomial.eval_C, Polynomial.eval_C]
      have hsub0 : (u_unit : MvPolynomial (Fin 3) K) - evalZeroVar 2 (u_unit : MvPolynomial (Fin 3) K) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun g _ ↦ ?_
        rw [map_sub, eval_evalZeroVar]
        have := hconst g (g 2)
        rw [update_eq_self] at this
        exact sub_eq_zero.mpr this
      have heq := sub_eq_zero.mp hsub0
      rw [heq] at hm
      exact notMem_vars_evalZeroVar 2 _ hm
    rw [← hu_eq] at hM_has2
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hM_has2) with h1 | h2
    · exact hprod_not h1
    · exact hu_not h2
  have hr_prime : Prime r := hf_prime r hr_mem
  have hr_dvd_M : r ∣ M := (Multiset.dvd_prod hr_mem).trans hf_assoc.dvd
  have hr_not_dvd_S : ¬ (r ∣ S) := by
    rintro ⟨t, hrt⟩
    have ht_ne : t ≠ 0 := fun h0 ↦ hS_ne (by rw [hrt, h0, mul_zero])
    -- Pick a point where `r` is nonconstant in `2` (since `2 ∈ r.vars`) while `S` is constant in `2`!
    have hnot_const : ∃ g : Fin 3 → K, (polyInVar 2 g r).natDegree ≠ 0 := by
      by_contra hall; push Not at hall
      have hsub0 : r - evalZeroVar 2 r = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun g _ ↦ ?_
        rw [map_sub, eval_evalZeroVar]
        have hC := Polynomial.eq_C_of_natDegree_eq_zero (hall g)
        have ht1 := eval_polyInVar 2 g r (g 2)
        have ht0 := eval_polyInVar 2 g r 0
        rw [update_eq_self] at ht1
        rw [← ht1, ← ht0, hC, Polynomial.eval_C, Polynomial.eval_C, sub_self]
      have := sub_eq_zero.mp hsub0
      rw [this] at hr_has2; exact notMem_vars_evalZeroVar 2 _ hr_has2
    obtain ⟨g₀, hg₀⟩ := hnot_const
    -- Actually, find a single point `g` where `eval g t ≠ 0` AND `(polyInVar 2 g r).natDegree ≥ 1`!
    -- Even simpler: `pderiv` or just `r(update g 2 t₁) ≠ r(update g 2 t₂)` is a nonzero polynomial in `g`!
    obtain ⟨t₁, t₂, hne_r⟩ : ∃ t₁ t₂ : K, eval (update g₀ 2 t₁) r ≠ eval (update g₀ 2 t₂) r := by
      by_contra hsame; push Not at hsame
      apply hg₀
      have hC : polyInVar 2 g₀ r = Polynomial.C (eval (update g₀ 2 0) r) := by
        classical
        by_contra hne'
        let q := polyInVar 2 g₀ r - Polynomial.C (eval (update g₀ 2 0) r)
        have hq : q ≠ 0 := sub_ne_zero.mpr hne'
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset q.roots.toFinset
        apply ht; refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr ?_)
        simp only [q, Polynomial.IsRoot, Polynomial.eval_sub, eval_polyInVar, Polynomial.eval_C]
        exact sub_eq_zero.mpr (hsame t 0)
      rw [hC, Polynomial.natDegree_C]
    let D_r : MvPolynomial (Fin 3) K :=
      MvPolynomial.aeval ![X 0, X 1, C t₁] r - MvPolynomial.aeval ![X 0, X 1, C t₂] r
    have hDr_ev (g : Fin 3 → K) : eval g D_r = eval (update g 2 t₁) r - eval (update g 2 t₂) r := by
      have haux (c : K) : ∀ F : MvPolynomial (Fin 3) K,
          eval g (MvPolynomial.aeval ![X 0, X 1, C c] F) = eval (update g 2 c) F := fun F ↦ by
        induction F using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p i ih =>
          rw [map_mul, map_mul, map_mul, aeval_X, eval_X, ih]
          congr 1; fin_cases i <;> simp
      dsimp only [D_r]; rw [map_sub, haux t₁ r, haux t₂ r]
    have hDr_ne : D_r ≠ 0 := fun h0 ↦ hne_r (sub_eq_zero.mp (by
      have := congrArg (MvPolynomial.eval g₀) h0; rwa [map_zero, hDr_ev] at this))
    obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hDr_ne ht_ne)
    rw [map_mul, hDr_ev] at hg
    have hpr_ne_const : (polyInVar 2 g r).natDegree ≠ 0 := by
      intro h0
      have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
      apply left_ne_zero_of_mul hg
      rw [← eval_polyInVar 2 g r t₁, ← eval_polyInVar 2 g r t₂, hC, Polynomial.eval_C,
        Polynomial.eval_C, sub_self]
    have hpr_ne : polyInVar 2 g r ≠ 0 := fun h0 ↦ hpr_ne_const (by rw [h0, Polynomial.natDegree_zero])
    have hpt_ne : polyInVar 2 g t ≠ 0 := fun h0 ↦ right_ne_zero_of_mul hg (by
      have := congrArg (fun q : Polynomial K ↦ q.eval (g 2)) h0
      rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this)
    have hpS_C : polyInVar 2 g S = Polynomial.C (eval g S) := by
      classical
      by_contra hne'
      let q := polyInVar 2 g S - Polynomial.C (eval g S)
      have hq : q ≠ 0 := sub_ne_zero.mpr hne'
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset q.roots.toFinset
      apply hc; refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr ?_)
      simp only [q, Polynomial.IsRoot, Polynomial.eval_sub, eval_polyInVar, Polynomial.eval_C]
      exact sub_eq_zero.mpr (eval_congr_vars fun i hi ↦ update_of_ne (fun h ↦ hS2 (by subst h; exact hi)) c g)
    have hmul : polyInVar 2 g S = polyInVar 2 g r * polyInVar 2 g t := by
      rw [hrt, polyInVar, map_mul]; rfl
    have hdegS : (polyInVar 2 g S).natDegree = 0 := by rw [hpS_C, Polynomial.natDegree_C]
    rw [hmul, Polynomial.natDegree_mul hpr_ne hpt_ne] at hdegS
    omega
  have hr_dvd_S_κ : r ∣ S_κ := by
    have h1 := hr_dvd_M.trans hS_dvd
    rcases hr_prime.dvd_or_dvd h1 with hpow | hSk
    · exact absurd (hr_prime.dvd_of_dvd_pow hpow) hr_not_dvd_S
    · exact hSk
  have hr_dvd_P_κ : r ∣ P_κ := by
    have h1 := hr_dvd_M.trans hP_dvd
    rcases hr_prime.dvd_or_dvd h1 with hpow | hPk
    · exact absurd (hr_prime.dvd_of_dvd_pow hpow) hr_not_dvd_S
    · exact hPk
  exact hr_prime.not_isUnit (hcop r hr_dvd_P_κ hr_dvd_S_κ)

/-- **10-Line Uncollapsing Lemma:** If `A, F : MvPolynomial σ K` have `degreeOf v ≤ 1`,
`A * pderiv v F - pderiv v A * F = 0` on a collapse `c` that fixes `v` uniquely, and `F` vanishes
after identifying `v ↦ v₀` (where `A` stays nonzero), then `F` vanishes on `c` itself! -/
private theorem eq_zero_of_uncollapse_wronskian_zero [Infinite K] {σ : Type*} [DecidableEq σ]
    [Fintype σ] {A F : MvPolynomial σ K} {v v₀ : σ}
    (hA_deg : A.degreeOf v ≤ 1) (hF_deg : F.degreeOf v ≤ 1)
    (hW0 : A * pderiv v F - pderiv v A * F = 0)
    (hA_coll : rename (update id v v₀) A ≠ 0)
    (hF_coll : rename (update id v v₀) F = 0) :
    F = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA_coll fun g hg ↦ ?_
  rw [eval_rename] at hg
  have hFg0 : eval (g ∘ update id v v₀) F = 0 := by
    have := congrArg (MvPolynomial.eval g) hF_coll; rwa [map_zero, eval_rename] at this
  have hcomp : g ∘ update id v v₀ = update g v (g v₀) := by
    funext u; dsimp only [Function.comp_apply]
    by_cases hu : u = v
    · subst hu; simp
    · simp [hu]
  rw [hcomp] at hg hFg0
  have hA_g := eval_update_linear hA_deg g (g v)
  have hF_g := eval_update_linear hF_deg g (g v)
  rw [update_eq_self] at hA_g hF_g
  have hA_0 := eval_update_linear hA_deg g (g v₀)
  have hF_0 := eval_update_linear hF_deg g (g v₀)
  have hWg : eval g (evalZeroVar v A) * eval g (pderiv v F) -
      eval g (pderiv v A) * eval g (evalZeroVar v F) = 0 := by
    have h1 := congrArg (MvPolynomial.eval g) hW0
    rw [map_zero, map_sub, map_mul, map_mul, hA_g, hF_g] at h1
    linear_combination h1
  have h0 : eval g (evalZeroVar v F) + g v₀ * eval g (pderiv v F) = 0 := hF_0.symm.trans hFg0
  have hmul : eval (update g v (g v₀)) A * eval g F = 0 := by
    rw [hA_0, hF_g]
    linear_combination
      (eval g (evalZeroVar v A) + g v * eval g (pderiv v A)) * h0 + (g v - g v₀) * hWg
  exact (mul_eq_zero.mp hmul).resolve_left hg

private theorem pderiv_comm_pk {σ : Type*} [DecidableEq σ] (i j : σ) (P : MvPolynomial σ K) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  ext m
  simp only [coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · have hadd : m + Finsupp.single i 1 + Finsupp.single j 1 =
        m + Finsupp.single j 1 + Finsupp.single i 1 := by
      ext k; simp [Finsupp.add_apply]; omega
    rw [hadd]
    simp only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hij, ite_eq_right (Ne.symm hij),
      add_zero]
    ring

end PolarPureAlgebra

/-! ## Section 2. 5-Cube Collapses `d0a01Collapse5`, `d0a04Collapse5`, Specializations `S₁`, `S₂`,
and Axis / Hessian Bridges -/

section PolarCollapses

variable {K : Type*} [Field K]

/-- `𝒟₀` enlarged with `a₀₁ = edgeY5 0 1` free:
collapses weight 1, 2, and remaining weight 3 on `L₀` (`w 0 = false`), keeping `a₀₁` and all 11
vertices `Y` (`w 0 = true`) fixed. -/
def d0a01Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w.1 0 = false ∧ Cube.weight w.1 = 1 then w1Init 1
  else if w.1 0 = false ∧ Cube.weight w.1 = 2 then w2Init 1 2 (by decide)
  else if w.1 0 = false ∧ Cube.weight w.1 = 3 ∧ w ≠ edgeY5 0 1 (by decide) then edgeY5 0 2 (by decide)
  else w

/-- `𝒟₀` enlarged with `a₀₄ = edgeY5 0 4` free:
collapses weight 1, 2, and remaining weight 3 on `L₀` (`w 0 = false`), keeping `a₀₄` and all 11
vertices `Y` (`w 0 = true`) fixed. -/
def d0a04Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w.1 0 = false ∧ Cube.weight w.1 = 1 then w1Init 1
  else if w.1 0 = false ∧ Cube.weight w.1 = 2 then w2Init 1 2 (by decide)
  else if w.1 0 = false ∧ Cube.weight w.1 = 3 ∧ w ≠ edgeY5 0 4 (by decide) then edgeY5 0 1 (by decide)
  else w

/-- Collapse of `NonTop4` onto the `l₀`-axis through the layered point (`l₁ = l₂ = l₃ = w3Sub 1`). -/
def axis0Collapse4 (u : NonTop4) : NonTop4 :=
  if Cube.weight u.1 = 1 then w1Sub 0
  else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide)
  else if u = w3Sub 0 then w3Sub 0
  else if Cube.weight u.1 = 3 then w3Sub 1
  else u

/-- Collapse of `NonTop4` onto the `l₃`-axis through the layered point (`l₀ = l₁ = l₂ = w3Sub 0`). -/
def axis3Collapse4 (u : NonTop4) : NonTop4 :=
  if Cube.weight u.1 = 1 then w1Sub 0
  else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide)
  else if u = w3Sub 3 then w3Sub 3
  else if Cube.weight u.1 = 3 then w3Sub 0
  else u

/-- `S₁` specialization map from `InitialVertex 4` into `Fin 8` = `(x₀, x₁, x₂, x₃, b, s, v, w)`
(with `a₀₁` sent to `x₃` as it does not appear in `L₂, L₃, L₄` or `Y`). -/
def s1SpecMap (u : InitialVertex 4) : Fin 8 :=
  let u' := d0a01Collapse5 u
  if u'.1 0 = false then
    if Cube.weight u'.1 = 0 then 0
    else if Cube.weight u'.1 = 1 then 1
    else if Cube.weight u'.1 = 2 then 2
    else 3
  else
    if Cube.weight u'.1 = 1 then 4
    else if Cube.weight u'.1 = 2 then 5
    else if u'.1 1 = true then 6
    else 7

/-- `S₂` specialization map from `InitialVertex 4` into `Fin 8` = `(x₀, x₁, x₂, x₃, b, s, v, w)`
(with `a₀₄` sent to `x₃` as it does not appear in `L₁, L₂, L₃` or `Y`). -/
def s2SpecMap (u : InitialVertex 4) : Fin 8 :=
  let u' := d0a04Collapse5 u
  if u'.1 0 = false then
    if Cube.weight u'.1 = 0 then 0
    else if Cube.weight u'.1 = 1 then 1
    else if Cube.weight u'.1 = 2 then 2
    else 3
  else
    if Cube.weight u'.1 = 1 then 4
    else if Cube.weight u'.1 = 2 then 5
    else if u'.1 4 = false then 6
    else 7

/-- The common lower face `L** = (x₀; b, x₁, x₁, x₁; s, s, s, x₂, x₂, x₂; x₃, w, v, v)` under `S₁`. -/
def s1LowerMap (u : NonTop4) : Fin 8 := s1SpecMap (lowerInitSub 2 u)

/-- The common lower face `L*** = (x₀; b, x₁, x₁, x₁; s, s, s, x₂, x₂, x₂; x₃, w, w, v)` under `S₂`. -/
def s2LowerMap (u : NonTop4) : Fin 8 := s2SpecMap (lowerInitSub 1 u)

/-- The `Y|_{S₁}` direct coordinates of `U₀` (mapping weight-≤ 2 slots to `b, s, v, w` in `Fin 8`). -/
def s1UpperDirectMap (u : NonTop4) : Fin 8 := s1SpecMap (upperInitMap 0 u)

/-- The `Y|_{S₂}` direct coordinates of `U₀` (mapping weight-≤ 2 slots to `b, s, v, w` in `Fin 8`). -/
def s2UpperDirectMap (u : NonTop4) : Fin 8 := s2SpecMap (upperInitMap 0 u)

-- Kernel-verified combinatorial incidences (`by decide`)!
private theorem d0a01_lower0_fac : ∀ u : NonTop4,
    d0a01Collapse5 (lowerInitSub 0 u) = lowerInitSub 0 (axis0Collapse4 u) := by decide

private theorem d0a04_lower0_fac : ∀ u : NonTop4,
    d0a04Collapse5 (lowerInitSub 0 u) = lowerInitSub 0 (axis3Collapse4 u) := by decide

private theorem d0a01_lower1_fac : ∀ u : NonTop4,
    d0a01Collapse5 (lowerInitSub 1 u) =
      collEmb d0a01Collapse5 s1Collapse4 1 (s1Collapse4 u) := by decide

private theorem collEmb_d0a01_1_inj : Injective (collEmb d0a01Collapse5 s1Collapse4 1) := by decide

private theorem d0a01_lower_succ_fac : ∀ k : Fin 5, k ≠ 0 → ∀ u : NonTop4,
    d0a01Collapse5 (lowerInitSub k u) =
      collEmb d0a01Collapse5 s1Collapse4 k (s1Collapse4 u) := by decide

private theorem collEmb_d0a01_inj : ∀ k : Fin 5, k ≠ 0 →
    Injective (collEmb d0a01Collapse5 s1Collapse4 k) := by decide

private theorem d0a04_lower_succ_fac : ∀ k : Fin 5, k ≠ 0 → ∀ u : NonTop4,
    d0a04Collapse5 (lowerInitSub k u) =
      collEmb d0a04Collapse5 s1Collapse4 k (s1Collapse4 u) := by decide

private theorem collEmb_d0a04_inj : ∀ k : Fin 5, k ≠ 0 →
    Injective (collEmb d0a04Collapse5 s1Collapse4 k) := by decide

private theorem d0a01_e01_uniq_L1 : ∀ u : NonTop4,
    d0a01Collapse5 (lowerInitSub 1 u) = edgeY5 0 1 (by decide) ↔ u = w3Sub 0 := by decide

private theorem d0a01_e01_not_other : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → ∀ u : NonTop4,
    d0a01Collapse5 (lowerInitSub m u) ≠ edgeY5 0 1 (by decide) := by decide

private theorem d0a01_e01_not_up0 : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth 0 true u.1) < 4) →
    d0a01Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 1 (by decide) := by decide

private theorem d0a01_e01_not_up1 : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth 1 true u.1) < 4) →
    d0a01Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 0 1 (by decide) := by decide

private theorem d0a04_e04_uniq_L4 : ∀ u : NonTop4,
    d0a04Collapse5 (lowerInitSub 4 u) = edgeY5 0 4 (by decide) ↔ u = w3Sub 0 := by decide

private theorem d0a04_e04_not_other : ∀ m : Fin 5, m ≠ 0 → m ≠ 4 → ∀ u : NonTop4,
    d0a04Collapse5 (lowerInitSub m u) ≠ edgeY5 0 4 (by decide) := by decide

private theorem d0a04_e04_not_up0 : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth 0 true u.1) < 4) →
    d0a04Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 4 (by decide) := by decide

private theorem d0a04_e04_not_up4 : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth 4 true u.1) < 4) →
    d0a04Collapse5 ⟨Fin.insertNth 4 true u.1, hw⟩ ≠ edgeY5 0 4 (by decide) := by decide

private theorem d0a01_up1_le2_fac : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth 1 true u.1) < 4) →
    d0a01Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ = d0a01Collapse5 (upperInitMap 1 (s1Collapse4 u)) := by
  decide

private theorem d0a01_up1_le2_inj : ∀ u v : NonTop4,
    Cube.weight u.1 ≤ 2 → Cube.weight v.1 ≤ 2 → s1Collapse4 u = u → s1Collapse4 v = v →
    d0a01Collapse5 (upperInitMap 1 u) = d0a01Collapse5 (upperInitMap 1 v) → u = v := by decide

private theorem d0a04_up4_le2_fac : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth 4 true u.1) < 4) →
    d0a04Collapse5 ⟨Fin.insertNth 4 true u.1, hw⟩ = d0a04Collapse5 (upperInitMap 4 (s1Collapse4 u)) := by
  decide

private theorem d0a04_up4_le2_inj : ∀ u v : NonTop4,
    Cube.weight u.1 ≤ 2 → Cube.weight v.1 ≤ 2 → s1Collapse4 u = u → s1Collapse4 v = v →
    d0a04Collapse5 (upperInitMap 4 u) = d0a04Collapse5 (upperInitMap 4 v) → u = v := by decide

private theorem d0a01_up1_coll_params :
    d0a01Collapse5 (upperInitMap 1 bSub) = w1Init 1 ∧
    d0a01Collapse5 (upperInitMap 1 (w1Sub 1)) = w2Init 1 2 (by decide) ∧
    d0a01Collapse5 (upperInitMap 1 (w2Sub 1 2 (by decide))) = edgeY5 0 2 (by decide) := by decide

private theorem d0a04_up4_coll_params :
    d0a04Collapse5 (upperInitMap 4 bSub) = w1Init 1 ∧
    d0a04Collapse5 (upperInitMap 4 (w1Sub 1)) = w2Init 1 2 (by decide) ∧
    d0a04Collapse5 (upperInitMap 4 (w2Sub 1 2 (by decide))) = edgeY5 0 1 (by decide) := by decide

-- Private `l₁` pivots for `Ψ₁` on `d0a01Collapse5`:
private theorem d0a01_e12_uniq : ∀ u : NonTop4, d0a01Collapse5 (lowerInitSub 2 u) = edgeY5 1 2 (by decide) ↔ u = w3Sub 1 := by decide
private theorem d0a01_e13_uniq : ∀ u : NonTop4, d0a01Collapse5 (lowerInitSub 3 u) = edgeY5 1 3 (by decide) ↔ u = w3Sub 1 := by decide
private theorem d0a01_e14_uniq : ∀ u : NonTop4, d0a01Collapse5 (lowerInitSub 4 u) = edgeY5 1 4 (by decide) ↔ u = w3Sub 1 := by decide
private theorem d0a01_e1k_not_up1 : ∀ (k : Fin 5) (hk : k ≠ 1), k ≠ 0 →
    ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth 1 true u.1) < 4) →
    d0a01Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 1 k hk.symm := by decide
private theorem d0a01_e1k_not_lower : ∀ (k : Fin 5) (hk : k ≠ 1), k ≠ 0 →
    ∀ m : Fin 5, m ≠ 1 → m ≠ k → ∀ u : NonTop4,
    d0a01Collapse5 (lowerInitSub m u) ≠ edgeY5 1 k hk.symm := by decide

-- Private `l₃` pivots for `Ψ₄` on `d0a04Collapse5`:
private theorem d0a04_e14_uniq : ∀ u : NonTop4, d0a04Collapse5 (lowerInitSub 1 u) = edgeY5 1 4 (by decide) ↔ u = w3Sub 3 := by decide
private theorem d0a04_e24_uniq : ∀ u : NonTop4, d0a04Collapse5 (lowerInitSub 2 u) = edgeY5 2 4 (by decide) ↔ u = w3Sub 3 := by decide
private theorem d0a04_e34_uniq : ∀ u : NonTop4, d0a04Collapse5 (lowerInitSub 3 u) = edgeY5 3 4 (by decide) ↔ u = w3Sub 3 := by decide
private theorem d0a04_ek4_not_up4 : ∀ (k : Fin 5) (hk : k ≠ 4), k ≠ 0 →
    ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth 4 true u.1) < 4) →
    d0a04Collapse5 ⟨Fin.insertNth 4 true u.1, hw⟩ ≠ edgeY5 k 4 hk := by decide
private theorem d0a04_ek4_not_lower : ∀ (k : Fin 5) (hk : k ≠ 4), k ≠ 0 →
    ∀ m : Fin 5, m ≠ 4 → m ≠ k → ∀ u : NonTop4,
    d0a04Collapse5 (lowerInitSub m u) ≠ edgeY5 k 4 hk := by decide

-- `S₁` and `S₂` exact lower-face coincidences:
private theorem s1Spec_lower_eq : ∀ k : Fin 5, k = 2 ∨ k = 3 ∨ k = 4 → ∀ u : NonTop4,
    s1SpecMap (lowerInitSub k u) = s1LowerMap u := by decide

private theorem s2Spec_lower_eq : ∀ k : Fin 5, k = 1 ∨ k = 2 ∨ k = 3 → ∀ u : NonTop4,
    s2SpecMap (lowerInitSub k u) = s2LowerMap u := by decide

private theorem s1Spec_comp_d0a01 : ∀ w : InitialVertex 4,
    s1SpecMap (d0a01Collapse5 w) = s1SpecMap w := by decide

private theorem s2Spec_comp_d0a04 : ∀ w : InitialVertex 4,
    s2SpecMap (d0a04Collapse5 w) = s2SpecMap w := by decide

private theorem s1LowerMap_w3Sub0_uniq : ∀ u : NonTop4, s1LowerMap u = 3 ↔ u = w3Sub 0 := by decide
private theorem s2LowerMap_w3Sub0_uniq : ∀ u : NonTop4, s2LowerMap u = 3 ↔ u = w3Sub 0 := by decide
private theorem s1LowerMap_w3Sub1_uniq : ∀ u : NonTop4, s1LowerMap u = 7 ↔ u = w3Sub 1 := by decide
private theorem s2LowerMap_w_slots : ∀ u : NonTop4, s2LowerMap u = 7 ↔ (u = w3Sub 1 ∨ u = w3Sub 2) := by decide

private theorem s1LowerMap_layer : ∀ u : NonTop4,
    (![(0 : Fin 4), 1, 2, 3, 1, 2, 3, 3] : Fin 8 → Fin 4) (s1LowerMap u) = wLowCollapse u := by decide

private theorem s2LowerMap_layer : ∀ u : NonTop4,
    (![(0 : Fin 4), 1, 2, 3, 1, 2, 3, 3] : Fin 8 → Fin 4) (s2LowerMap u) = wLowCollapse u := by decide

private theorem s1Upper_eq_layer_on_vw : ∀ u : NonTop4, Cube.weight u.1 ≤ 2 →
    (![(0 : Fin 4), 1, 2, 3, 0, 1, 2, 2] : Fin 8 → Fin 4) (s1UpperDirectMap u) = wLowCollapse u := by
  decide

private theorem s2Upper_eq_layer_on_vw : ∀ u : NonTop4, Cube.weight u.1 ≤ 2 →
    (![(0 : Fin 4), 1, 2, 3, 0, 1, 2, 2] : Fin 8 → Fin 4) (s2UpperDirectMap u) = wLowCollapse u := by
  decide

private theorem s1Lower_to_tp : ∀ u : NonTop4,
    (![(bSub : NonTop4), w1Sub 0, w2Sub 0 1 (by decide), w3Sub 0, w1Sub 0, w2Sub 0 1 (by decide),
        w3Sub 2, w3Sub 1] : Fin 8 → NonTop4) (s1LowerMap u) =
      if u = w3Sub 3 then w3Sub 2 else topProfCollapse u := by decide

private theorem s2Lower_to_tp : ∀ u : NonTop4,
    (![(bSub : NonTop4), w1Sub 0, w2Sub 0 1 (by decide), w3Sub 0, w1Sub 0, w2Sub 0 1 (by decide),
        w3Sub 3, w3Sub 1] : Fin 8 → NonTop4) (s2LowerMap u) =
      if u = w3Sub 2 then w3Sub 1 else topProfCollapse u := by decide

/-- **4-Line Axis Lemma:** If `clearedGradX Q (lagW3 q) = 0` (`q : Fin 4`), then along the
1-variable `l_q`-axis through the layered point `(x₀; x₁; x₂; x₃)` with `l_q = l` free,
`S₃(0, x₂, x₃) B + P₃(0, x₂, x₃) A = 0` holds identically for ALL `l : K`. -/
private theorem axis_linear_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0)
    {d S₃ P₃ : MvPolynomial (Fin 3) K} (hα : allDegAlpha Q ≠ 0)
    (hα_eq : allDegAlpha Q = d * S₃) (hβ_eq : allDegBeta Q = -(d * P₃))
    (hS0 : (0 : Fin 3) ∉ S₃.vars) (hP0 : (0 : Fin 3) ∉ P₃.vars)
    (q : Fin 4) (hgq : clearedGradX Q (lagW3 q) = 0)
    (x₀ x₁ x₂ x₃ l : K) :
    eval ![0, x₂, x₃] S₃ * eval (update (wLowNonTop x₀ x₁ x₂ x₃) (w3Sub q) l) (topBSub Q) +
      eval ![0, x₂, x₃] P₃ * eval (update (wLowNonTop x₀ x₁ x₂ x₃) (w3Sub q) l) (topASub Q) = 0 := by
  have hS3_indep0 (a b c : K) : eval ![a, b, c] S₃ = eval ![0, b, c] S₃ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hS0
      · rfl
      · rfl
  have hP3_indep0 (a b c : K) : eval ![a, b, c] P₃ = eval ![0, b, c] P₃ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hP0
      · rfl
      · rfl
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hclear (R_B R_A : MvPolynomial NonTop4 K)
      (hvan : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
        eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) R_B +
          x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) R_A = 0) :
      eval ![0, x₂, x₃] S₃ * eval (wLowNonTop x₀ x₁ x₂ x₃) R_B +
        eval ![0, x₂, x₃] P₃ * eval (wLowNonTop x₀ x₁ x₂ x₃) R_A = 0 := by
    have hpoly0 : rename (Fin.succ : Fin 3 → Fin 4) S₃ * rename wLowCollapse R_B +
        rename (Fin.succ : Fin 3 → Fin 4) P₃ * rename wLowCollapse R_A = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4 fun x hx ↦ ?_
      have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by funext i; fin_cases i <;> rfl
      rw [eval_rename, hmid] at hx
      have hx_eq : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [map_add, map_mul, map_mul]
      have hRBx : eval x (rename wLowCollapse R_B) = eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) R_B := by
        conv_lhs => rw [hx_eq]; exact eval_rename_wLowCollapse R_B _ _ _ _
      have hRAx : eval x (rename wLowCollapse R_A) = eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) R_A := by
        conv_lhs => rw [hx_eq]; exact eval_rename_wLowCollapse R_A _ _ _ _
      rw [hRBx, hRAx, eval_rename, eval_rename, hmid]
      have hm : midTriple x = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [hm, hS3_indep0, hP3_indep0]
      have hαv := congrArg (MvPolynomial.eval (midTriple x)) hα_eq
      have hβv := congrArg (MvPolynomial.eval (midTriple x)) hβ_eq
      rw [map_mul, hm, hS3_indep0] at hαv
      rw [map_neg, map_mul, hm, hP3_indep0] at hβv
      have hd_ev : eval (midTriple x) d ≠ 0 := left_ne_zero_of_mul (hαv ▸ hx)
      have hS_ev : eval ![0, x 2, x 3] S₃ ≠ 0 := right_ne_zero_of_mul (hαv ▸ hx)
      have hrel : eval ![0, x 2, x 3] S₃ * x4Val Q x = eval ![0, x 2, x 3] P₃ := by
        have hd_ev' : eval ![x 1, x 2, x 3] d ≠ 0 := by rwa [← hm]
        unfold x4Val; rw [hm, hαv, hβv]; field_simp [hd_ev', hS_ev]
      linear_combination eval ![0, x 2, x 3] S₃ * hvan x hx -
        eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) R_A * hrel
    have hev := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, x₃]) hpoly0
    rw [map_zero, map_add, map_mul, map_mul, eval_rename_wLowCollapse, eval_rename_wLowCollapse,
      eval_rename, eval_rename] at hev
    have hmid : (![x₀, x₁, x₂, x₃] : Fin 4 → K) ∘ (Fin.succ : Fin 3 → Fin 4) = ![x₁, x₂, x₃] := by
      funext i; fin_cases i <;> rfl
    rwa [hmid, hS3_indep0, hP3_indep0] at hev
  have hprof (x : Fin 4 → K) :
      splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
    funext w; rw [splitProfX_eq_weightFin5]
    unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
  have hext (g : NonTop4 → K) (t : K) :
      eval (extTop4 g t) Q = eval g (topBSub Q) + t * eval g (topASub Q) := by
    have hlin := eval_update_linear (hMA top4V) (extTop4 g 0) t
    have hupd : update (extTop4 g 0) top4V t = extTop4 g t := by
      funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
    have hupd0 : update (extTop4 g 0) top4V 0 = extTop4 g 0 := by
      funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
    rw [hupd] at hlin
    rw [hlin, eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, eval_killVarBT,
      eval_evalZeroVar, hupd0]
  have hval : eval ![0, x₂, x₃] S₃ * eval (wLowNonTop x₀ x₁ x₂ x₃) (topBSub Q) +
      eval ![0, x₂, x₃] P₃ * eval (wLowNonTop x₀ x₁ x₂ x₃) (topASub Q) = 0 := by
    refine hclear (topBSub Q) (topASub Q) fun x hxα ↦ ?_
    rw [← hext, ← hprof x, splitProfX_eq_weightFin5, ← eval_layerPoly, layerPoly_eq_allDegDecomp hMA]
    have hm : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) ∘ midToFin5 = midTriple x := by
      funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, eval_rename, eval_X, hm]
    have h0 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 0 = x 0 := rfl
    have h4 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 4 = x4Val Q x := rfl
    rw [h0, h4]
    have hdisc : eval (midTriple x) (allDegAlpha Q) * eval (midTriple x) (allDegDelta Q) -
        eval (midTriple x) (allDegBeta Q) * eval (midTriple x) (allDegGamma Q) = 0 := by
      have := congrArg (MvPolynomial.eval (midTriple x)) hΔ; simpa [allDegDisc] using this
    unfold x4Val; field_simp [hxα]; linear_combination hdisc
  have hpd : eval ![0, x₂, x₃] S₃ * eval (wLowNonTop x₀ x₁ x₂ x₃) (pderiv (w3Sub q) (topBSub Q)) +
      eval ![0, x₂, x₃] P₃ * eval (wLowNonTop x₀ x₁ x₂ x₃) (pderiv (w3Sub q) (topASub Q)) = 0 := by
    refine hclear _ _ fun x hxα ↦ ?_
    have hpd_ext : eval (splitProfX Q x) (pderiv (lagW3 q) Q) =
        eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub q) (topBSub Q)) +
          x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub q) (topASub Q)) := by
      rw [hprof x]
      have hQ1 := eval_update_linear (hMA (w3Sub q).1) (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x)) 1
      have hQ0 := eval_update_linear (hMA (w3Sub q).1) (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x)) 0
      have hupd (s : K) : update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x)) (w3Sub q).1 s =
          extTop4 (update (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (w3Sub q) s) (x4Val Q x) := by
        funext w; unfold extTop4
        by_cases hw : w = top4V
        · subst hw; rw [update_of_ne (w3Sub q).2.symm]; simp
        · by_cases hwv : w = (w3Sub q).1
          · subst hwv; simp [(w3Sub q).2]
          · have hne : (⟨w, hw⟩ : NonTop4) ≠ w3Sub q := fun h' ↦ hwv (congrArg Subtype.val h')
            simp [hw, hwv, hne]
      rw [hupd 1, hext] at hQ1; rw [hupd 0, hext] at hQ0
      have hB1 := eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub q)) (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 1
      have hB0 := eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub q)) (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0
      have hA1 := eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub q)) (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 1
      have hA0 := eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub q)) (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0
      rw [hB1, hA1] at hQ1; rw [hB0, hA0] at hQ0
      change eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x)) (pderiv (w3Sub q).1 Q) = _
      linear_combination -(hQ1 - hQ0)
    rw [← hpd_ext]
    have h := congrArg (MvPolynomial.eval x) hgq
    rw [map_zero, eval_clearedGradX Q (lagW3 q) x hxα] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hxα)
  have hB_tay := multiaffine_taylor1 (degreeOf_topBSub_le_one hMA (w3Sub q)) (wLowNonTop x₀ x₁ x₂ x₃) l x₃
  have hA_tay := multiaffine_taylor1 (degreeOf_topASub_le_one hMA (w3Sub q)) (wLowNonTop x₀ x₁ x₂ x₃) l x₃
  have hself : update (wLowNonTop x₀ x₁ x₂ x₃) (w3Sub q) x₃ = wLowNonTop x₀ x₁ x₂ x₃ := by
    have hvalq : wLowNonTop x₀ x₁ x₂ x₃ (w3Sub q) = x₃ := by
      unfold wLowNonTop wLowCollapse
      have hwt : Cube.weight (w3Sub q).1 = 3 := (show ∀ j : Fin 4, Cube.weight (w3Sub j).1 = 3 by decide) q
      simp [hwt]
    conv_lhs => arg 3; rw [← hvalq]
    exact update_eq_self _ _
  rw [hself] at hB_tay hA_tay
  rw [hB_tay, hA_tay]
  linear_combination hval + (l - x₃) * hpd

/-- **Step 2b (`W_{l₀}|_{TP}(w, v, v) = 0` + `H ≢ 0` ⇒ `l₃` alive on `Fam₀`):**
Differentiating `W_{l₀}|_{TP}(w, v, v) = 0` in `v` at the layered point yields `h₀₂ + h₀₃ = 0`;
if `l₃` were dead on `Fam₀`, differentiating `W_{l₃}|_{TP} = 0` in `l₀` and `l₂` gives `h₀₃ = h₂₃ = 0`,
forcing `InactiveLagHessZero Q`, contradiction. -/
theorem s1Alive_y3_of_tp_wvv_of_hNe [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hg0 : clearedGradX Q (lagW3 0) = 0) (hg2 : clearedGradX Q (lagW3 2) = 0)
    (hg3 : clearedGradX Q (lagW3 3) = 0)
    (hH_ne : ¬ InactiveLagHessZero Q)
    (hW_wvv : ∀ x₀ x₁ x₂ l₀ w v : K,
      eval (fun u : NonTop4 ↦
        if Cube.weight u.1 = 0 then x₀
        else if Cube.weight u.1 = 1 then x₁
        else if Cube.weight u.1 = 2 then x₂
        else (![l₀, w, v, v] : Fin 4 → K) (GlobalO1LevelIdeal.lagW3Idx u.1))
        (wronskianSub Q (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub Q (w3Sub 3)) ≠ 0 := by
  -- Helper: on the layered locus `eval (midTriple x) (allDegAlpha Q) ≠ 0`,
  -- `(∂_{w3Sub i} wronskianSub Q (w3Sub j))(wLowNonTop x) = -A(x) * eval (splitProfX Q x) (pderiv (lagW3 i) (pderiv (lagW3 j) Q))`
  -- whenever `clearedGradX Q (lagW3 i) = 0` and `clearedGradX Q (lagW3 j) = 0`!
  have hprof (x : Fin 4 → K) :
      splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
    funext w; rw [splitProfX_eq_weightFin5]
    unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
  have hext (g : NonTop4 → K) (t : K) :
      eval (extTop4 g t) Q = eval g (topBSub Q) + t * eval g (topASub Q) := by
    have hlin := eval_update_linear (hMA top4V) (extTop4 g 0) t
    have hupd : update (extTop4 g 0) top4V t = extTop4 g t := by
      funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
    have hupd0 : update (extTop4 g 0) top4V 0 = extTop4 g 0 := by
      funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
    rw [hupd] at hlin
    rw [hlin, eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, eval_killVarBT,
      eval_evalZeroVar, hupd0]
  have hpd_ext (v : NonTop4) (g : NonTop4 → K) (t : K) :
      eval (extTop4 g t) (pderiv v.1 Q) =
        eval g (pderiv v (topBSub Q)) + t * eval g (pderiv v (topASub Q)) := by
    have hQ1 := eval_update_linear (hMA v.1) (extTop4 g t) 1
    have hQ0 := eval_update_linear (hMA v.1) (extTop4 g t) 0
    have hupd (s : K) : update (extTop4 g t) v.1 s = extTop4 (update g v s) t := by
      funext w; unfold extTop4
      by_cases hw : w = top4V
      · subst hw; rw [update_of_ne v.2.symm]; simp
      · by_cases hwv : w = v.1
        · subst hwv; simp [v.2]
        · have hne : (⟨w, hw⟩ : NonTop4) ≠ v := fun h' ↦ hwv (congrArg Subtype.val h')
          simp [hw, hwv, hne]
    rw [hupd 1, hext] at hQ1; rw [hupd 0, hext] at hQ0
    have hB1 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 1
    have hB0 := eval_update_linear (degreeOf_topBSub_le_one hMA v) g 0
    have hA1 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 1
    have hA0 := eval_update_linear (degreeOf_topASub_le_one hMA v) g 0
    linear_combination -(hQ1 - hQ0) + (hB1 - hB0) + t * (hA1 - hA0)
  have hpd2_ext (u v : NonTop4) (g : NonTop4 → K) (t : K) :
      eval (extTop4 g t) (pderiv u.1 (pderiv v.1 Q)) =
        eval g (pderiv u (pderiv v (topBSub Q))) + t * eval g (pderiv u (pderiv v (topASub Q))) := by
    have hdegQ : (pderiv v.1 Q).degreeOf u.1 ≤ 1 := (degreeOf_pderiv_le' v.1 u.1 Q).trans (hMA u.1)
    have hdegB : (pderiv v (topBSub Q)).degreeOf u ≤ 1 :=
      (degreeOf_pderiv_le' v u _).trans (degreeOf_topBSub_le_one hMA u)
    have hdegA : (pderiv v (topASub Q)).degreeOf u ≤ 1 :=
      (degreeOf_pderiv_le' v u _).trans (degreeOf_topASub_le_one hMA u)
    have hQ1 := eval_update_linear hdegQ (extTop4 g t) 1
    have hQ0 := eval_update_linear hdegQ (extTop4 g t) 0
    have hupd (s : K) : update (extTop4 g t) u.1 s = extTop4 (update g u s) t := by
      funext w; unfold extTop4
      by_cases hw : w = top4V
      · subst hw; rw [update_of_ne u.2.symm]; simp
      · by_cases hwu : w = u.1
        · subst hwu; simp [u.2]
        · have hne : (⟨w, hw⟩ : NonTop4) ≠ u := fun h' ↦ hwu (congrArg Subtype.val h')
          simp [hw, hwu, hne]
    rw [hupd 1, hpd_ext v] at hQ1; rw [hupd 0, hpd_ext v] at hQ0
    have hB1 := eval_update_linear hdegB g 1; have hB0 := eval_update_linear hdegB g 0
    have hA1 := eval_update_linear hdegA g 1; have hA0 := eval_update_linear hdegA g 0
    linear_combination -(hQ1 - hQ0) + (hB1 - hB0) + t * (hA1 - hA0)
  have hlayer_pd_W (i j : Fin 4) (hgi : clearedGradX Q (lagW3 i) = 0)
      (hgj : clearedGradX Q (lagW3 j) = 0) (x : Fin 4 → K)
      (hxα : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
      eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub i) (wronskianSub Q (w3Sub j))) =
        -eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) *
          eval (splitProfX Q x) (pderiv (lagW3 i) (pderiv (lagW3 j) Q)) := by
    have hBA : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) +
        x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) = 0 := by
      rw [← hext, ← hprof x, splitProfX_eq_weightFin5, ← eval_layerPoly, layerPoly_eq_allDegDecomp hMA]
      have hm : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) ∘ midToFin5 = midTriple x := by
        funext k; fin_cases k <;> rfl
      simp only [map_add, map_mul, eval_rename, eval_X, hm]
      have h0 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 0 = x 0 := rfl
      have h4 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 4 = x4Val Q x := rfl
      rw [h0, h4]
      have hdisc : eval (midTriple x) (allDegAlpha Q) * eval (midTriple x) (allDegDelta Q) -
          eval (midTriple x) (allDegBeta Q) * eval (midTriple x) (allDegGamma Q) = 0 := by
        have := congrArg (MvPolynomial.eval (midTriple x)) hΔ; simpa [allDegDisc] using this
      unfold x4Val; field_simp [hxα]; linear_combination hdisc
    have hgi_ev : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub i) (topBSub Q)) +
        x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub i) (topASub Q)) = 0 := by
      rw [← hpd_ext (w3Sub i), ← hprof x]
      have h := congrArg (MvPolynomial.eval x) hgi
      rw [map_zero, eval_clearedGradX Q (lagW3 i) x hxα] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hxα)
    have hgj_ev : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub j) (topBSub Q)) +
        x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub j) (topASub Q)) = 0 := by
      rw [← hpd_ext (w3Sub j), ← hprof x]
      have h := congrArg (MvPolynomial.eval x) hgj
      rw [map_zero, eval_clearedGradX Q (lagW3 j) x hxα] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hxα)
    rw [hprof x]
    change eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub i) (wronskianSub Q (w3Sub j))) =
      -eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) *
        eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x)) (pderiv (w3Sub i).1 (pderiv (w3Sub j).1 Q))
    rw [hpd2_ext (w3Sub i) (w3Sub j)]
    unfold wronskianSub
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_sub, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
    linear_combination
      eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub i) (pderiv (w3Sub j) (topASub Q))) * hBA +
      eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub j) (topASub Q)) * hgi_ev -
      eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub i) (topASub Q)) * hgj_ev
  -- Step 1: Differentiate `hW_wvv` in `v` at `v = x₃` to get `h₀₂ + h₀₃ = 0`!
  have hsum02_03 : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
      eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv (lagW3 2) Q)) +
        eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv (lagW3 3) Q)) = 0 := by
    have hpd_wvv (x : Fin 4 → K) :
        eval (wLowNonTop (x 0) (x 1) (x 2) (x 3))
            (pderiv (w3Sub 2) (wronskianSub Q (w3Sub 0)) + pderiv (w3Sub 3) (wronskianSub Q (w3Sub 0))) = 0 := by
      let Fv : Polynomial K :=
        MvPolynomial.aeval (fun u : NonTop4 ↦
          if Cube.weight u.1 = 0 then Polynomial.C (x 0)
          else if Cube.weight u.1 = 1 then Polynomial.C (x 1)
          else if Cube.weight u.1 = 2 then Polynomial.C (x 2)
          else if u = w3Sub 0 ∨ u = w3Sub 1 then Polynomial.C (x 3)
          else Polynomial.X) (wronskianSub Q (w3Sub 0))
      have hFv_ev (v : K) : Fv.eval v =
          eval (fun u : NonTop4 ↦
            if Cube.weight u.1 = 0 then x 0
            else if Cube.weight u.1 = 1 then x 1
            else if Cube.weight u.1 = 2 then x 2
            else (![x 3, x 3, v, v] : Fin 4 → K) (GlobalO1LevelIdeal.lagW3Idx u.1))
            (wronskianSub Q (w3Sub 0)) := by
        have haux : ∀ R : MvPolynomial NonTop4 K,
            (MvPolynomial.aeval (fun u : NonTop4 ↦
              if Cube.weight u.1 = 0 then Polynomial.C (x 0)
              else if Cube.weight u.1 = 1 then Polynomial.C (x 1)
              else if Cube.weight u.1 = 2 then Polynomial.C (x 2)
              else if u = w3Sub 0 ∨ u = w3Sub 1 then Polynomial.C (x 3)
              else Polynomial.X) R).eval v =
            eval (fun u : NonTop4 ↦
              if Cube.weight u.1 = 0 then x 0
              else if Cube.weight u.1 = 1 then x 1
              else if Cube.weight u.1 = 2 then x 2
              else (![x 3, x 3, v, v] : Fin 4 → K) (GlobalO1LevelIdeal.lagW3Idx u.1)) R := fun R ↦ by
          induction R using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
          | mul_X p u ih =>
            rw [map_mul, Polynomial.eval_mul, map_mul, aeval_X, eval_X, ih]
            congr 1
            have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
            by_cases h0 : Cube.weight u.1 = 0
            · simp [h0]
            · by_cases h1 : Cube.weight u.1 = 1
              · simp [h1]
              · by_cases h2 : Cube.weight u.1 = 2
                · simp [h2]
                · have h3 : Cube.weight u.1 = 3 := by omega
                  have hcases : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 :=
                    (show ∀ w : NonTop4, Cube.weight w.1 = 3 →
                      w = w3Sub 0 ∨ w = w3Sub 1 ∨ w = w3Sub 2 ∨ w = w3Sub 3 by decide) u h3
                  rcases hcases with rfl | rfl | rfl | rfl
                  · simp [h0, h1, h2, show GlobalO1LevelIdeal.lagW3Idx (w3Sub 0).1 = 0 by decide]
                  · simp [h0, h1, h2, show GlobalO1LevelIdeal.lagW3Idx (w3Sub 1).1 = 1 by decide]
                  · simp [h0, h1, h2, show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 1 by decide,
                      show GlobalO1LevelIdeal.lagW3Idx (w3Sub 2).1 = 2 by decide]
                  · simp [h0, h1, h2, show w3Sub 3 ≠ w3Sub 0 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
                      show GlobalO1LevelIdeal.lagW3Idx (w3Sub 3).1 = 3 by decide]
        exact haux (wronskianSub Q (w3Sub 0))
      have hFv0 : Fv = 0 := by
        classical
        by_contra hne
        obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset Fv.roots.toFinset
        exact hv (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr
          (by dsimp only [Polynomial.IsRoot]; rw [hFv_ev]; exact hW_wvv (x 0) (x 1) (x 2) (x 3) (x 3) v)))
      have hchain : ∀ R : MvPolynomial NonTop4 K,
          (MvPolynomial.aeval (fun u : NonTop4 ↦
            if Cube.weight u.1 = 0 then Polynomial.C (x 0)
            else if Cube.weight u.1 = 1 then Polynomial.C (x 1)
            else if Cube.weight u.1 = 2 then Polynomial.C (x 2)
            else if u = w3Sub 0 ∨ u = w3Sub 1 then Polynomial.C (x 3)
            else Polynomial.X) R).derivative.eval (x 3) =
          eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub 2) R + pderiv (w3Sub 3) R) := by
        intro R
        have hev3 : ∀ S : MvPolynomial NonTop4 K,
            (MvPolynomial.aeval (fun u : NonTop4 ↦
              if Cube.weight u.1 = 0 then Polynomial.C (x 0)
              else if Cube.weight u.1 = 1 then Polynomial.C (x 1)
              else if Cube.weight u.1 = 2 then Polynomial.C (x 2)
              else if u = w3Sub 0 ∨ u = w3Sub 1 then Polynomial.C (x 3)
              else Polynomial.X) S).eval (x 3) = eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) S := fun S ↦ by
          induction S using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
          | mul_X p u ih =>
            rw [map_mul, Polynomial.eval_mul, map_mul, aeval_X, eval_X, ih]; congr 1
            unfold wLowNonTop wLowCollapse
            have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
            by_cases h0 : Cube.weight u.1 = 0
            · simp [h0]
            · by_cases h1 : Cube.weight u.1 = 1
              · simp [h1]
              · by_cases h2 : Cube.weight u.1 = 2
                · simp [h2]
                · have h3 : Cube.weight u.1 = 3 := by omega
                  simp only [h3, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
                  split_ifs <;> simp
        induction R using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq =>
          simp only [map_add, Polynomial.eval_add, hp, hq]
          ring
        | mul_X p u ih =>
          simp only [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
            ih, hev3 p, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, aeval_X, eval_X]
          have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
          by_cases h0 : Cube.weight u.1 = 0
          · have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert h0; decide
            have hne3 : u ≠ w3Sub 3 := fun h ↦ by subst h; revert h0; decide
            simp [h0, Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne3, wLowNonTop, wLowCollapse]; ring
          · by_cases h1 : Cube.weight u.1 = 1
            · have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert h1; decide
              have hne3 : u ≠ w3Sub 3 := fun h ↦ by subst h; revert h1; decide
              simp [h1, Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne3, wLowNonTop, wLowCollapse]; ring
            · by_cases h2 : Cube.weight u.1 = 2
              · have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert h2; decide
                have hne3 : u ≠ w3Sub 3 := fun h ↦ by subst h; revert h2; decide
                simp [h2, Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne3, wLowNonTop, wLowCollapse]; ring
              · have h3 : Cube.weight u.1 = 3 := by omega
                have hcases : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 :=
                  (show ∀ w : NonTop4, Cube.weight w.1 = 3 →
                    w = w3Sub 0 ∨ w = w3Sub 1 ∨ w = w3Sub 2 ∨ w = w3Sub 3 by decide) u h3
                rcases hcases with rfl | rfl | rfl | rfl
                · simp [Pi.single_eq_of_ne (by decide : w3Sub 0 ≠ w3Sub 2),
                    Pi.single_eq_of_ne (by decide : w3Sub 0 ≠ w3Sub 3), wLowNonTop, wLowCollapse, h3]; ring
                · simp [Pi.single_eq_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
                    Pi.single_eq_of_ne (by decide : w3Sub 1 ≠ w3Sub 3), wLowNonTop, wLowCollapse, h3]; ring
                · simp [show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 1 by decide,
                    Pi.single_eq_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), wLowNonTop, wLowCollapse, h3]; ring
                · simp [show w3Sub 3 ≠ w3Sub 0 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
                    Pi.single_eq_of_ne (by decide : w3Sub 3 ≠ w3Sub 2), wLowNonTop, wLowCollapse, h3]; ring
      have h0 := congrArg (fun f : Polynomial K ↦ f.derivative.eval (x 3)) hFv0
      rw [Polynomial.derivative_zero, Polynomial.eval_zero, hchain] at h0
      exact h0
    have hA_wLow_ne : rename wLowCollapse (topASub Q) ≠ 0 := wLowA_ne_of_allDegAlpha_ne hMA hα
    intro x hxα
    let H023 : MvPolynomial (Fin 4) K :=
      clearX4 (allDegAlpha Q) (allDegBeta Q)
        (layerPoly (pderiv (lagW3 0) (pderiv (lagW3 2) Q) + pderiv (lagW3 0) (pderiv (lagW3 3) Q)))
    have hH023_ev (y : Fin 4 → K) (hyα : eval (midTriple y) (allDegAlpha Q) ≠ 0) :
        eval y H023 = eval (midTriple y) (allDegAlpha Q) ^
            (layerPoly (pderiv (lagW3 0) (pderiv (lagW3 2) Q) + pderiv (lagW3 0) (pderiv (lagW3 3) Q))).totalDegree *
          (eval (splitProfX Q y) (pderiv (lagW3 0) (pderiv (lagW3 2) Q)) +
            eval (splitProfX Q y) (pderiv (lagW3 0) (pderiv (lagW3 3) Q))) := by
      dsimp only [H023]
      rw [eval_clearX4 _ _ _ y hyα, eval_layerPoly, map_add]
      have hsp : (fun v ↦ (![y 0, y 1, y 2, y 3, -eval (midTriple y) (allDegBeta Q) /
          eval (midTriple y) (allDegAlpha Q)] : Fin 5 → K) (weightFin5 v)) = splitProfX Q y := by
        rw [splitProfX_eq_weightFin5]; rfl
      rw [hsp]
    have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
      hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
    have hH023_0 : H023 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hα4 hA_wLow_ne) fun y hy ↦ ?_
      rw [map_mul, eval_rename] at hy
      have hmid : y ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple y := by funext i; fin_cases i <;> rfl
      rw [hmid] at hy
      have hyα : eval (midTriple y) (allDegAlpha Q) ≠ 0 := left_ne_zero_of_mul hy
      have hyA : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (topASub Q) ≠ 0 := by
        have h1 := right_ne_zero_of_mul hy
        have hy_eq : y = ![y 0, y 1, y 2, y 3] := by funext i; fin_cases i <;> rfl
        rw [hy_eq, eval_rename_wLowCollapse] at h1; exact h1
      rw [hH023_ev y hyα]
      have hw0 := hpd_wvv y
      rw [map_add, hlayer_pd_W 2 0 hg2 hg0 y hyα, hlayer_pd_W 3 0 hg3 hg0 y hyα,
        pderiv_comm_pk (lagW3 2) (lagW3 0), pderiv_comm_pk (lagW3 3) (lagW3 0)] at hw0
      have hsum0 : eval (splitProfX Q y) (pderiv (lagW3 0) (pderiv (lagW3 2) Q)) +
          eval (splitProfX Q y) (pderiv (lagW3 0) (pderiv (lagW3 3) Q)) = 0 := by
        have hfac : (-eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (topASub Q)) *
            (eval (splitProfX Q y) (pderiv (lagW3 0) (pderiv (lagW3 2) Q)) +
              eval (splitProfX Q y) (pderiv (lagW3 0) (pderiv (lagW3 3) Q))) = 0 := by
          linear_combination hw0
        exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hyA)
      rw [hsum0, mul_zero]
    have hev := congrArg (MvPolynomial.eval x) hH023_0
    rw [map_zero, hH023_ev x hxα] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hxα)
  -- Step 2: If `l₃` were dead on `Fam₀`, then `h₀₃ = h₂₃ = 0`, hence `h₀₂ = 0`, contradicting `hH_ne`!
  intro hW3_dead
  apply hH_ne
  have hkill_pair (i : Fin 4) (hgi : clearedGradX Q (lagW3 i) = 0) :
      ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
        eval (splitProfX Q x) (pderiv (lagW3 i) (pderiv (lagW3 3) Q)) = 0 := by
    have huniq_i : ∀ u : NonTop4, s1Collapse4 u = s1Collapse4 (w3Sub i) ↔ u = w3Sub i :=
      (show ∀ j : Fin 4, ∀ u : NonTop4, s1Collapse4 u = s1Collapse4 (w3Sub j) ↔ u = w3Sub j by decide) i
    have hfix_i : s1Collapse4 (w3Sub i) = w3Sub i :=
      (show ∀ j : Fin 4, s1Collapse4 (w3Sub j) = w3Sub j by decide) i
    have hpd_s1 : rename s1Collapse4 (pderiv (w3Sub i) (wronskianSub Q (w3Sub 3))) = 0 := by
      have hpd_ren : pderiv (w3Sub i) (rename s1Collapse4 (wronskianSub Q (w3Sub 3))) =
          rename s1Collapse4 (pderiv (w3Sub i) (wronskianSub Q (w3Sub 3))) := by
        have haux : ∀ R : MvPolynomial NonTop4 K,
            pderiv (w3Sub i) (rename s1Collapse4 R) = rename s1Collapse4 (pderiv (w3Sub i) R) := fun R ↦ by
          induction R using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp only [map_add, hp, hq]
          | mul_X p u ih =>
            simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
            by_cases hu : u = w3Sub i
            · subst hu; simp [hfix_i]
            · have hne : s1Collapse4 u ≠ w3Sub i := fun h ↦ hu ((huniq_i u).mp (h.trans hfix_i.symm))
              simp [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hne]
        exact haux _
      rw [← hpd_ren, hW3_dead, map_zero]
    have hpd_wLow : rename wLowCollapse (pderiv (w3Sub i) (wronskianSub Q (w3Sub 3))) = 0 := by
      have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
        funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
      rw [hc, ← rename_rename, hpd_s1, map_zero]
    let Hij : MvPolynomial (Fin 4) K :=
      clearX4 (allDegAlpha Q) (allDegBeta Q) (layerPoly (pderiv (lagW3 i) (pderiv (lagW3 3) Q)))
    have hHij_ev (y : Fin 4 → K) (hyα : eval (midTriple y) (allDegAlpha Q) ≠ 0) :
        eval y Hij = eval (midTriple y) (allDegAlpha Q) ^
            (layerPoly (pderiv (lagW3 i) (pderiv (lagW3 3) Q))).totalDegree *
          eval (splitProfX Q y) (pderiv (lagW3 i) (pderiv (lagW3 3) Q)) := by
      dsimp only [Hij]
      rw [eval_clearX4 _ _ _ y hyα, eval_layerPoly]
      have hsp : (fun v ↦ (![y 0, y 1, y 2, y 3, -eval (midTriple y) (allDegBeta Q) /
          eval (midTriple y) (allDegAlpha Q)] : Fin 5 → K) (weightFin5 v)) = splitProfX Q y := by
        rw [splitProfX_eq_weightFin5]; rfl
      rw [hsp]
    have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
      hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
    have hA_wLow_ne : rename wLowCollapse (topASub Q) ≠ 0 := wLowA_ne_of_allDegAlpha_ne hMA hα
    have hHij_0 : Hij = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hα4 hA_wLow_ne) fun y hy ↦ ?_
      rw [map_mul, eval_rename] at hy
      have hmid : y ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple y := by funext k; fin_cases k <;> rfl
      rw [hmid] at hy
      have hyα : eval (midTriple y) (allDegAlpha Q) ≠ 0 := left_ne_zero_of_mul hy
      have hyA : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (topASub Q) ≠ 0 := by
        have h1 := right_ne_zero_of_mul hy
        have hy_eq : y = ![y 0, y 1, y 2, y 3] := by funext k; fin_cases k <;> rfl
        rw [hy_eq, eval_rename_wLowCollapse] at h1; exact h1
      rw [hHij_ev y hyα]
      have hw0 := congrArg (MvPolynomial.eval ![y 0, y 1, y 2, y 3]) hpd_wLow
      rw [map_zero, eval_rename_wLowCollapse, hlayer_pd_W i 3 hgi hg3 y hyα] at hw0
      have h0 : eval (splitProfX Q y) (pderiv (lagW3 i) (pderiv (lagW3 3) Q)) = 0 :=
        (mul_eq_zero.mp hw0).resolve_left (neg_ne_zero.mpr hyA)
      rw [h0, mul_zero]
    intro x hxα
    have hev := congrArg (MvPolynomial.eval x) hHij_0
    rw [map_zero, hHij_ev x hxα] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hxα)
  have h03 := hkill_pair 0 hg0
  have h23 := hkill_pair 2 hg2
  refine ⟨fun x hxα ↦ ?_, h03, h23⟩
  have hs := hsum02_03 x hxα
  rw [h03 x hxα, add_zero] at hs
  exact hs

end PolarCollapses

/-! ## Section 3. `ConstG0` Definition & Shared 5-Step Global Engine -/

section SharedPolarEngine

variable {K : Type*} [Field K]

/-- **`ConstG0 Q S_κ P_κ`:** On the graph slice `𝒢₀ = Fam₀ ∩ {l₀ = φ(s, w)}`, the projective ratio
`[A|_{𝒢₀} : B|_{𝒢₀}]` is constant in the seven free coordinates, satisfying
`S_κ(b, s, w) B|_{𝒢₀} + P_κ(b, s, w) A|_{𝒢₀} ≡ 0` (where `S_κ, P_κ ∈ K[b, s, w]` are not both zero
and `φ(s, w) = -β(0, s, w) / α(0, s, w)`). -/
def ConstG0 (Q : MvPolynomial (Vertex 4) K) (S_κ P_κ : MvPolynomial (Fin 3) K) : Prop :=
  (S_κ ≠ 0 ∨ P_κ ≠ 0) ∧
  ∀ g : NonTop4 → K, ∀ t : K,
    eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))] (allDegAlpha Q) ≠ 0 →
    let r : K :=
      -eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))] (allDegBeta Q) /
        eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))] (allDegAlpha Q)
    eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S_κ *
        eval (update g (w3Sub 0) r) (rename s1Collapse4 (topBSub Q)) +
      eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] P_κ *
        eval (update g (w3Sub 0) r) (rename s1Collapse4 (topASub Q)) = 0

/-- **Polar graph slice (`A|_{𝒢₀} ≡ 0`):** special case `S_κ = 0, P_κ = 1` of `ConstG0`. -/
def PolarG0 (Q : MvPolynomial (Vertex 4) K) : Prop := ConstG0 Q 0 1

/-- **Constant scalar graph slice (`B|_{𝒢₀} + k A|_{𝒢₀} ≡ 0`, `k ∈ K`):**
special case `S_κ = 1, P_κ = C k` of `ConstG0`. -/
def ConstScalarG0 (Q : MvPolynomial (Vertex 4) K) (k : K) : Prop := ConstG0 Q 1 (C k)

private theorem eval_aeval_eq_pk {σ τ : Type*} (f : σ → MvPolynomial τ K) (g : τ → K)
    (P : MvPolynomial σ K) :
    eval g (MvPolynomial.aeval f P) = eval (fun w ↦ eval g (f w)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w hp => simp only [map_mul, MvPolynomial.aeval_X, eval_X, hp]

/-- Helper: 3-line graph Wronskian kill on `s1Collapse4` — if BOTH `A|_{𝒢₀} ≡ 0` and `B|_{𝒢₀} ≡ 0`,
then `rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0`, contradicting Fact E! -/
private theorem s1W_y0_eq_zero_of_both_vanish_G0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {S₃ P₃ : MvPolynomial (Fin 3) K} (hS3_ne : S₃ ≠ 0)
    (hS0 : (0 : Fin 3) ∉ S₃.vars)
    {G_sub : MvPolynomial NonTop4 K} (hG_sub : G_sub ≠ 0)
    (hAB : ∀ g : NonTop4 → K, eval g G_sub ≠ 0 →
      eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ ≠ 0 →
      let r : K :=
        eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] P₃ /
          eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃
      eval (update g (w3Sub 0) r) (rename s1Collapse4 (topASub Q)) = 0 ∧
      eval (update g (w3Sub 0) r) (rename s1Collapse4 (topBSub Q)) = 0) :
    rename s1Collapse4 (wronskianSub Q (w3Sub 0)) = 0 := by
  have huniq : ∀ u : NonTop4, s1Collapse4 u = s1Collapse4 (w3Sub 0) ↔ u = w3Sub 0 := by decide
  have hfix : s1Collapse4 (w3Sub 0) = w3Sub 0 := by decide
  have hdeg_s1 (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
      (rename s1Collapse4 R).degreeOf (w3Sub 0) ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 R (w3Sub 0)
      (fun u hu ↦ (huniq u).mp hu)
    rw [hfix] at h1; exact h1.trans hR
  have hdegA := hdeg_s1 (topASub Q) (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hdegB := hdeg_s1 (topBSub Q) (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hW_ren : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) =
      pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q)) *
        evalZeroVar (w3Sub 0) (rename s1Collapse4 (topBSub Q)) -
      evalZeroVar (w3Sub 0) (rename s1Collapse4 (topASub Q)) *
        pderiv (w3Sub 0) (rename s1Collapse4 (topBSub Q)) := by
    unfold wronskianSub
    have hpd (R : MvPolynomial NonTop4 K) :
        pderiv (w3Sub 0) (rename s1Collapse4 R) = rename s1Collapse4 (pderiv (w3Sub 0) R) := by
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p u ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
        by_cases hu : u = w3Sub 0
        · subst hu; simp [hfix]
        · have hne : s1Collapse4 u ≠ w3Sub 0 := fun h ↦ hu ((huniq u).mp (h.trans hfix.symm))
          simp [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hne]
    rw [map_sub, map_mul, map_mul, ← hpd, ← hpd]
    have hlinA := eq_X_mul_pderiv_add_evalZeroVar hdegA
    have hlinB := eq_X_mul_pderiv_add_evalZeroVar hdegB
    linear_combination pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q)) * hlinB -
      pderiv (w3Sub 0) (rename s1Collapse4 (topBSub Q)) * hlinA
  let emb : Fin 3 → NonTop4 := ![bSub, w1Sub 1, w2Sub 1 2 (by decide)]
  have hemb_inj : Injective emb := by decide
  have hS_ne : rename emb S₃ ≠ 0 := fun h0 ↦
    hS3_ne (MvPolynomial.rename_injective emb hemb_inj (h0.trans (map_zero _).symm))
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hG_sub hS_ne) fun g hg ↦ ?_
  rw [map_mul, eval_rename] at hg
  have hgG : eval g G_sub ≠ 0 := left_ne_zero_of_mul hg
  have hgS : eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ ≠ 0 := by
    have h1 := right_ne_zero_of_mul hg
    have hc : g ∘ emb = ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] := by
      funext i; fin_cases i <;> rfl
    rw [hc] at h1
    rwa [show eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ =
      eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ from
        eval_congr_vars fun i hi ↦ by
          fin_cases i
          · exact absurd hi hS0
          · rfl
          · rfl]
  obtain ⟨hA0, hB0⟩ := hAB g hgG hgS
  rw [eval_update_linear hdegA] at hA0
  rw [eval_update_linear hdegB] at hB0
  rw [hW_ren, map_sub, map_mul, map_mul]
  linear_combination
    eval g (pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q))) * hB0 -
    eval g (pderiv (w3Sub 0) (rename s1Collapse4 (topBSub Q))) * hA0

private theorem s1Collapse4_le2_mem_pk : ∀ u : NonTop4,
    u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 →
    Cube.weight (s1Collapse4 u).1 ≤ 2 := by decide

private theorem s1Collapse4_idem_pk : ∀ u : NonTop4, s1Collapse4 (s1Collapse4 u) = s1Collapse4 u := by
  decide

private theorem wt_ins_lt4_of_ne_w3_pk : ∀ (r : Fin 5) (u : NonTop4),
    u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 →
    Cube.weight (Fin.insertNth r true u.1) < 4 := by
  intro r; fin_cases r <;> decide

private theorem weight_upSlot_not_lt_pk (r j₀ : Fin 5) (hjr : j₀ ≠ r) :
    ¬ Cube.weight (Fin.insertNth r true (upSlot r j₀).1) < 4 := by
  revert r j₀ hjr; decide

private theorem missCoord_upSlot_eq_pk (r j₀ : Fin 5) (hjr : j₀ ≠ r) :
    missCoord (Fin.insertNth r true (upSlot r j₀).1) = j₀ := by
  revert r j₀ hjr; decide

private theorem missCoord_ne_of_not_lt_pk (r : Fin 5) (v : NonTop4)
    (h : ¬ Cube.weight (Fin.insertNth r true v.1) < 4) :
    missCoord (Fin.insertNth r true v.1) ≠ r := by
  revert r v h; decide

private theorem eq_upSlot_of_not_lt_pk (r : Fin 5) (v : NonTop4)
    (h : ¬ Cube.weight (Fin.insertNth r true v.1) < 4) :
    v = upSlot r (missCoord (Fin.insertNth r true v.1)) := by
  revert r v h; decide

private theorem not_lt_of_eq_upSlot_pk (r j₀ : Fin 5) (hjr : j₀ ≠ r) :
    ¬ Cube.weight (Fin.insertNth r true (upSlot r j₀).1) < 4 := by
  revert r j₀ hjr; decide

/-- 3-denominator cleared upper evaluation on `U₀` skipping the peeled slot `upSlot 0 r`:
when `upSlot 0 r ∉ R.vars` and `∀ v, R.degreeOf v ≤ 1`, its evaluation equals
`(∏ m ∈ (univ.erase 0).erase r, eval (a ∘ φ) (lowerA4 m)) * eval (upperProf Q (a ∘ φ) 0) R`
without ever requiring `eval (a ∘ φ) (lowerA4 r) ≠ 0`! -/
private def clearedU0Skip (Q : MvPolynomial (Vertex 4) K) (φ : InitialVertex 4 → InitialVertex 4)
    (r : Fin 5) (R : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  by
    classical
    exact ∑ d ∈ R.support, C (R.coeff d) *
      ∏ v : NonTop4,
        if hv : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
          X (φ ⟨Fin.insertNth 0 true v.1, hv⟩) ^ d v
        else if missCoord (Fin.insertNth 0 true v.1) = r then 1
        else if d v = 0 then
          rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q)
        else
          -(rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topBSub Q))

private theorem eval_clearedU0Skip [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (φ : InitialVertex 4 → InitialVertex 4) {r : Fin 5} (_hr0 : r ≠ 0)
    {R : MvPolynomial NonTop4 K} (hdeg : ∀ v : NonTop4, R.degreeOf v ≤ 1)
    (hnot : upSlot 0 r ∉ R.vars) (a : InitialData 4 K)
    (haA : ∀ m : Fin 5, m ≠ 0 → m ≠ r → eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0) :
    eval a (clearedU0Skip Q φ r R) =
      (∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase r, eval (a ∘ φ) (lowerA4 (polyFn Q) m)) *
        eval (upperProf Q (a ∘ φ) 0) R := by
  classical
  have hlowerA (m : Fin 5) :
      eval a (rename (φ ∘ lowerInitSub m) (topASub Q)) = eval (a ∘ φ) (lowerA4 (polyFn Q) m) := by
    rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]; rfl
  have hlowerB (m : Fin 5) :
      eval a (rename (φ ∘ lowerInitSub m) (topBSub Q)) = eval (a ∘ φ) (lowerB4 (polyFn Q) m) := by
    rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]; rfl
  have hup_lt (v : NonTop4) (hv : Cube.weight (Fin.insertNth 0 true v.1) < 4) :
      upperProf Q (a ∘ φ) 0 v = a (φ ⟨Fin.insertNth 0 true v.1, hv⟩) := by
    unfold upperProf collapseUpperProf
    simp only [hv, ↓reduceDIte, Function.comp_apply, id_eq]
  have hup_ge (v : NonTop4) (hv : ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4) :
      upperProf Q (a ∘ φ) 0 v =
        -eval (a ∘ φ) (lowerB4 (polyFn Q) (missCoord (Fin.insertNth 0 true v.1))) /
          eval (a ∘ φ) (lowerA4 (polyFn Q) (missCoord (Fin.insertNth 0 true v.1))) := by
    unfold upperProf collapseUpperProf
    simp only [hv, ↓reduceDIte, Function.comp_id]
  have hS3 : Finset.univ.filter (fun v : NonTop4 ↦
      ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 ∧ missCoord (Fin.insertNth 0 true v.1) ≠ r) =
      ((Finset.univ.erase (0 : Fin 5)).erase r).image (upSlot 0) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨hv, hmr⟩
      refine ⟨missCoord (Fin.insertNth 0 true v.1),
        ⟨hmr, missCoord_ne_of_not_lt_pk 0 v hv, trivial⟩, (eq_upSlot_of_not_lt_pk 0 v hv).symm⟩
    · rintro ⟨m, ⟨hmr, hm0, _⟩, rfl⟩
      exact ⟨weight_upSlot_not_lt_pk 0 m hm0, by rwa [missCoord_upSlot_eq_pk 0 m hm0]⟩
  have hprod_den :
      (∏ v ∈ Finset.univ.filter (fun v : NonTop4 ↦
          ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 ∧ missCoord (Fin.insertNth 0 true v.1) ≠ r),
        eval (a ∘ φ) (lowerA4 (polyFn Q) (missCoord (Fin.insertNth 0 true v.1)))) =
      ∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase r, eval (a ∘ φ) (lowerA4 (polyFn Q) m) := by
    rw [hS3, Finset.prod_image]
    · refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      rw [missCoord_upSlot_eq_pk 0 m hm0]
    · intro m₁ hm₁ m₂ hm₂ h
      have h1 : m₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm₁).2).1
      have h2 : m₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm₂).2).1
      have := congrArg (fun v : NonTop4 ↦ missCoord (Fin.insertNth 0 true v.1)) h
      rwa [missCoord_upSlot_eq_pk 0 m₁ h1, missCoord_upSlot_eq_pk 0 m₂ h2] at this
  have hterm (d : NonTop4 →₀ ℕ) (hd : d ∈ R.support) :
      eval a (C (R.coeff d) * ∏ v : NonTop4,
        if hv : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
          X (φ ⟨Fin.insertNth 0 true v.1, hv⟩) ^ d v
        else if missCoord (Fin.insertNth 0 true v.1) = r then 1
        else if d v = 0 then
          rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q)
        else
          -(rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topBSub Q))) =
      (∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase r, eval (a ∘ φ) (lowerA4 (polyFn Q) m)) *
        (R.coeff d * ∏ v : NonTop4, upperProf Q (a ∘ φ) 0 v ^ d v) := by
    rw [map_mul, eval_C, map_prod, ← hprod_den]
    have hmul_prod :
        (∏ v ∈ Finset.univ.filter (fun v : NonTop4 ↦
            ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 ∧ missCoord (Fin.insertNth 0 true v.1) ≠ r),
          eval (a ∘ φ) (lowerA4 (polyFn Q) (missCoord (Fin.insertNth 0 true v.1)))) *
        (∏ v : NonTop4, upperProf Q (a ∘ φ) 0 v ^ d v) =
        ∏ v : NonTop4,
          (if ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 ∧ missCoord (Fin.insertNth 0 true v.1) ≠ r then
            eval (a ∘ φ) (lowerA4 (polyFn Q) (missCoord (Fin.insertNth 0 true v.1)))
          else 1) * upperProf Q (a ∘ φ) 0 v ^ d v := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
    rw [mul_left_comm, hmul_prod]
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : Cube.weight (Fin.insertNth 0 true v.1) < 4
    · have h1 : (if h : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
            X (φ ⟨Fin.insertNth 0 true v.1, h⟩) ^ d v
          else if missCoord (Fin.insertNth 0 true v.1) = r then 1
          else if d v = 0 then
            rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q)
          else -(rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topBSub Q))) =
          X (φ ⟨Fin.insertNth 0 true v.1, hv⟩) ^ d v := by split_ifs; rfl
      have h2 : (if ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 ∧ missCoord (Fin.insertNth 0 true v.1) ≠ r then
            eval (a ∘ φ) (lowerA4 (polyFn Q) (missCoord (Fin.insertNth 0 true v.1)))
          else (1 : K)) = 1 := by split_ifs with hc; exact absurd hv hc.1; rfl
      rw [h1, h2, one_mul, map_pow, eval_X, hup_lt v hv]
    · by_cases hmr : missCoord (Fin.insertNth 0 true v.1) = r
      · have hv_eq : v = upSlot 0 r := by rw [eq_upSlot_of_not_lt_pk 0 v hv, hmr]
        have hdv_zero : d v = 0 := by
          by_contra hne
          apply hnot; rw [← hv_eq]
          exact (mem_vars_iff_mem_support v).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hne⟩
        have h1 : (if h : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
              X (φ ⟨Fin.insertNth 0 true v.1, h⟩) ^ d v
            else if missCoord (Fin.insertNth 0 true v.1) = r then 1
            else if d v = 0 then
              rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q)
            else -(rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topBSub Q))) = 1 := by
          split_ifs; rfl
        have h2 : (if ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 ∧ missCoord (Fin.insertNth 0 true v.1) ≠ r then
              eval (a ∘ φ) (lowerA4 (polyFn Q) (missCoord (Fin.insertNth 0 true v.1)))
            else (1 : K)) = 1 := by split_ifs with hc; exact absurd hmr hc.2; rfl
        rw [h1, h2, map_one, hdv_zero, pow_zero, one_mul]
      · have hm0 : missCoord (Fin.insertNth 0 true v.1) ≠ 0 := missCoord_ne_of_not_lt_pk 0 v hv
        have hA_ne : eval (a ∘ φ) (lowerA4 (polyFn Q) (missCoord (Fin.insertNth 0 true v.1))) ≠ 0 :=
          haA _ hm0 hmr
        have hdle : d v ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support v hd).trans (hdeg v)
        have h2 : (if ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 ∧ missCoord (Fin.insertNth 0 true v.1) ≠ r then
              eval (a ∘ φ) (lowerA4 (polyFn Q) (missCoord (Fin.insertNth 0 true v.1)))
            else (1 : K)) =
            eval (a ∘ φ) (lowerA4 (polyFn Q) (missCoord (Fin.insertNth 0 true v.1))) := by
          split_ifs with hc
          · rfl
          · exact absurd ⟨hv, hmr⟩ hc
        rw [h2]
        by_cases hdv0 : d v = 0
        · have h1 : (if h : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
                X (φ ⟨Fin.insertNth 0 true v.1, h⟩) ^ d v
              else if missCoord (Fin.insertNth 0 true v.1) = r then 1
              else if d v = 0 then
                rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q)
              else -(rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topBSub Q))) =
              rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q) := by
            split_ifs; rfl
          rw [h1, hdv0, pow_zero, mul_one, hlowerA]
        · have hdv1 : d v = 1 := by omega
          have h1 : (if h : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
                X (φ ⟨Fin.insertNth 0 true v.1, h⟩) ^ d v
              else if missCoord (Fin.insertNth 0 true v.1) = r then 1
              else if d v = 0 then
                rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q)
              else -(rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topBSub Q))) =
              -(rename (φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topBSub Q)) := by
            split_ifs; rfl
          rw [h1, hdv1, pow_one, map_neg, hlowerB, hup_ge v hv]
          field_simp [hA_ne]
  unfold clearedU0Skip
  rw [map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hterm d hd, eval_monomial]
  congr 1
  have hsupp_prod : (d.prod fun v e ↦ upperProf Q (a ∘ φ) 0 v ^ e) =
      ∏ v : NonTop4, upperProf Q (a ∘ φ) 0 v ^ d v := by
    rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ d.support) fun v _ hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
  rw [hsupp_prod]

set_option maxHeartbeats 1200000 in
/-- **Unified Cross-Identity + Peeling Engine on `d0a01Collapse5` and `d0a04Collapse5`:**
Given `ConstG0 Q S_κ P_κ`, for `(r, φ, e_free, u_free, x3v)` equal to either:
- `(1, d0a01Collapse5, edgeY5 0 1, w3Sub 0, edgeY5 0 2)` (using `hW1_s1` on `Ψ₁`), OR
- `(4, d0a04Collapse5, edgeY5 0 4, w3Sub 3, edgeY5 0 1)` (using `hW3_s1` on `Ψ₄`),
proves that on the entire collapse `φ`:
1. `S_κ(x₁, x₂, x₃) * B(Ψ₀) + P_κ(x₁, x₂, x₃) * A(Ψ₀) = 0` (cleared on `Ψ₀`);
2. BOTH the `u_free`-derivative and the `evalZeroVar u_free` of `S_κ B + P_κ A` vanish at `Ψ₀`
   for EVERY `a` where the 3 other lower faces `m ≠ 0, r` have `lowerA4 m ≠ 0`! -/
private theorem d0_peeled_linear_rel_on_U0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    {d S₃ P₃ S_κ P_κ : MvPolynomial (Fin 3) K}
    (hS3_ne : S₃ ≠ 0) (hα_eq : allDegAlpha Q = d * S₃) (hβ_eq : allDegBeta Q = -(d * P₃))
    (hS0 : (0 : Fin 3) ∉ S₃.vars) (hP0 : (0 : Fin 3) ∉ P₃.vars)
    (hG0 : ConstG0 Q S_κ P_κ)
    (hWy0_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    (r : Fin 5) (hr0 : r ≠ 0) (φ : InitialVertex 4 → InitialVertex 4)
    (e_free x3v : InitialVertex 4) (u_free : NonTop4) (q_axis : Fin 4)
    (hq_axis : clearedGradX Q (lagW3 q_axis) = 0)
    (hu_free_eq : upSlot 0 r = u_free)
    (hslot0 : upSlot r 0 = w3Sub 0)
    (hdist_verts : x3v ≠ emptyInit ∧ x3v ≠ w1Init 1 ∧ x3v ≠ w2Init 1 2 (by decide) ∧
      e_free ≠ emptyInit ∧ e_free ≠ w1Init 1 ∧ e_free ≠ w2Init 1 2 (by decide) ∧ e_free ≠ x3v)
    (hφ_L0_axis : ∀ a : InitialData 4 K,
      a ∘ φ ∘ lowerInitSub 0 =
        update (wLowNonTop (a emptyInit) (a (w1Init 1)) (a (w2Init 1 2 (by decide))) (a x3v))
          (w3Sub q_axis) (a e_free))
    (hφ_facS : ∀ m : Fin 5, m ≠ 0 → ∀ u, φ (lowerInitSub m u) = collEmb φ s1Collapse4 m (s1Collapse4 u))
    (hφ_injS : ∀ m : Fin 5, m ≠ 0 → Injective (collEmb φ s1Collapse4 m))
    (hφ_efree_Lr : ∀ u : NonTop4, φ (lowerInitSub r u) = e_free ↔ u = w3Sub 0)
    (hφ_efree_other : ∀ m : Fin 5, m ≠ 0 → m ≠ r → ∀ u : NonTop4, φ (lowerInitSub m u) ≠ e_free)
    (hφ_efree_U0 : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth 0 true u.1) < 4) →
      φ ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e_free)
    (hφ_Ur_le2 : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) →
      φ ⟨Fin.insertNth r true u.1, hw⟩ = φ (upperInitMap r (s1Collapse4 u)))
    (hφ_Ur_inj : ∀ u v : NonTop4, Cube.weight u.1 ≤ 2 → Cube.weight v.1 ≤ 2 →
      s1Collapse4 u = u → s1Collapse4 v = v → φ (upperInitMap r u) = φ (upperInitMap r v) → u = v)
    (hφ_Ur_params : φ (upperInitMap r bSub) = w1Init 1 ∧
      φ (upperInitMap r (w1Sub 1)) = w2Init 1 2 (by decide) ∧
      φ (upperInitMap r (w2Sub 1 2 (by decide))) = x3v)
    -- Three private lag pivots `(k₁, e₁), (k₂, e₂), (k₃, e₃)` for `Ψ_r` in slot `s_piv`!
    (k₁ k₂ k₃ : Fin 5) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0)
    (hk₁r : k₁ ≠ r) (hk₂r : k₂ ≠ r) (hk₃r : k₃ ≠ r)
    (hk₁₂ : k₁ ≠ k₂) (hk₁₃ : k₁ ≠ k₃) (hk₂₃ : k₂ ≠ k₃)
    (e₁ e₂ e₃ : InitialVertex 4) (s_piv : NonTop4)
    (hWs_piv : rename s1Collapse4 (wronskianSub Q s_piv) ≠ 0)
    (huniq1 : ∀ u : NonTop4, φ (lowerInitSub k₁ u) = e₁ ↔ u = s_piv)
    (huniq2 : ∀ u : NonTop4, φ (lowerInitSub k₂ u) = e₂ ↔ u = s_piv)
    (huniq3 : ∀ u : NonTop4, φ (lowerInitSub k₃ u) = e₃ ↔ u = s_piv)
    (hnot1_U : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) → φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e₁)
    (hnot2_U : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) → φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e₂)
    (hnot3_U : ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth r true u.1) < 4) → φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e₃)
    (hnot1_L : ∀ m : Fin 5, m ≠ r → m ≠ k₁ → ∀ u : NonTop4, φ (lowerInitSub m u) ≠ e₁)
    (hnot2_L : ∀ m : Fin 5, m ≠ r → m ≠ k₁ → m ≠ k₂ → ∀ u : NonTop4, φ (lowerInitSub m u) ≠ e₂)
    (hnot3_L : ∀ m : Fin 5, m ≠ r → m ≠ k₁ → m ≠ k₂ → m ≠ k₃ → ∀ u : NonTop4, φ (lowerInitSub m u) ≠ e₃)
    (_hnot2_Lk1 : ∀ u : NonTop4, φ (lowerInitSub k₁ u) ≠ e₂)
    (_hnot3_Lk1 : ∀ u : NonTop4, φ (lowerInitSub k₁ u) ≠ e₃)
    (_hnot3_Lk2 : ∀ u : NonTop4, φ (lowerInitSub k₂ u) ≠ e₃)
    (hslot1 : upSlot r k₁ = w3Sub 1) (hslot2 : upSlot r k₂ = w3Sub 2) (hslot3 : upSlot r k₃ = w3Sub 3) :
    let emb3 : Fin 3 → InitialVertex 4 := ![w1Init 1, w2Init 1 2 (by decide), x3v]
    -- Full cleared identity on `Ψ₀`:
    rename emb3 S_κ * clearedCollapseUpper Q φ 0 (topBSub Q) +
      rename emb3 P_κ * clearedCollapseUpper Q φ 0 (topASub Q) = 0 ∧
    -- Peeled `u_free`-derivative and `evalZeroVar u_free` identities on `Ψ₀`:
    (∀ a : InitialData 4 K, (∀ m : Fin 5, m ≠ 0 → m ≠ r → eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0) →
      ∀ z : K,
        eval (a ∘ emb3) S_κ * eval (update (upperProf Q (a ∘ φ) 0) u_free z) (topBSub Q) +
          eval (a ∘ emb3) P_κ * eval (update (upperProf Q (a ∘ φ) 0) u_free z) (topASub Q) = 0) := by
  have hMA := hC.multiAffine
  let emb3 : Fin 3 → InitialVertex 4 := ![w1Init 1, w2Init 1 2 (by decide), x3v]
  let embα : Fin 3 → InitialVertex 4 := ![emptyInit, w2Init 1 2 (by decide), x3v]
  have hembα_inj : Injective embα := by
    intro i j hij
    have h02 : emptyInit ≠ w2Init 1 2 (by decide) := by decide
    fin_cases i <;> fin_cases j <;> simp [embα] at hij ⊢
    · exact absurd hij h02
    · exact absurd hij.symm hdist_verts.1
    · exact absurd hij.symm h02
    · exact absurd hij.symm hdist_verts.2.2.1
    · exact absurd hij hdist_verts.1
    · exact absurd hij hdist_verts.2.2.1
  have hα_emb_ne : rename embα (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective embα hembα_inj (h0.trans (map_zero _).symm))
  have hA_wLow : rename wLowCollapse (topASub Q) ≠ 0 := wLowA_ne_of_allDegAlpha_ne hMA hα
  have hAS : rename s1Collapse4 (topASub Q) ≠ 0 := fun h0 ↦ hA_wLow <| by
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
      funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, h0, map_zero]
  have hA_ne (m : Fin 5) : rename φ (lowerA4 (polyFn Q) m) ≠ 0 := by
    rw [rename_lowerA4_eq hMA]
    by_cases hm : m = 0
    · subst hm; intro h0; apply hA_wLow
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial (Fin 4) K)) one_ne_zero fun x _ ↦ ?_
      let a : InitialData 4 K := fun w ↦
        if w = emptyInit then x 0
        else if w = w1Init 1 then x 1
        else if w = w2Init 1 2 (by decide) then x 2
        else x 3
      have hev := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_rename, hφ_L0_axis a] at hev
      have ha0 : a emptyInit = x 0 := by simp [a]
      have ha1 : a (w1Init 1) = x 1 := by simp [a, show w1Init 1 ≠ emptyInit by decide]
      have ha2 : a (w2Init 1 2 (by decide)) = x 2 := by
        simp [a, show w2Init 1 2 (by decide) ≠ emptyInit by decide,
          show w2Init 1 2 (by decide) ≠ w1Init 1 by decide]
      have hax3 : a x3v = x 3 := by
        simp [a, hdist_verts.1, hdist_verts.2.1, hdist_verts.2.2.1]
      have haef : a e_free = x 3 := by
        simp [a, hdist_verts.2.2.2.1, hdist_verts.2.2.2.2.1, hdist_verts.2.2.2.2.2.1]
      rw [ha0, ha1, ha2, hax3, haef] at hev
      have hself : update (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (w3Sub q_axis) (x 3) =
          wLowNonTop (x 0) (x 1) (x 2) (x 3) := by
        have hqval : wLowNonTop (x 0) (x 1) (x 2) (x 3) (w3Sub q_axis) = x 3 := by
          unfold wLowNonTop wLowCollapse
          have hwt : Cube.weight (w3Sub q_axis).1 = 3 :=
            (show ∀ j : Fin 4, Cube.weight (w3Sub j).1 = 3 by decide) q_axis
          simp [hwt]
        conv_lhs => arg 3; rw [← hqval]
        exact update_eq_self _ _
      rw [hself] at hev
      have hx_eq : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [hx_eq, eval_rename_wLowCollapse]; exact hev
    · exact lower_rename_ne_zero_of_fac (hφ_facS m hm) (hφ_injS m hm) hAS
  have hS3_indep0 (a b c : K) : eval ![a, b, c] S₃ = eval ![0, b, c] S₃ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hS0
      · rfl
      · rfl
  have hP3_indep0 (a b c : K) : eval ![a, b, c] P₃ = eval ![0, b, c] P₃ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hP0
      · rfl
      · rfl
  let gOf (a : InitialData 4 K) : NonTop4 → K := fun u ↦
    if u = w3Sub 0 then lowerZ Q id (a ∘ φ) 0
    else if u = w3Sub 1 then lowerZ Q id (a ∘ φ) k₁
    else if u = w3Sub 2 then lowerZ Q id (a ∘ φ) k₂
    else if u = w3Sub 3 then lowerZ Q id (a ∘ φ) k₃
    else a (φ (upperInitMap r u))
  have hlowerZ0_eq (a : InitialData 4 K)
      (hA0 : eval (a ∘ φ) (lowerA4 (polyFn Q) 0) ≠ 0)
      (hαa : eval (a ∘ embα) (allDegAlpha Q) ≠ 0) :
      lowerZ Q id (a ∘ φ) 0 =
        -eval ![a emptyInit, a (w2Init 1 2 (by decide)), a x3v] (allDegBeta Q) /
          eval ![a emptyInit, a (w2Init 1 2 (by decide)), a x3v] (allDegAlpha Q) := by
    have haemb : a ∘ embα = ![a emptyInit, a (w2Init 1 2 (by decide)), a x3v] := by
      funext i; fin_cases i <;> rfl
    rw [haemb] at hαa
    have hαv := congrArg (MvPolynomial.eval ![a emptyInit, a (w2Init 1 2 (by decide)), a x3v]) hα_eq
    have hβv := congrArg (MvPolynomial.eval ![a emptyInit, a (w2Init 1 2 (by decide)), a x3v]) hβ_eq
    rw [map_mul, hS3_indep0] at hαv
    rw [map_neg, map_mul, hP3_indep0] at hβv
    have hd_ev : eval ![a emptyInit, a (w2Init 1 2 (by decide)), a x3v] d ≠ 0 :=
      left_ne_zero_of_mul (hαv ▸ hαa)
    have hS_ev : eval ![0, a (w2Init 1 2 (by decide)), a x3v] S₃ ≠ 0 :=
      right_ne_zero_of_mul (hαv ▸ hαa)
    have hax := axis_linear_eq_zero hMA hΔ hα hα_eq hβ_eq hS0 hP0 q_axis hq_axis
      (a emptyInit) (a (w1Init 1)) (a (w2Init 1 2 (by decide))) (a x3v) (a e_free)
    rw [← hφ_L0_axis a] at hax
    have hA0' : eval (a ∘ φ ∘ lowerInitSub 0) (topASub Q) ≠ 0 := by
      rwa [lowerA4_eq_rename_topASub hMA, eval_rename] at hA0
    rw [lowerZ_id_eq hMA]
    change -eval (a ∘ φ ∘ lowerInitSub 0) (topBSub Q) / eval (a ∘ φ ∘ lowerInitSub 0) (topASub Q) = _
    rw [hαv, hβv]
    field_simp [hA0', hd_ev, hS_ev]
    linear_combination -hax
  have hΨr_eq_gOf (a : InitialData 4 K) (R : MvPolynomial NonTop4 K) :
      eval (upperProf Q (a ∘ φ) r) R =
        eval (update (gOf a) (w3Sub 0) (lowerZ Q id (a ∘ φ) 0)) (rename s1Collapse4 R) := by
    rw [eval_rename]
    refine congrArg (fun f ↦ eval f R) (funext fun u ↦ ?_)
    dsimp only [Function.comp_apply]
    by_cases h0 : u = w3Sub 0
    · subst h0
      rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide, update_self]
      conv_lhs => rw [← hslot0]
      unfold upperProf collapseUpperProf lowerZ
      simp only [weight_upSlot_not_lt_pk r 0 hr0.symm, ↓reduceDIte, missCoord_upSlot_eq_pk r 0 hr0.symm]
    · by_cases h1 : u = w3Sub 1
      · subst h1
        rw [show s1Collapse4 (w3Sub 1) = w3Sub 1 by decide,
          update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0)]
        conv_lhs => rw [← hslot1]
        unfold upperProf collapseUpperProf gOf lowerZ
        simp only [weight_upSlot_not_lt_pk r k₁ hk₁r, ↓reduceDIte, missCoord_upSlot_eq_pk r k₁ hk₁r,
          show w3Sub 1 ≠ w3Sub 0 by decide, ↓reduceIte]
      · by_cases h2 : u = w3Sub 2
        · subst h2
          rw [show s1Collapse4 (w3Sub 2) = w3Sub 2 by decide,
            update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0)]
          conv_lhs => rw [← hslot2]
          unfold upperProf collapseUpperProf gOf lowerZ
          simp only [weight_upSlot_not_lt_pk r k₂ hk₂r, ↓reduceDIte, missCoord_upSlot_eq_pk r k₂ hk₂r,
            show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 1 by decide, ↓reduceIte]
        · by_cases h3 : u = w3Sub 3
          · subst h3
            rw [show s1Collapse4 (w3Sub 3) = w3Sub 3 by decide,
              update_of_ne (by decide : w3Sub 3 ≠ w3Sub 0)]
            conv_lhs => rw [← hslot3]
            unfold upperProf collapseUpperProf gOf lowerZ
            simp only [weight_upSlot_not_lt_pk r k₃ hk₃r, ↓reduceDIte, missCoord_upSlot_eq_pk r k₃ hk₃r,
              show w3Sub 3 ≠ w3Sub 0 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
              show w3Sub 3 ≠ w3Sub 2 by decide, ↓reduceIte]
          · have hlt : Cube.weight (Fin.insertNth r true u.1) < 4 :=
              wt_ins_lt4_of_ne_w3_pk r u h0 h1 h2 h3
            have hs_le2 : Cube.weight (s1Collapse4 u).1 ≤ 2 :=
              s1Collapse4_le2_mem_pk u h0 h1 h2 h3
            have hs_ne0 : s1Collapse4 u ≠ w3Sub 0 := fun h ↦ by
              rw [h] at hs_le2; revert hs_le2; decide
            have hs_ne1 : s1Collapse4 u ≠ w3Sub 1 := fun h ↦ by
              rw [h] at hs_le2; revert hs_le2; decide
            have hs_ne2 : s1Collapse4 u ≠ w3Sub 2 := fun h ↦ by
              rw [h] at hs_le2; revert hs_le2; decide
            have hs_ne3 : s1Collapse4 u ≠ w3Sub 3 := fun h ↦ by
              rw [h] at hs_le2; revert hs_le2; decide
            unfold upperProf collapseUpperProf
            simp only [hlt, ↓reduceDIte, update_of_ne hs_ne0, gOf, hs_ne0, hs_ne1, hs_ne2, hs_ne3, ↓reduceIte]
            exact congrArg a (hφ_Ur_le2 u hlt)
  have hgOf_params (a : InitialData 4 K) :
      gOf a bSub = a (w1Init 1) ∧
      gOf a (w1Sub 1) = a (w2Init 1 2 (by decide)) ∧
      gOf a (w2Sub 1 2 (by decide)) = a x3v := by
    refine ⟨?_, ?_, ?_⟩
    · simp [gOf, show bSub ≠ w3Sub 0 by decide, show bSub ≠ w3Sub 1 by decide,
        show bSub ≠ w3Sub 2 by decide, show bSub ≠ w3Sub 3 by decide, hφ_Ur_params.1]
    · simp [gOf, show w1Sub 1 ≠ w3Sub 0 by decide, show w1Sub 1 ≠ w3Sub 1 by decide,
        show w1Sub 1 ≠ w3Sub 2 by decide, show w1Sub 1 ≠ w3Sub 3 by decide, hφ_Ur_params.2.1]
    · simp [gOf, show w2Sub 1 2 (by decide) ≠ w3Sub 0 by decide,
        show w2Sub 1 2 (by decide) ≠ w3Sub 1 by decide,
        show w2Sub 1 2 (by decide) ≠ w3Sub 2 by decide,
        show w2Sub 1 2 (by decide) ≠ w3Sub 3 by decide, hφ_Ur_params.2.2]
  have hΨr_rel (a : InitialData 4 K)
      (hA0 : eval (a ∘ φ) (lowerA4 (polyFn Q) 0) ≠ 0)
      (hαa : eval (a ∘ embα) (allDegAlpha Q) ≠ 0) :
      eval (a ∘ emb3) S_κ * eval (upperProf Q (a ∘ φ) r) (topBSub Q) +
        eval (a ∘ emb3) P_κ * eval (upperProf Q (a ∘ φ) r) (topASub Q) = 0 := by
    rw [hΨr_eq_gOf a (topBSub Q), hΨr_eq_gOf a (topASub Q), hlowerZ0_eq a hA0 hαa]
    have haemb3 : a ∘ emb3 = ![gOf a bSub, gOf a (w1Sub 1), gOf a (w2Sub 1 2 (by decide))] := by
      funext i; fin_cases i <;> simp [emb3, hgOf_params a]
    have haembα : a ∘ embα = ![a emptyInit, gOf a (w1Sub 1), gOf a (w2Sub 1 2 (by decide))] := by
      funext i; fin_cases i <;> simp [embα, hgOf_params a]
    rw [haemb3]
    have hαa' : eval ![a emptyInit, gOf a (w1Sub 1), gOf a (w2Sub 1 2 (by decide))] (allDegAlpha Q) ≠ 0 := by
      rwa [← haembα]
    have h := hG0.2 (gOf a) (a emptyInit) hαa'
    simp only [hgOf_params a] at h ⊢
    exact h
  -- Step 2: `(A(Ψ_r), B(Ψ_r)) ≢ (0, 0)` on `φ` by 3-slot Möbius peeling + Fact E (`hWy0_s1 ≠ 0`)!
  have hΨr_nz : clearedCollapseUpper Q φ r (topASub Q) ≠ 0 ∨
      clearedCollapseUpper Q φ r (topBSub Q) ≠ 0 := by
    by_contra hboth; push Not at hboth
    obtain ⟨hAr0, hBr0⟩ := hboth
    let G0 : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, rename φ (lowerA4 (polyFn Q) m)) * rename embα (allDegAlpha Q)
    have hG0_ne : G0 ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) hα_emb_ne
    have hAB_gOf : ∀ a : InitialData 4 K, eval a G0 ≠ 0 →
        eval (update (gOf a) (w3Sub 0) (lowerZ Q id (a ∘ φ) 0)) (rename s1Collapse4 (topASub Q)) = 0 ∧
        eval (update (gOf a) (w3Sub 0) (lowerZ Q id (a ∘ φ) 0)) (rename s1Collapse4 (topBSub Q)) = 0 := by
      intro a ha
      rw [map_mul, map_prod] at ha
      have hAm (m : Fin 5) : eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0 := by
        have := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul ha) m (Finset.mem_univ m)
        rwa [eval_rename] at this
      have hden : (∏ m ∈ Finset.univ.erase r, eval (a ∘ φ) (lowerA4 (polyFn Q) m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAm m
      have hA_ev := congrArg (MvPolynomial.eval a) hAr0
      have hB_ev := congrArg (MvPolynomial.eval a) hBr0
      rw [map_zero, eval_clearedCollapseUpper_erase (P := Q) φ r (topASub Q)
        (degreeOf_topASub_le_one hMA) a (fun m _ ↦ hAm m)] at hA_ev
      rw [map_zero, eval_clearedCollapseUpper_erase (P := Q) φ r (topBSub Q)
        (degreeOf_topBSub_le_one hMA) a (fun m _ ↦ hAm m)] at hB_ev
      rw [← hΨr_eq_gOf a (topASub Q), ← hΨr_eq_gOf a (topBSub Q)]
      exact ⟨(mul_eq_zero.mp hA_ev).resolve_left hden, (mul_eq_zero.mp hB_ev).resolve_left hden⟩
    -- Peel slots `w3Sub 1, w3Sub 2, w3Sub 3` from `gOfS` using private pivots `(k₁, e₁), (k₂, e₂), (k₃, e₃)`!
    let gOfS (a : InitialData 4 K) : NonTop4 → K := fun u ↦
      if u = w3Sub 0 then lowerZ Q id (a ∘ φ) 0
      else if u = w3Sub 1 then lowerZ Q id (a ∘ φ) k₁
      else if u = w3Sub 2 then lowerZ Q id (a ∘ φ) k₂
      else if u = w3Sub 3 then lowerZ Q id (a ∘ φ) k₃
      else a (φ (upperInitMap r (s1Collapse4 u)))
    have hgOfS_eq (a : InitialData 4 K) (z₀ : K) (R : MvPolynomial NonTop4 K) :
        eval (update (gOf a) (w3Sub 0) z₀) (rename s1Collapse4 R) =
          eval (update (gOfS a) (w3Sub 0) z₀) (rename s1Collapse4 R) := by
      rw [eval_rename, eval_rename]
      refine congrArg (fun f ↦ eval f R) (funext fun u ↦ ?_)
      dsimp only [Function.comp_apply]
      by_cases h0 : s1Collapse4 u = w3Sub 0
      · simp [h0]
      · simp only [update_of_ne h0, gOf, gOfS, h0, ↓reduceIte, s1Collapse4_idem_pk]
    have hWk (k : Fin 5) (hk0 : k ≠ 0) :
        rename (φ ∘ lowerInitSub k) (wronskianSub Q s_piv) ≠ 0 :=
      lower_rename_ne_zero_of_fac (hφ_facS k hk0) (hφ_injS k hk0) hWs_piv
    have hnotL_lowerZ (e : InitialVertex 4) (m : Fin 5)
        (hnot : ∀ u : NonTop4, φ (lowerInitSub m u) ≠ e) (a : InitialData 4 K) (t : K) :
        lowerZ Q id (update a e t ∘ φ) m = lowerZ Q id (a ∘ φ) m := by
      have hcomp : update a e t ∘ φ ∘ lowerInitSub m = a ∘ φ ∘ lowerInitSub m := by
        funext u; exact update_of_ne (hnot u) t a
      rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA]
      change -eval (update a e t ∘ φ ∘ lowerInitSub m) (topBSub Q) /
          eval (update a e t ∘ φ ∘ lowerInitSub m) (topASub Q) =
        -eval (a ∘ φ ∘ lowerInitSub m) (topBSub Q) /
          eval (a ∘ φ ∘ lowerInitSub m) (topASub Q)
      rw [hcomp]
    have hpeel3 (R : MvPolynomial NonTop4 K)
        (hvan0 : ∀ a : InitialData 4 K, eval a G0 ≠ 0 →
          eval (gOfS a) (rename s1Collapse4 R) = 0) :
        ∃ G3 : MvPolynomial (InitialVertex 4) K, G3 ≠ 0 ∧
          ∀ a : InitialData 4 K, eval a G3 ≠ 0 → ∀ z₁ z₂ z₃ : K,
            eval (update (update (update (gOfS a) (w3Sub 1) z₁) (w3Sub 2) z₂) (w3Sub 3) z₃)
              (rename s1Collapse4 R) = 0 := by
      -- Peel 1: `(k₁, e₁)` into `w3Sub 1`
      obtain ⟨G1, hG1_ne, hG1⟩ := peel_mobius_slot (α := Unit) hMA huniq1 (hWk k₁ hk₁) hG0_ne
        (Target := rename s1Collapse4 R) (fun _ a ↦ gOfS a)
        (fun _ a t _ ↦ by
          funext u
          by_cases h1 : u = w3Sub 1
          · subst h1; rw [update_self]; simp only [gOfS, show w3Sub 1 ≠ w3Sub 0 by decide, ↓reduceIte]
          · rw [update_of_ne h1]
            by_cases h0 : u = w3Sub 0
            · subst h0; simp only [gOfS, ↓reduceIte]
              exact hnotL_lowerZ e₁ 0 (hnot1_L 0 hr0.symm hk₁.symm) a t
            · by_cases h2 : u = w3Sub 2
              · subst h2; simp only [gOfS, h0, h1, ↓reduceIte]
                exact hnotL_lowerZ e₁ k₂ (hnot1_L k₂ hk₂r hk₁₂.symm) a t
              · by_cases h3 : u = w3Sub 3
                · subst h3; simp only [gOfS, h0, h1, h2, ↓reduceIte]
                  exact hnotL_lowerZ e₁ k₃ (hnot1_L k₃ hk₃r hk₁₃.symm) a t
                · have hlt := wt_ins_lt4_of_ne_w3_pk r u h0 h1 h2 h3
                  simp only [gOfS, h0, h1, h2, h3, ↓reduceIte]
                  rw [← hφ_Ur_le2 u hlt]; exact update_of_ne (hnot1_U u hlt) t a)
        (fun a ha _ ↦ hvan0 a ha)
      -- Peel 2: `(k₂, e₂)` into `w3Sub 2`
      obtain ⟨G2, hG2_ne, hG2⟩ := peel_mobius_slot (α := K) hMA huniq2 (hWk k₂ hk₂) hG1_ne
        (Target := rename s1Collapse4 R) (fun z₁ a ↦ update (gOfS a) (w3Sub 1) z₁)
        (fun z₁ a t _ ↦ by
          funext u
          by_cases h2 : u = w3Sub 2
          · subst h2; rw [update_self, update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1)]
            simp only [gOfS, show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 1 by decide, ↓reduceIte]
          · rw [update_of_ne h2]
            by_cases h1 : u = w3Sub 1
            · subst h1; rw [update_self, update_self]
            · rw [update_of_ne h1, update_of_ne h1]
              by_cases h0 : u = w3Sub 0
              · subst h0; simp only [gOfS, ↓reduceIte]
                exact hnotL_lowerZ e₂ 0 (hnot2_L 0 hr0.symm hk₁.symm hk₂.symm) a t
              · by_cases h3 : u = w3Sub 3
                · subst h3; simp only [gOfS, h0, h1, h2, ↓reduceIte]
                  exact hnotL_lowerZ e₂ k₃ (hnot2_L k₃ hk₃r hk₁₃.symm hk₂₃.symm) a t
                · have hlt := wt_ins_lt4_of_ne_w3_pk r u h0 h1 h2 h3
                  simp only [gOfS, h0, h1, h2, h3, ↓reduceIte]
                  rw [← hφ_Ur_le2 u hlt]; exact update_of_ne (hnot2_U u hlt) t a)
        (fun a ha z₁ ↦ hG1 a ha () z₁)
      -- Peel 3: `(k₃, e₃)` into `w3Sub 3`
      obtain ⟨G3, hG3_ne, hG3⟩ := peel_mobius_slot (α := K × K) hMA huniq3 (hWk k₃ hk₃) hG2_ne
        (Target := rename s1Collapse4 R) (fun p a ↦ update (update (gOfS a) (w3Sub 1) p.1) (w3Sub 2) p.2)
        (fun p a t _ ↦ by
          funext u
          by_cases h3 : u = w3Sub 3
          · subst h3
            rw [update_self, update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2),
              update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1)]
            simp only [gOfS, show w3Sub 3 ≠ w3Sub 0 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
              show w3Sub 3 ≠ w3Sub 2 by decide, ↓reduceIte]
          · rw [update_of_ne h3]
            by_cases h2 : u = w3Sub 2
            · subst h2; rw [update_self, update_self]
            · rw [update_of_ne h2, update_of_ne h2]
              by_cases h1 : u = w3Sub 1
              · subst h1; rw [update_self, update_self]
              · rw [update_of_ne h1, update_of_ne h1]
                by_cases h0 : u = w3Sub 0
                · subst h0; simp only [gOfS, ↓reduceIte]
                  exact hnotL_lowerZ e₃ 0 (hnot3_L 0 hr0.symm hk₁.symm hk₂.symm hk₃.symm) a t
                · have hlt := wt_ins_lt4_of_ne_w3_pk r u h0 h1 h2 h3
                  simp only [gOfS, h0, h1, h2, h3, ↓reduceIte]
                  rw [← hφ_Ur_le2 u hlt]; exact update_of_ne (hnot3_U u hlt) t a)
        (fun a ha p ↦ hG2 a ha p.1 p.2)
      exact ⟨G3, hG3_ne, fun a ha z₁ z₂ z₃ ↦ hG3 a ha (z₁, z₂) z₃⟩
    have hvanA0 : ∀ a : InitialData 4 K, eval a G0 ≠ 0 → eval (gOfS a) (rename s1Collapse4 (topASub Q)) = 0 := by
      intro a ha
      have h1 := (hAB_gOf a ha).1
      rw [hgOfS_eq] at h1
      have hself : update (gOfS a) (w3Sub 0) (lowerZ Q id (a ∘ φ) 0) = gOfS a := by
        have hv : gOfS a (w3Sub 0) = lowerZ Q id (a ∘ φ) 0 := by simp [gOfS]
        rw [← hv, update_eq_self]
      rwa [hself] at h1
    have hvanB0 : ∀ a : InitialData 4 K, eval a G0 ≠ 0 → eval (gOfS a) (rename s1Collapse4 (topBSub Q)) = 0 := by
      intro a ha
      have h1 := (hAB_gOf a ha).2
      rw [hgOfS_eq] at h1
      have hself : update (gOfS a) (w3Sub 0) (lowerZ Q id (a ∘ φ) 0) = gOfS a := by
        have hv : gOfS a (w3Sub 0) = lowerZ Q id (a ∘ φ) 0 := by simp [gOfS]
        rw [← hv, update_eq_self]
      rwa [hself] at h1
    obtain ⟨GA, hGA_ne, hGA⟩ := hpeel3 (topASub Q) hvanA0
    obtain ⟨GB, hGB_ne, hGB⟩ := hpeel3 (topBSub Q) hvanB0
    -- Lift the product guard `GA * GB * G0` into a nonzero polynomial `G_sub : MvPolynomial NonTop4 K`
    -- on the 7 `s1Collapse4`-fixed weight-≤ 2 slots, then contradict Fact E (`hWy0_s1 ≠ 0`)!
    let GAB : MvPolynomial (InitialVertex 4) K := GA * GB * G0
    have hGAB_ne : GAB ≠ 0 := mul_ne_zero (mul_ne_zero hGA_ne hGB_ne) hG0_ne
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hGAB_ne
    let S7 : Finset NonTop4 := Finset.univ.filter fun u : NonTop4 ↦
      Cube.weight u.1 ≤ 2 ∧ s1Collapse4 u = u
    have hw1_S7 : w1Sub 1 ∈ S7 := by simp [S7]; decide
    have hw2_S7 : w2Sub 1 2 (by decide) ∈ S7 := by simp [S7]; decide
    let map7 : InitialVertex 4 → MvPolynomial NonTop4 K := fun w ↦ by
      classical
      exact if h : ∃ u ∈ S7, φ (upperInitMap r u) = w then X h.choose else C (a₀ w)
    let G_sub : MvPolynomial NonTop4 K := MvPolynomial.aeval map7 GAB
    have hG_sub_ne : G_sub ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun u : NonTop4 ↦ a₀ (φ (upperInitMap r u)))) h0
      rw [map_zero, eval_aeval_eq_pk] at hev
      have hfun : (fun w ↦ eval (fun u ↦ a₀ (φ (upperInitMap r u))) (map7 w)) = a₀ := by
        funext w; dsimp only [map7]
        split_ifs with h
        · rw [eval_X]; exact congrArg a₀ h.choose_spec.2
        · rw [eval_C]
      rw [hfun] at hev; exact ha₀ hev
    apply hWy0_s1
    refine s1W_y0_eq_zero_of_both_vanish_G0 (P₃ := P₃) hMA hS3_ne hS0 hG_sub_ne fun g hg hS3g ↦ ?_
    let a : InitialData 4 K := fun w ↦ eval g (map7 w)
    have ha_GAB : eval a GAB ≠ 0 := by
      rwa [show eval a GAB = eval g G_sub from (eval_aeval_eq_pk map7 g GAB).symm]
    have ha_GAB' : eval a GA * eval a GB * eval a G0 ≠ 0 := by
      dsimp only [GAB] at ha_GAB; rwa [map_mul, map_mul] at ha_GAB
    have ha_GA : eval a GA ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ha_GAB')
    have ha_GB : eval a GB ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ha_GAB')
    have ha_G0 : eval a G0 ≠ 0 := right_ne_zero_of_mul ha_GAB'
    have ha_A0 : eval (a ∘ φ) (lowerA4 (polyFn Q) 0) ≠ 0 := by
      have := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (by rwa [map_mul, map_prod] at ha_G0))
        (0 : Fin 5) (Finset.mem_univ (0 : Fin 5))
      rwa [eval_rename] at this
    have ha_α : eval (a ∘ embα) (allDegAlpha Q) ≠ 0 := by
      have := right_ne_zero_of_mul (by rwa [map_mul] at ha_G0)
      rwa [eval_rename] at this
    have ha_slot (u : NonTop4) (hu : u ∈ S7) : a (φ (upperInitMap r u)) = g u := by
      dsimp only [a, map7]
      have hex : ∃ v ∈ S7, φ (upperInitMap r v) = φ (upperInitMap r u) := ⟨u, hu, rfl⟩
      rw [dite_eq_left hex, eval_X]
      have hspec := hex.choose_spec
      have hu_mem := Finset.mem_filter.mp hu
      have hv_mem := Finset.mem_filter.mp hspec.1
      have heq := hφ_Ur_inj hex.choose u hv_mem.2.1 hu_mem.2.1 hv_mem.2.2 hu_mem.2.2 hspec.2
      rw [heq]
    have ha_w2 : a (w2Init 1 2 (by decide)) = g (w1Sub 1) := by
      rw [← hφ_Ur_params.2.1]; exact ha_slot (w1Sub 1) hw1_S7
    have ha_x3 : a x3v = g (w2Sub 1 2 (by decide)) := by
      rw [← hφ_Ur_params.2.2]; exact ha_slot (w2Sub 1 2 (by decide)) hw2_S7
    have hZ0_eq : lowerZ Q id (a ∘ φ) 0 =
        eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] P₃ /
          eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ := by
      rw [hlowerZ0_eq a ha_A0 ha_α, ha_w2, ha_x3]
      have hαv := congrArg (MvPolynomial.eval ![a emptyInit, g (w1Sub 1), g (w2Sub 1 2 (by decide))]) hα_eq
      have hβv := congrArg (MvPolynomial.eval ![a emptyInit, g (w1Sub 1), g (w2Sub 1 2 (by decide))]) hβ_eq
      rw [map_mul, hS3_indep0] at hαv
      rw [map_neg, map_mul, hP3_indep0] at hβv
      have haemb : a ∘ embα = ![a emptyInit, g (w1Sub 1), g (w2Sub 1 2 (by decide))] := by
        funext i; fin_cases i
        · rfl
        · exact ha_w2
        · exact ha_x3
      rw [haemb] at ha_α
      have hd_ev : eval ![a emptyInit, g (w1Sub 1), g (w2Sub 1 2 (by decide))] d ≠ 0 :=
        left_ne_zero_of_mul (hαv ▸ ha_α)
      rw [hαv, hβv]; field_simp [hd_ev, hS3g]
    have hprof_eq (R : MvPolynomial NonTop4 K) :
        eval (update g (w3Sub 0) (eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] P₃ /
            eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃)) (rename s1Collapse4 R) =
          eval (update (update (update (gOfS a) (w3Sub 1) (g (w3Sub 1))) (w3Sub 2) (g (w3Sub 2)))
            (w3Sub 3) (g (w3Sub 3))) (rename s1Collapse4 R) := by
      rw [eval_rename, eval_rename]
      refine congrArg (fun f ↦ eval f R) (funext fun u ↦ ?_)
      dsimp only [Function.comp_apply]
      by_cases h0 : u = w3Sub 0
      · subst h0
        simp [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide,
          show w3Sub 0 ≠ w3Sub 1 by decide, show w3Sub 0 ≠ w3Sub 2 by decide,
          show w3Sub 0 ≠ w3Sub 3 by decide, gOfS, hZ0_eq]
      · by_cases h1 : u = w3Sub 1
        · subst h1
          simp [show s1Collapse4 (w3Sub 1) = w3Sub 1 by decide,
            show w3Sub 1 ≠ w3Sub 0 by decide, show w3Sub 1 ≠ w3Sub 2 by decide,
            show w3Sub 1 ≠ w3Sub 3 by decide]
        · by_cases h2 : u = w3Sub 2
          · subst h2
            simp [show s1Collapse4 (w3Sub 2) = w3Sub 2 by decide,
              show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 3 by decide]
          · by_cases h3 : u = w3Sub 3
            · subst h3
              simp [show s1Collapse4 (w3Sub 3) = w3Sub 3 by decide, show w3Sub 3 ≠ w3Sub 0 by decide]
            · have hs_le2 := s1Collapse4_le2_mem_pk u h0 h1 h2 h3
              have hs_ne0 : s1Collapse4 u ≠ w3Sub 0 := fun h ↦ by rw [h] at hs_le2; revert hs_le2; decide
              have hs_ne1 : s1Collapse4 u ≠ w3Sub 1 := fun h ↦ by rw [h] at hs_le2; revert hs_le2; decide
              have hs_ne2 : s1Collapse4 u ≠ w3Sub 2 := fun h ↦ by rw [h] at hs_le2; revert hs_le2; decide
              have hs_ne3 : s1Collapse4 u ≠ w3Sub 3 := fun h ↦ by rw [h] at hs_le2; revert hs_le2; decide
              rw [update_of_ne hs_ne0, update_of_ne hs_ne3, update_of_ne hs_ne2, update_of_ne hs_ne1]
              simp only [gOfS, hs_ne0, hs_ne1, hs_ne2, hs_ne3, ↓reduceIte, s1Collapse4_idem_pk]
              exact (ha_slot (s1Collapse4 u) (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hs_le2, s1Collapse4_idem_pk u⟩)).symm
    exact ⟨by rw [hprof_eq]; exact hGA a ha_GA (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3)),
      by rw [hprof_eq]; exact hGB a ha_GB (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3))⟩
  have hcoll_up (a : InitialData 4 K) (k : Fin 5) :
      collapseUpperProf Q φ a k = upperProf Q (a ∘ φ) k := by
    funext u; unfold upperProf collapseUpperProf
    split_ifs <;> rfl
  -- Step 3: Cross-consistency `(0, r)` + `(A(Ψ_r), B(Ψ_r)) ≢ (0, 0)` ⇒ full cleared identity on `Ψ₀`!
  have hfull_U0 : rename emb3 S_κ * clearedCollapseUpper Q φ 0 (topBSub Q) +
      rename emb3 P_κ * clearedCollapseUpper Q φ 0 (topASub Q) = 0 := by
    classical
    let H_nz : MvPolynomial (InitialVertex 4) K :=
      if clearedCollapseUpper Q φ r (topASub Q) ≠ 0 then clearedCollapseUpper Q φ r (topASub Q)
      else clearedCollapseUpper Q φ r (topBSub Q)
    have hH_nz : H_nz ≠ 0 := by
      dsimp only [H_nz]
      split_ifs with h
      · exact h
      · exact hΨr_nz.resolve_left h
    let Gc : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, rename φ (lowerA4 (polyFn Q) m)) * rename embα (allDegAlpha Q) * H_nz
    have hGc_ne : Gc ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) hα_emb_ne) hH_nz
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGc_ne fun a ha ↦ ?_
    have hAm (m : Fin 5) : eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0 := by
      have := Finset.prod_ne_zero_iff.mp
        (left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul, map_mul, map_prod] at ha)))
        m (Finset.mem_univ m)
      rwa [eval_rename] at this
    have hαa : eval (a ∘ embα) (allDegAlpha Q) ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul, map_mul] at ha))
      rwa [eval_rename] at this
    have hHa : eval a H_nz ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at ha)
    have hcross := cross_upperProf hC (a ∘ φ) 0 r hAm
    have hrelr := hΨr_rel a (hAm 0) hαa
    have hΨ0_rel : eval (a ∘ emb3) S_κ * eval (upperProf Q (a ∘ φ) 0) (topBSub Q) +
        eval (a ∘ emb3) P_κ * eval (upperProf Q (a ∘ φ) 0) (topASub Q) = 0 := by
      dsimp only [H_nz] at hHa
      by_cases hAr : clearedCollapseUpper Q φ r (topASub Q) ≠ 0
      · rw [ite_eq_left hAr, eval_clearedCollapseUpper_erase (P := Q) φ r (topASub Q)
          (degreeOf_topASub_le_one hMA) a (fun m _ ↦ hAm m), hcoll_up] at hHa
        have hAr_ev : eval (upperProf Q (a ∘ φ) r) (topASub Q) ≠ 0 := right_ne_zero_of_mul hHa
        have hmul : eval (upperProf Q (a ∘ φ) r) (topASub Q) *
            (eval (a ∘ emb3) S_κ * eval (upperProf Q (a ∘ φ) 0) (topBSub Q) +
              eval (a ∘ emb3) P_κ * eval (upperProf Q (a ∘ φ) 0) (topASub Q)) = 0 := by
          linear_combination
            eval (a ∘ emb3) S_κ * hcross + eval (upperProf Q (a ∘ φ) 0) (topASub Q) * hrelr
        exact (mul_eq_zero.mp hmul).resolve_left hAr_ev
      · rw [ite_eq_right hAr, eval_clearedCollapseUpper_erase (P := Q) φ r (topBSub Q)
          (degreeOf_topBSub_le_one hMA) a (fun m _ ↦ hAm m), hcoll_up] at hHa
        have hBr_ev : eval (upperProf Q (a ∘ φ) r) (topBSub Q) ≠ 0 := right_ne_zero_of_mul hHa
        have hmul : eval (upperProf Q (a ∘ φ) r) (topBSub Q) *
            (eval (a ∘ emb3) S_κ * eval (upperProf Q (a ∘ φ) 0) (topBSub Q) +
              eval (a ∘ emb3) P_κ * eval (upperProf Q (a ∘ φ) 0) (topASub Q)) = 0 := by
          linear_combination
            -eval (a ∘ emb3) P_κ * hcross + eval (upperProf Q (a ∘ φ) 0) (topBSub Q) * hrelr
        exact (mul_eq_zero.mp hmul).resolve_left hBr_ev
    rw [map_add, map_mul, map_mul, eval_rename, eval_rename,
      eval_clearedCollapseUpper_erase (P := Q) φ 0 (topBSub Q) (degreeOf_topBSub_le_one hMA) a
        (fun m _ ↦ hAm m),
      eval_clearedCollapseUpper_erase (P := Q) φ 0 (topASub Q) (degreeOf_topASub_le_one hMA) a
        (fun m _ ↦ hAm m), hcoll_up]
    linear_combination (∏ m ∈ Finset.univ.erase (0 : Fin 5), eval (a ∘ φ) (lowerA4 (polyFn Q) m)) * hΨ0_rel
  -- Step 4: Peel `e_free` from slot `u_free = upSlot 0 r` of `Ψ₀` using `mobius_root_kill` + `hWy0_s1`!
  have hpeeled_pd_ez :
      rename emb3 S_κ * clearedU0Skip Q φ r (pderiv u_free (topBSub Q)) +
        rename emb3 P_κ * clearedU0Skip Q φ r (pderiv u_free (topASub Q)) = 0 ∧
      rename emb3 S_κ * clearedU0Skip Q φ r (evalZeroVar u_free (topBSub Q)) +
        rename emb3 P_κ * clearedU0Skip Q φ r (evalZeroVar u_free (topASub Q)) = 0 := by
    have hWr_ne : rename (φ ∘ lowerInitSub r) (wronskianSub Q (w3Sub 0)) ≠ 0 :=
      lower_rename_ne_zero_of_fac (hφ_facS r hr0) (hφ_injS r hr0) hWy0_s1
    let Gp : MvPolynomial (InitialVertex 4) K :=
      (∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase r, rename φ (lowerA4 (polyFn Q) m)) *
      rename φ (lowerA4 (polyFn Q) r) *
      rename (φ ∘ lowerInitSub r) (wronskianSub Q (w3Sub 0))
    have hGp_ne : Gp ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (hA_ne r)) hWr_ne
    have hdeg_pdA (v : NonTop4) : (pderiv u_free (topASub Q)).degreeOf v ≤ 1 :=
      (degreeOf_pderiv_le' u_free v _).trans (degreeOf_topASub_le_one hMA v)
    have hdeg_pdB (v : NonTop4) : (pderiv u_free (topBSub Q)).degreeOf v ≤ 1 :=
      (degreeOf_pderiv_le' u_free v _).trans (degreeOf_topBSub_le_one hMA v)
    have hdeg_ezA (v : NonTop4) : (evalZeroVar u_free (topASub Q)).degreeOf v ≤ 1 :=
      (degreeOf_evalZeroVar_le u_free v _).trans (degreeOf_topASub_le_one hMA v)
    have hdeg_ezB (v : NonTop4) : (evalZeroVar u_free (topBSub Q)).degreeOf v ≤ 1 :=
      (degreeOf_evalZeroVar_le u_free v _).trans (degreeOf_topBSub_le_one hMA v)
    have hnot_pdA : upSlot 0 r ∉ (pderiv u_free (topASub Q)).vars := by
      rw [hu_free_eq]; exact notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA u_free)
    have hnot_pdB : upSlot 0 r ∉ (pderiv u_free (topBSub Q)).vars := by
      rw [hu_free_eq]; exact notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA u_free)
    have hnot_ezA : upSlot 0 r ∉ (evalZeroVar u_free (topASub Q)).vars := by
      rw [hu_free_eq]; exact notMem_vars_evalZeroVar u_free _
    have hnot_ezB : upSlot 0 r ∉ (evalZeroVar u_free (topBSub Q)).vars := by
      rw [hu_free_eq]; exact notMem_vars_evalZeroVar u_free _
    have hpoint (a : InitialData 4 K) (ha : eval a Gp ≠ 0) :
        eval (a ∘ emb3) S_κ * eval (upperProf Q (a ∘ φ) 0) (pderiv u_free (topBSub Q)) +
          eval (a ∘ emb3) P_κ * eval (upperProf Q (a ∘ φ) 0) (pderiv u_free (topASub Q)) = 0 ∧
        eval (a ∘ emb3) S_κ * eval (upperProf Q (a ∘ φ) 0) (evalZeroVar u_free (topBSub Q)) +
          eval (a ∘ emb3) P_κ * eval (upperProf Q (a ∘ φ) 0) (evalZeroVar u_free (topASub Q)) = 0 := by
      have hAm_other (m : Fin 5) (hm0 : m ≠ 0) (hmr : m ≠ r) : eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0 := by
        have := Finset.prod_ne_zero_iff.mp
          (left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul, map_mul, map_prod] at ha)))
          m (Finset.mem_erase.mpr ⟨hmr, Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩⟩)
        rwa [eval_rename] at this
      have hAr_a : eval (a ∘ φ) (lowerA4 (polyFn Q) r) ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul, map_mul] at ha))
        rwa [eval_rename] at this
      have hWr_a : eval (a ∘ φ ∘ lowerInitSub r) (wronskianSub Q (w3Sub 0)) ≠ 0 := by
        have := right_ne_zero_of_mul (by rwa [map_mul] at ha)
        rwa [eval_rename] at this
      -- Form the degree-≤ 1 polynomial `P_lin(z) = c₀ + c₁ * z` in `z`:
      let c₀ : K :=
        eval (a ∘ emb3) S_κ * eval (upperProf Q (a ∘ φ) 0) (evalZeroVar u_free (topBSub Q)) +
        eval (a ∘ emb3) P_κ * eval (upperProf Q (a ∘ φ) 0) (evalZeroVar u_free (topASub Q))
      let c₁ : K :=
        eval (a ∘ emb3) S_κ * eval (upperProf Q (a ∘ φ) 0) (pderiv u_free (topBSub Q)) +
        eval (a ∘ emb3) P_κ * eval (upperProf Q (a ∘ φ) 0) (pderiv u_free (topASub Q))
      let P_lin : Polynomial K := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X
      have hP_lin0 : P_lin = 0 := by
        by_contra hPne
        let g_r := a ∘ φ ∘ lowerInitSub r
        have hAr_lin := lowerZ_update_mobius hMA hφ_efree_Lr a (a e_free)
        have hupd_self : update a e_free (a e_free) = a := update_eq_self e_free a
        have ha_nz : eval g_r (evalZeroVar (w3Sub 0) (topASub Q)) ≠ 0 ∨
            eval g_r (pderiv (w3Sub 0) (topASub Q)) ≠ 0 := by
          by_contra hboth; push Not at hboth
          have h1 := hAr_lin.1
          rw [hupd_self] at h1
          have hAr_a' : eval g_r (topASub Q) ≠ 0 := by
            rwa [lowerA4_eq_rename_topASub hMA, eval_rename] at hAr_a
          apply hAr_a'; rw [h1, hboth.1, hboth.2]; ring
        have hdet0 := mobius_root_kill hPne
          (b₀ := eval g_r (evalZeroVar (w3Sub 0) (topBSub Q)))
          (b₁ := eval g_r (pderiv (w3Sub 0) (topBSub Q)))
          ha_nz fun t hdt ↦ by
          obtain ⟨hmA, hmB⟩ := lowerZ_update_mobius hMA hφ_efree_Lr a t
          have hAt_r : eval (update a e_free t ∘ φ) (lowerA4 (polyFn Q) r) ≠ 0 := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename]
            change eval (update a e_free t ∘ φ ∘ lowerInitSub r) (topASub Q) ≠ 0
            rw [hmA]; intro h0; exact hdt (by linear_combination h0)
          have hAt_m (m : Fin 5) (hm0 : m ≠ 0) :
              eval (update a e_free t ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0 := by
            by_cases hmr : m = r
            · subst hmr; exact hAt_r
            · have hcomp : update a e_free t ∘ φ ∘ lowerInitSub m = a ∘ φ ∘ lowerInitSub m := by
                funext u; exact update_of_ne (hφ_efree_other m hm0 hmr u) t a
              rw [lowerA4_eq_rename_topASub hMA, eval_rename]
              change eval (update a e_free t ∘ φ ∘ lowerInitSub m) (topASub Q) ≠ 0
              rw [hcomp]
              have := hAm_other m hm0 hmr
              rwa [lowerA4_eq_rename_topASub hMA, eval_rename] at this
          have hfull_t := congrArg (MvPolynomial.eval (update a e_free t)) hfull_U0
          rw [map_zero, map_add, map_mul, map_mul, eval_rename, eval_rename,
            eval_clearedCollapseUpper_erase (P := Q) φ 0 (topBSub Q) (degreeOf_topBSub_le_one hMA)
              (update a e_free t) hAt_m,
            eval_clearedCollapseUpper_erase (P := Q) φ 0 (topASub Q) (degreeOf_topASub_le_one hMA)
              (update a e_free t) hAt_m, hcoll_up] at hfull_t
          have hden_t : (∏ m ∈ Finset.univ.erase (0 : Fin 5),
              eval (update a e_free t ∘ φ) (lowerA4 (polyFn Q) m)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun m hm ↦ hAt_m m (Finset.mem_erase.mp hm).1
          have hrel_t : eval (update a e_free t ∘ emb3) S_κ *
                eval (upperProf Q (update a e_free t ∘ φ) 0) (topBSub Q) +
              eval (update a e_free t ∘ emb3) P_κ *
                eval (upperProf Q (update a e_free t ∘ φ) 0) (topASub Q) = 0 := by
            have hfac : (∏ m ∈ Finset.univ.erase (0 : Fin 5),
                eval (update a e_free t ∘ φ) (lowerA4 (polyFn Q) m)) *
                (eval (update a e_free t ∘ emb3) S_κ *
                  eval (upperProf Q (update a e_free t ∘ φ) 0) (topBSub Q) +
                eval (update a e_free t ∘ emb3) P_κ *
                  eval (upperProf Q (update a e_free t ∘ φ) 0) (topASub Q)) = 0 := by
              linear_combination hfull_t
            exact (mul_eq_zero.mp hfac).resolve_left hden_t
          have hemb_eq : update a e_free t ∘ emb3 = a ∘ emb3 := by
            funext i; fin_cases i
            · exact update_of_ne hdist_verts.2.2.2.2.1.symm t a
            · exact update_of_ne hdist_verts.2.2.2.2.2.1.symm t a
            · exact update_of_ne hdist_verts.2.2.2.2.2.2.symm t a
          have hup_eq : upperProf Q (update a e_free t ∘ φ) 0 =
              update (upperProf Q (a ∘ φ) 0) u_free
                (-(eval g_r (evalZeroVar (w3Sub 0) (topBSub Q)) +
                    t * eval g_r (pderiv (w3Sub 0) (topBSub Q))) /
                  (eval g_r (evalZeroVar (w3Sub 0) (topASub Q)) +
                    t * eval g_r (pderiv (w3Sub 0) (topASub Q)))) := by
            funext u
            by_cases hu : u = u_free
            · subst hu; rw [update_self, ← hu_free_eq]
              unfold upperProf collapseUpperProf
              simp only [weight_upSlot_not_lt_pk 0 r hr0, ↓reduceDIte, missCoord_upSlot_eq_pk 0 r hr0,
                Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename]
              change -eval (update a e_free t ∘ φ ∘ lowerInitSub r) (topBSub Q) /
                eval (update a e_free t ∘ φ ∘ lowerInitSub r) (topASub Q) = _
              rw [hmA, hmB]
            · rw [update_of_ne hu]
              unfold upperProf collapseUpperProf
              by_cases hlt : Cube.weight (Fin.insertNth 0 true u.1) < 4
              · simp only [hlt, ↓reduceDIte, Function.comp_apply]
                exact update_of_ne (hφ_efree_U0 u hlt) t a
              · simp only [hlt, ↓reduceDIte, Function.comp_id,
                  lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename]
                have hm0 : missCoord (Fin.insertNth 0 true u.1) ≠ 0 := missCoord_ne_of_not_lt_pk 0 u hlt
                have hmr : missCoord (Fin.insertNth 0 true u.1) ≠ r := fun h ↦ hu <| by
                  rw [← hu_free_eq, eq_upSlot_of_not_lt_pk 0 u hlt, h]
                have hcomp : update a e_free t ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1)) =
                    a ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1)) := by
                  funext v; exact update_of_ne (hφ_efree_other _ hm0 hmr v) t a
                change -eval (update a e_free t ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1))) (topBSub Q) /
                    eval (update a e_free t ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1))) (topASub Q) =
                  -eval (a ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1))) (topBSub Q) /
                    eval (a ∘ φ ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1))) (topASub Q)
                rw [hcomp]
          rw [hemb_eq, hup_eq, eval_update_linear (degreeOf_topBSub_le_one hMA u_free),
            eval_update_linear (degreeOf_topASub_le_one hMA u_free)] at hrel_t
          simp only [P_lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, c₀, c₁]
          linear_combination hrel_t
        have hW_eq : eval g_r (wronskianSub Q (w3Sub 0)) =
            eval g_r (pderiv (w3Sub 0) (topASub Q)) * eval g_r (evalZeroVar (w3Sub 0) (topBSub Q)) -
            eval g_r (evalZeroVar (w3Sub 0) (topASub Q)) * eval g_r (pderiv (w3Sub 0) (topBSub Q)) := by
          unfold wronskianSub
          have hlinA := congrArg (MvPolynomial.eval g_r) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)))
          have hlinB := congrArg (MvPolynomial.eval g_r) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0)))
          simp only [map_sub, map_add, map_mul, eval_X] at hlinA hlinB ⊢
          linear_combination eval g_r (pderiv (w3Sub 0) (topASub Q)) * hlinB -
            eval g_r (pderiv (w3Sub 0) (topBSub Q)) * hlinA
        exact hWr_a (by rw [hW_eq]; exact hdet0)
      have hc0 := congrArg (fun f : Polynomial K ↦ f.coeff 0) hP_lin0
      have hc1 := congrArg (fun f : Polynomial K ↦ f.coeff 1) hP_lin0
      simp only [P_lin, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_zero, Polynomial.coeff_C_succ, zero_add, add_zero,
        show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hc0 hc1
      exact ⟨hc1, hc0⟩
    refine ⟨?_, ?_⟩
    · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGp_ne fun a ha ↦ ?_
      have hAm_other (m : Fin 5) (hm0 : m ≠ 0) (hmr : m ≠ r) : eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0 := by
        have := Finset.prod_ne_zero_iff.mp
          (left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul, map_mul, map_prod] at ha)))
          m (Finset.mem_erase.mpr ⟨hmr, Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩⟩)
        rwa [eval_rename] at this
      rw [map_add, map_mul, map_mul, eval_rename, eval_rename,
        eval_clearedU0Skip hMA φ hr0 hdeg_pdB hnot_pdB a hAm_other,
        eval_clearedU0Skip hMA φ hr0 hdeg_pdA hnot_pdA a hAm_other]
      linear_combination (∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase r,
        eval (a ∘ φ) (lowerA4 (polyFn Q) m)) * (hpoint a ha).1
    · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGp_ne fun a ha ↦ ?_
      have hAm_other (m : Fin 5) (hm0 : m ≠ 0) (hmr : m ≠ r) : eval (a ∘ φ) (lowerA4 (polyFn Q) m) ≠ 0 := by
        have := Finset.prod_ne_zero_iff.mp
          (left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [map_mul, map_mul, map_prod] at ha)))
          m (Finset.mem_erase.mpr ⟨hmr, Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩⟩)
        rwa [eval_rename] at this
      rw [map_add, map_mul, map_mul, eval_rename, eval_rename,
        eval_clearedU0Skip hMA φ hr0 hdeg_ezB hnot_ezB a hAm_other,
        eval_clearedU0Skip hMA φ hr0 hdeg_ezA hnot_ezA a hAm_other]
      linear_combination (∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase r,
        eval (a ∘ φ) (lowerA4 (polyFn Q) m)) * (hpoint a ha).2
  refine ⟨hfull_U0, fun a hAm z ↦ ?_⟩
  have hden : (∏ m ∈ (Finset.univ.erase (0 : Fin 5)).erase r, eval (a ∘ φ) (lowerA4 (polyFn Q) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦
      hAm m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Finset.mem_erase.mp hm).1
  have hdeg_pdA (v : NonTop4) : (pderiv u_free (topASub Q)).degreeOf v ≤ 1 :=
    (degreeOf_pderiv_le' u_free v _).trans (degreeOf_topASub_le_one hMA v)
  have hdeg_pdB (v : NonTop4) : (pderiv u_free (topBSub Q)).degreeOf v ≤ 1 :=
    (degreeOf_pderiv_le' u_free v _).trans (degreeOf_topBSub_le_one hMA v)
  have hdeg_ezA (v : NonTop4) : (evalZeroVar u_free (topASub Q)).degreeOf v ≤ 1 :=
    (degreeOf_evalZeroVar_le u_free v _).trans (degreeOf_topASub_le_one hMA v)
  have hdeg_ezB (v : NonTop4) : (evalZeroVar u_free (topBSub Q)).degreeOf v ≤ 1 :=
    (degreeOf_evalZeroVar_le u_free v _).trans (degreeOf_topBSub_le_one hMA v)
  have hnot_pdA : upSlot 0 r ∉ (pderiv u_free (topASub Q)).vars := by
    rw [hu_free_eq]; exact notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA u_free)
  have hnot_pdB : upSlot 0 r ∉ (pderiv u_free (topBSub Q)).vars := by
    rw [hu_free_eq]; exact notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA u_free)
  have hnot_ezA : upSlot 0 r ∉ (evalZeroVar u_free (topASub Q)).vars := by
    rw [hu_free_eq]; exact notMem_vars_evalZeroVar u_free _
  have hnot_ezB : upSlot 0 r ∉ (evalZeroVar u_free (topBSub Q)).vars := by
    rw [hu_free_eq]; exact notMem_vars_evalZeroVar u_free _
  have hpd_ev := congrArg (MvPolynomial.eval a) hpeeled_pd_ez.1
  have hez_ev := congrArg (MvPolynomial.eval a) hpeeled_pd_ez.2
  rw [map_zero, map_add, map_mul, map_mul, eval_rename, eval_rename,
    eval_clearedU0Skip hMA φ hr0 hdeg_pdB hnot_pdB a hAm,
    eval_clearedU0Skip hMA φ hr0 hdeg_pdA hnot_pdA a hAm] at hpd_ev
  rw [map_zero, map_add, map_mul, map_mul, eval_rename, eval_rename,
    eval_clearedU0Skip hMA φ hr0 hdeg_ezB hnot_ezB a hAm,
    eval_clearedU0Skip hMA φ hr0 hdeg_ezA hnot_ezA a hAm] at hez_ev
  have hpd0 : eval (a ∘ emb3) S_κ * eval (upperProf Q (a ∘ φ) 0) (pderiv u_free (topBSub Q)) +
      eval (a ∘ emb3) P_κ * eval (upperProf Q (a ∘ φ) 0) (pderiv u_free (topASub Q)) = 0 :=
    (mul_eq_zero.mp (by linear_combination hpd_ev)).resolve_left hden
  have hez0 : eval (a ∘ emb3) S_κ * eval (upperProf Q (a ∘ φ) 0) (evalZeroVar u_free (topBSub Q)) +
      eval (a ∘ emb3) P_κ * eval (upperProf Q (a ∘ φ) 0) (evalZeroVar u_free (topASub Q)) = 0 :=
    (mul_eq_zero.mp (by linear_combination hez_ev)).resolve_left hden
  rw [eval_update_linear (degreeOf_topBSub_le_one hMA u_free),
    eval_update_linear (degreeOf_topASub_le_one hMA u_free)]
  linear_combination hez0 + z * hpd0

private theorem d0a01_upSlot_inc :
    upSlot 0 1 = w3Sub 0 ∧ upSlot 1 0 = w3Sub 0 ∧ upSlot 1 2 = w3Sub 1 ∧
    upSlot 1 3 = w3Sub 2 ∧ upSlot 1 4 = w3Sub 3 := by decide

private theorem d0a04_upSlot_inc :
    upSlot 0 4 = w3Sub 3 ∧ upSlot 4 0 = w3Sub 0 ∧ upSlot 4 1 = w3Sub 1 ∧
    upSlot 4 2 = w3Sub 2 ∧ upSlot 4 3 = w3Sub 3 := by decide

private theorem d0a01_dist_verts :
    edgeY5 0 2 (by decide) ≠ emptyInit ∧ edgeY5 0 2 (by decide) ≠ w1Init 1 ∧
    edgeY5 0 2 (by decide) ≠ w2Init 1 2 (by decide) ∧ edgeY5 0 1 (by decide) ≠ emptyInit ∧
    edgeY5 0 1 (by decide) ≠ w1Init 1 ∧ edgeY5 0 1 (by decide) ≠ w2Init 1 2 (by decide) ∧
    edgeY5 0 1 (by decide) ≠ edgeY5 0 2 (by decide) := by decide

private theorem d0a04_dist_verts :
    edgeY5 0 1 (by decide) ≠ emptyInit ∧ edgeY5 0 1 (by decide) ≠ w1Init 1 ∧
    edgeY5 0 1 (by decide) ≠ w2Init 1 2 (by decide) ∧ edgeY5 0 4 (by decide) ≠ emptyInit ∧
    edgeY5 0 4 (by decide) ≠ w1Init 1 ∧ edgeY5 0 4 (by decide) ≠ w2Init 1 2 (by decide) ∧
    edgeY5 0 4 (by decide) ≠ edgeY5 0 1 (by decide) := by decide

omit [Field K] in
private theorem d0a01_L0_axis_eq (a : InitialData 4 K) :
    a ∘ d0a01Collapse5 ∘ lowerInitSub 0 =
      update (wLowNonTop (a emptyInit) (a (w1Init 1)) (a (w2Init 1 2 (by decide)))
        (a (edgeY5 0 2 (by decide)))) (w3Sub 0) (a (edgeY5 0 1 (by decide))) := by
  funext u; dsimp only [Function.comp_apply]
  have hcases := (show ∀ v : NonTop4,
    (v = w3Sub 0 ∧ d0a01Collapse5 (lowerInitSub 0 v) = edgeY5 0 1 (by decide)) ∨
    (v ≠ w3Sub 0 ∧
      ((Cube.weight v.1 = 0 ∧ d0a01Collapse5 (lowerInitSub 0 v) = emptyInit) ∨
       (Cube.weight v.1 = 1 ∧ d0a01Collapse5 (lowerInitSub 0 v) = w1Init 1) ∨
       (Cube.weight v.1 = 2 ∧ d0a01Collapse5 (lowerInitSub 0 v) = w2Init 1 2 (by decide)) ∨
       (Cube.weight v.1 = 3 ∧ d0a01Collapse5 (lowerInitSub 0 v) = edgeY5 0 2 (by decide)))) by decide) u
  rcases hcases with ⟨rfl, heq⟩ | ⟨hne, hwt⟩
  · rw [heq, update_self]
  · rw [update_of_ne hne]
    rcases hwt with ⟨h0, heq⟩ | ⟨h1, heq⟩ | ⟨h2, heq⟩ | ⟨h3, heq⟩
    · simp [heq, wLowNonTop, wLowCollapse, h0]
    · simp [heq, wLowNonTop, wLowCollapse, h1]
    · simp [heq, wLowNonTop, wLowCollapse, h2]
    · simp [heq, wLowNonTop, wLowCollapse, h3]

omit [Field K] in
private theorem d0a04_L0_axis_eq (a : InitialData 4 K) :
    a ∘ d0a04Collapse5 ∘ lowerInitSub 0 =
      update (wLowNonTop (a emptyInit) (a (w1Init 1)) (a (w2Init 1 2 (by decide)))
        (a (edgeY5 0 1 (by decide)))) (w3Sub 3) (a (edgeY5 0 4 (by decide))) := by
  funext u; dsimp only [Function.comp_apply]
  have hcases := (show ∀ v : NonTop4,
    (v = w3Sub 3 ∧ d0a04Collapse5 (lowerInitSub 0 v) = edgeY5 0 4 (by decide)) ∨
    (v ≠ w3Sub 3 ∧
      ((Cube.weight v.1 = 0 ∧ d0a04Collapse5 (lowerInitSub 0 v) = emptyInit) ∨
       (Cube.weight v.1 = 1 ∧ d0a04Collapse5 (lowerInitSub 0 v) = w1Init 1) ∨
       (Cube.weight v.1 = 2 ∧ d0a04Collapse5 (lowerInitSub 0 v) = w2Init 1 2 (by decide)) ∨
       (Cube.weight v.1 = 3 ∧ d0a04Collapse5 (lowerInitSub 0 v) = edgeY5 0 1 (by decide)))) by decide) u
  rcases hcases with ⟨rfl, heq⟩ | ⟨hne, hwt⟩
  · rw [heq, update_self]
  · rw [update_of_ne hne]
    rcases hwt with ⟨h0, heq⟩ | ⟨h1, heq⟩ | ⟨h2, heq⟩ | ⟨h3, heq⟩
    · simp [heq, wLowNonTop, wLowCollapse, h0]
    · simp [heq, wLowNonTop, wLowCollapse, h1]
    · simp [heq, wLowNonTop, wLowCollapse, h2]
    · simp [heq, wLowNonTop, wLowCollapse, h3]

private theorem d0a01_not2_Lk1 : ∀ u : NonTop4, d0a01Collapse5 (lowerInitSub 2 u) ≠ edgeY5 1 3 (by decide) := by decide
private theorem d0a01_not3_Lk1 : ∀ u : NonTop4, d0a01Collapse5 (lowerInitSub 2 u) ≠ edgeY5 1 4 (by decide) := by decide
private theorem d0a01_not3_Lk2 : ∀ u : NonTop4, d0a01Collapse5 (lowerInitSub 3 u) ≠ edgeY5 1 4 (by decide) := by decide
private theorem d0a04_not2_Lk1 : ∀ u : NonTop4, d0a04Collapse5 (lowerInitSub 1 u) ≠ edgeY5 2 4 (by decide) := by decide
private theorem d0a04_not3_Lk1 : ∀ u : NonTop4, d0a04Collapse5 (lowerInitSub 1 u) ≠ edgeY5 3 4 (by decide) := by decide
private theorem d0a04_not3_Lk2 : ∀ u : NonTop4, d0a04Collapse5 (lowerInitSub 2 u) ≠ edgeY5 3 4 (by decide) := by decide

/-- **Specialization `S₁` (Steps 1–2):** Under `ConstG0 Q S_κ P_κ`, for EVERY `x : Fin 8 → K`
(`x = ![x₀, x₁, x₂, x₃, b, s, v, w]`) with `eval (x ∘ s1LowerMap) (topASub Q) ≠ 0`, setting
`z** = -B(x ∘ s1LowerMap) / A(x ∘ s1LowerMap)` gives
`S_κ(x₁, x₂, x₃) * B(Y|_{S₁}; z**, z**, z**, z**) + P_κ(x₁, x₂, x₃) * A(Y|_{S₁}; z**, z**, z**, z**) = 0`. -/
private theorem s1Spec_eval_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    {d S₃ P₃ S_κ P_κ : MvPolynomial (Fin 3) K}
    (hS3_ne : S₃ ≠ 0) (hα_eq : allDegAlpha Q = d * S₃) (hβ_eq : allDegBeta Q = -(d * P₃))
    (hS0 : (0 : Fin 3) ∉ S₃.vars) (hP0 : (0 : Fin 3) ∉ P₃.vars)
    (hg0 : clearedGradX Q (lagW3 0) = 0)
    (hG0 : ConstG0 Q S_κ P_κ)
    (hWy0_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    (hWy1_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 1)) ≠ 0)
    (x : Fin 8 → K) (hA_L : eval (x ∘ s1LowerMap) (topASub Q) ≠ 0) :
    let z : K := -eval (x ∘ s1LowerMap) (topBSub Q) / eval (x ∘ s1LowerMap) (topASub Q)
    let prof : NonTop4 → K := fun u ↦
      if Cube.weight u.1 ≤ 2 then x (s1UpperDirectMap u) else z
    eval ![x 1, x 2, x 3] S_κ * eval prof (topBSub Q) +
      eval ![x 1, x 2, x 3] P_κ * eval prof (topASub Q) = 0 := by
  have hMA := hC.multiAffine
  have hmain := d0_peeled_linear_rel_on_U0 hC hα hΔ hS3_ne hα_eq hβ_eq hS0 hP0 hG0 hWy0_s1
    1 (by decide) d0a01Collapse5 (edgeY5 0 1 (by decide)) (edgeY5 0 2 (by decide)) (w3Sub 0) 0 hg0
    d0a01_upSlot_inc.1 d0a01_upSlot_inc.2.1 d0a01_dist_verts d0a01_L0_axis_eq
    d0a01_lower_succ_fac collEmb_d0a01_inj d0a01_e01_uniq_L1 d0a01_e01_not_other d0a01_e01_not_up0
    d0a01_up1_le2_fac d0a01_up1_le2_inj d0a01_up1_coll_params
    2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (edgeY5 1 2 (by decide)) (edgeY5 1 3 (by decide)) (edgeY5 1 4 (by decide)) (w3Sub 1) hWy1_s1
    d0a01_e12_uniq d0a01_e13_uniq d0a01_e14_uniq
    (d0a01_e1k_not_up1 2 (by decide) (by decide))
    (d0a01_e1k_not_up1 3 (by decide) (by decide))
    (d0a01_e1k_not_up1 4 (by decide) (by decide))
    (d0a01_e1k_not_lower 2 (by decide) (by decide))
    (fun m hmr _ hm2 ↦ d0a01_e1k_not_lower 3 (by decide) (by decide) m hmr hm2)
    (fun m hmr _ _ hm3 ↦ d0a01_e1k_not_lower 4 (by decide) (by decide) m hmr hm3)
    d0a01_not2_Lk1 d0a01_not3_Lk1 d0a01_not3_Lk2
    d0a01_upSlot_inc.2.2.1 d0a01_upSlot_inc.2.2.2.1 d0a01_upSlot_inc.2.2.2.2
  let a : InitialData 4 K := x ∘ s1SpecMap
  have hcomp : a ∘ d0a01Collapse5 = x ∘ s1SpecMap := by
    funext w; exact congrArg x (s1Spec_comp_d0a01 w)
  have hAm : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval (a ∘ d0a01Collapse5) (lowerA4 (polyFn Q) m) ≠ 0 := by
    intro m hm0 hm1
    have hm234 : m = 2 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp at hm0 hm1 ⊢
    rw [hcomp, lowerA4_eq_rename_topASub hMA, eval_rename]
    have hL : (x ∘ s1SpecMap) ∘ lowerInitSub m = x ∘ s1LowerMap := by
      funext u; exact congrArg x (s1Spec_lower_eq m hm234 u)
    rwa [hL]
  set z : K := -eval (x ∘ s1LowerMap) (topBSub Q) / eval (x ∘ s1LowerMap) (topASub Q)
  have heval := hmain.2 a hAm z
  have hemb : a ∘ (![w1Init 1, w2Init 1 2 (by decide), edgeY5 0 2 (by decide)] : Fin 3 → InitialVertex 4) =
      ![x 1, x 2, x 3] := by
    funext i; fin_cases i
    · exact congrArg x (by decide : s1SpecMap (w1Init 1) = 1)
    · exact congrArg x (by decide : s1SpecMap (w2Init 1 2 (by decide)) = 2)
    · exact congrArg x (by decide : s1SpecMap (edgeY5 0 2 (by decide)) = 3)
  have hprof : update (upperProf Q (a ∘ d0a01Collapse5) 0) (w3Sub 0) z =
      fun u ↦ if Cube.weight u.1 ≤ 2 then x (s1UpperDirectMap u) else z := by
    funext u
    by_cases h0 : u = w3Sub 0
    · subst h0; simp [show ¬ Cube.weight (w3Sub 0).1 ≤ 2 by decide]
    · rw [update_of_ne h0]
      by_cases hle : Cube.weight u.1 ≤ 2
      · have hlt : Cube.weight (Fin.insertNth 0 true u.1) < 4 :=
          (show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 → Cube.weight (Fin.insertNth 0 true v.1) < 4 by decide) u hle
        simp only [hle, ↓reduceIte]
        rw [hcomp]
        unfold upperProf collapseUpperProf
        simp only [hlt, ↓reduceDIte, Function.comp_apply]
        exact congrArg x ((show ∀ v : NonTop4, (h : Cube.weight (Fin.insertNth 0 true v.1) < 4) →
          s1SpecMap ⟨Fin.insertNth 0 true v.1, h⟩ = s1UpperDirectMap v by decide) u hlt)
      · have hge : ¬ Cube.weight (Fin.insertNth 0 true u.1) < 4 :=
          (show ∀ v : NonTop4, ¬ Cube.weight v.1 ≤ 2 → ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 by decide) u hle
        simp only [hle, ↓reduceIte]
        rw [hcomp]
        unfold upperProf collapseUpperProf
        simp only [hge, ↓reduceDIte, Function.comp_id,
          lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename]
        have hm234 : missCoord (Fin.insertNth 0 true u.1) = 2 ∨
            missCoord (Fin.insertNth 0 true u.1) = 3 ∨
            missCoord (Fin.insertNth 0 true u.1) = 4 := by
          have hm0 : missCoord (Fin.insertNth 0 true u.1) ≠ 0 := missCoord_ne_of_not_lt_pk 0 u hge
          have hm1 : missCoord (Fin.insertNth 0 true u.1) ≠ 1 := fun h ↦ h0 <| by
            rw [eq_upSlot_of_not_lt_pk 0 u hge, h]; exact d0a01_upSlot_inc.1
          generalize missCoord (Fin.insertNth 0 true u.1) = m at hm0 hm1
          fin_cases m <;> simp at hm0 hm1 ⊢
        have hL : (x ∘ s1SpecMap) ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1)) = x ∘ s1LowerMap := by
          funext v; exact congrArg x (s1Spec_lower_eq _ hm234 v)
        change -eval ((x ∘ s1SpecMap) ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1))) (topBSub Q) /
          eval ((x ∘ s1SpecMap) ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1))) (topASub Q) = z
        rw [hL]
  rwa [hemb, hprof] at heval

/-- **Specialization `S₂` (Steps 3–4):** Under `ConstG0 Q S_κ P_κ` and `l₃` alive on `Fam₀`,
for EVERY `x : Fin 8 → K` (`x = ![x₀, x₁, x₂, x₃, b, s, v, w]`) with `eval (x ∘ s2LowerMap) (topASub Q) ≠ 0`,
setting `z*** = -B(x ∘ s2LowerMap) / A(x ∘ s2LowerMap)` gives
`S_κ(x₁, x₂, x₃) * B(Y|_{S₂}; z***, z***, z***, z***) + P_κ(x₁, x₂, x₃) * A(Y|_{S₂}; z***, z***, z***, z***) = 0`. -/
private theorem s2Spec_eval_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    {d S₃ P₃ S_κ P_κ : MvPolynomial (Fin 3) K}
    (hS3_ne : S₃ ≠ 0) (hα_eq : allDegAlpha Q = d * S₃) (hβ_eq : allDegBeta Q = -(d * P₃))
    (hS0 : (0 : Fin 3) ∉ S₃.vars) (hP0 : (0 : Fin 3) ∉ P₃.vars)
    (hg3 : clearedGradX Q (lagW3 3) = 0)
    (hG0 : ConstG0 Q S_κ P_κ)
    (hWy0_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0)
    (hWy3_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 3)) ≠ 0)
    (x : Fin 8 → K) (hA_L : eval (x ∘ s2LowerMap) (topASub Q) ≠ 0) :
    let z : K := -eval (x ∘ s2LowerMap) (topBSub Q) / eval (x ∘ s2LowerMap) (topASub Q)
    let prof : NonTop4 → K := fun u ↦
      if Cube.weight u.1 ≤ 2 then x (s2UpperDirectMap u) else z
    eval ![x 1, x 2, x 3] S_κ * eval prof (topBSub Q) +
      eval ![x 1, x 2, x 3] P_κ * eval prof (topASub Q) = 0 := by
  have hMA := hC.multiAffine
  have hmain := d0_peeled_linear_rel_on_U0 hC hα hΔ hS3_ne hα_eq hβ_eq hS0 hP0 hG0 hWy0_s1
    4 (by decide) d0a04Collapse5 (edgeY5 0 4 (by decide)) (edgeY5 0 1 (by decide)) (w3Sub 3) 3 hg3
    d0a04_upSlot_inc.1 d0a04_upSlot_inc.2.1 d0a04_dist_verts d0a04_L0_axis_eq
    d0a04_lower_succ_fac collEmb_d0a04_inj d0a04_e04_uniq_L4 d0a04_e04_not_other d0a04_e04_not_up0
    d0a04_up4_le2_fac d0a04_up4_le2_inj d0a04_up4_coll_params
    1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (edgeY5 1 4 (by decide)) (edgeY5 2 4 (by decide)) (edgeY5 3 4 (by decide)) (w3Sub 3) hWy3_s1
    d0a04_e14_uniq d0a04_e24_uniq d0a04_e34_uniq
    (d0a04_ek4_not_up4 1 (by decide) (by decide))
    (d0a04_ek4_not_up4 2 (by decide) (by decide))
    (d0a04_ek4_not_up4 3 (by decide) (by decide))
    (d0a04_ek4_not_lower 1 (by decide) (by decide))
    (fun m hmr _ hm2 ↦ d0a04_ek4_not_lower 2 (by decide) (by decide) m hmr hm2)
    (fun m hmr _ _ hm3 ↦ d0a04_ek4_not_lower 3 (by decide) (by decide) m hmr hm3)
    d0a04_not2_Lk1 d0a04_not3_Lk1 d0a04_not3_Lk2
    d0a04_upSlot_inc.2.2.1 d0a04_upSlot_inc.2.2.2.1 d0a04_upSlot_inc.2.2.2.2
  let a : InitialData 4 K := x ∘ s2SpecMap
  have hcomp : a ∘ d0a04Collapse5 = x ∘ s2SpecMap := by
    funext w; exact congrArg x (s2Spec_comp_d0a04 w)
  have hAm : ∀ m : Fin 5, m ≠ 0 → m ≠ 4 → eval (a ∘ d0a04Collapse5) (lowerA4 (polyFn Q) m) ≠ 0 := by
    intro m hm0 hm4
    have hm123 : m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp at hm0 hm4 ⊢
    rw [hcomp, lowerA4_eq_rename_topASub hMA, eval_rename]
    have hL : (x ∘ s2SpecMap) ∘ lowerInitSub m = x ∘ s2LowerMap := by
      funext u; exact congrArg x (s2Spec_lower_eq m hm123 u)
    rwa [hL]
  set z : K := -eval (x ∘ s2LowerMap) (topBSub Q) / eval (x ∘ s2LowerMap) (topASub Q)
  have heval := hmain.2 a hAm z
  have hemb : a ∘ (![w1Init 1, w2Init 1 2 (by decide), edgeY5 0 1 (by decide)] : Fin 3 → InitialVertex 4) =
      ![x 1, x 2, x 3] := by
    funext i; fin_cases i
    · exact congrArg x (by decide : s2SpecMap (w1Init 1) = 1)
    · exact congrArg x (by decide : s2SpecMap (w2Init 1 2 (by decide)) = 2)
    · exact congrArg x (by decide : s2SpecMap (edgeY5 0 1 (by decide)) = 3)
  have hprof : update (upperProf Q (a ∘ d0a04Collapse5) 0) (w3Sub 3) z =
      fun u ↦ if Cube.weight u.1 ≤ 2 then x (s2UpperDirectMap u) else z := by
    funext u
    by_cases h3 : u = w3Sub 3
    · subst h3; simp [show ¬ Cube.weight (w3Sub 3).1 ≤ 2 by decide]
    · rw [update_of_ne h3]
      by_cases hle : Cube.weight u.1 ≤ 2
      · have hlt : Cube.weight (Fin.insertNth 0 true u.1) < 4 :=
          (show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 → Cube.weight (Fin.insertNth 0 true v.1) < 4 by decide) u hle
        simp only [hle, ↓reduceIte]
        rw [hcomp]
        unfold upperProf collapseUpperProf
        simp only [hlt, ↓reduceDIte, Function.comp_apply]
        exact congrArg x ((show ∀ v : NonTop4, (h : Cube.weight (Fin.insertNth 0 true v.1) < 4) →
          s2SpecMap ⟨Fin.insertNth 0 true v.1, h⟩ = s2UpperDirectMap v by decide) u hlt)
      · have hge : ¬ Cube.weight (Fin.insertNth 0 true u.1) < 4 :=
          (show ∀ v : NonTop4, ¬ Cube.weight v.1 ≤ 2 → ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 by decide) u hle
        simp only [hle, ↓reduceIte]
        rw [hcomp]
        unfold upperProf collapseUpperProf
        simp only [hge, ↓reduceDIte, Function.comp_id,
          lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename]
        have hm123 : missCoord (Fin.insertNth 0 true u.1) = 1 ∨
            missCoord (Fin.insertNth 0 true u.1) = 2 ∨
            missCoord (Fin.insertNth 0 true u.1) = 3 := by
          have hm0 : missCoord (Fin.insertNth 0 true u.1) ≠ 0 := missCoord_ne_of_not_lt_pk 0 u hge
          have hm4 : missCoord (Fin.insertNth 0 true u.1) ≠ 4 := fun h ↦ h3 <| by
            rw [eq_upSlot_of_not_lt_pk 0 u hge, h]; exact d0a04_upSlot_inc.1
          generalize missCoord (Fin.insertNth 0 true u.1) = m at hm0 hm4
          fin_cases m <;> simp at hm0 hm4 ⊢
        have hL : (x ∘ s2SpecMap) ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1)) = x ∘ s2LowerMap := by
          funext v; exact congrArg x (s2Spec_lower_eq _ hm123 v)
        change -eval ((x ∘ s2SpecMap) ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1))) (topBSub Q) /
          eval ((x ∘ s2SpecMap) ∘ lowerInitSub (missCoord (Fin.insertNth 0 true u.1))) (topASub Q) = z
        rw [hL]
  rwa [hemb, hprof] at heval

private theorem topProfCollapse_comp_s1_pk : ∀ u : NonTop4,
    topProfCollapse (s1Collapse4 u) = topProfCollapse u := by decide

private theorem topProfCollapse_uniq_y0_pk : ∀ u : NonTop4,
    topProfCollapse u = topProfCollapse (w3Sub 0) ↔ u = w3Sub 0 := by decide

private theorem topProfCollapse_fix_y0_pk : topProfCollapse (w3Sub 0) = w3Sub 0 := by decide

private theorem topProf_emb_inj_pk :
    Injective (![bSub, w1Sub 0, w2Sub 0 1 (by decide)] : Fin 3 → NonTop4) := by decide

/-- Lift a univariate polynomial `p : Polynomial K` to variable `2 : Fin 3` (`w`). -/
def liftVar2 (p : Polynomial K) : MvPolynomial (Fin 3) K :=
  Polynomial.aeval (X (2 : Fin 3)) p

private theorem eval_liftVar2 (p : Polynomial K) (x : Fin 3 → K) :
    eval x (liftVar2 p) = p.eval (x 2) := by
  unfold liftVar2
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow, eval_C, eval_X,
      Polynomial.eval_monomial]

private theorem eval_poly_aeval_X {σ : Type*} (i : σ) (p : Polynomial K) (x : σ → K) :
    eval x (Polynomial.aeval (X i) p) = p.eval (x i) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow, eval_C, eval_X,
      Polynomial.eval_monomial]

private theorem liftVar2_ne_zero_iff {p : Polynomial K} : liftVar2 p ≠ 0 ↔ p ≠ 0 := by
  constructor
  · intro h hp; apply h; rw [hp, liftVar2, map_zero]
  · intro hp h0; apply hp
    have hcoeff (n : ℕ) : p.coeff n = 0 := by
      have := congrArg (fun r : MvPolynomial (Fin 3) K ↦ r.coeff (Finsupp.single (2 : Fin 3) n)) h0
      rw [AddMonoidAlgebra.coeff_zero] at this
      have hc : ∀ q : Polynomial K,
          (liftVar2 q).coeff (Finsupp.single (2 : Fin 3) n) = q.coeff n := fun q ↦ by
        unfold liftVar2
        induction q using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, ha, hb]
        | monomial k c =>
          rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
          by_cases hkn : k = n
          · subst hkn; simp
          · have hne : Finsupp.single (2 : Fin 3) k ≠ Finsupp.single (2 : Fin 3) n := fun h ↦
              hkn (by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h)
            simp [hkn, hne]
      rwa [hc p] at this
    ext n; exact hcoeff n

/-- **Step 5 Unified Multiaffine Finish against Theorem TP0:**
For ANY `(S_k, P_k) : Polynomial K × Polynomial K` with `ConstG0 Q (liftVar2 S_k) (liftVar2 P_k)`
satisfying the non-degeneracy condition `P_k(x₂) S₃(0, x₂, z) - S_k(x₂) P₃(0, x₂, z) ≢ 0`,
vanishing of `W_{l₀}|_{TP}` on BOTH diagonals `(w, v, v)` and `(w, w, v)` forces
`rename topProfCollapse (wronskianSub Q (w3Sub 0)) = 0`, contradicting **Theorem TP0**! -/
private theorem false_of_tp_wvv_and_wwv_of_constKw [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hg1 : clearedGradX Q (lagW3 1) ≠ 0)
    {d S₃ P₃ : MvPolynomial (Fin 3) K} (_hd_ne : d ≠ 0) (hS3_ne : S₃ ≠ 0)
    (hα_eq : allDegAlpha Q = d * S₃) (hβ_eq : allDegBeta Q = -(d * P₃))
    (hS0 : (0 : Fin 3) ∉ S₃.vars) (hP0 : (0 : Fin 3) ∉ P₃.vars)
    {S_k P_k : Polynomial K} (hG0 : ConstG0 Q (liftVar2 S_k) (liftVar2 P_k))
    (hnondeg : ∃ x₂ z : K, P_k.eval x₂ * eval ![0, x₂, z] S₃ - S_k.eval x₂ * eval ![0, x₂, z] P₃ ≠ 0)
    (hW_wvv : ∀ x₀ x₁ x₂ l₀ w v : K,
      eval (fun u : NonTop4 ↦
        if Cube.weight u.1 = 0 then x₀
        else if Cube.weight u.1 = 1 then x₁
        else if Cube.weight u.1 = 2 then x₂
        else (![l₀, w, v, v] : Fin 4 → K) (GlobalO1LevelIdeal.lagW3Idx u.1))
        (wronskianSub Q (w3Sub 0)) = 0)
    (hW_wwv : ∀ x₀ x₁ x₂ l₀ w v : K,
      eval (fun u : NonTop4 ↦
        if Cube.weight u.1 = 0 then x₀
        else if Cube.weight u.1 = 1 then x₁
        else if Cube.weight u.1 = 2 then x₂
        else (![l₀, w, w, v] : Fin 4 → K) (GlobalO1LevelIdeal.lagW3Idx u.1))
        (wronskianSub Q (w3Sub 0)) = 0) :
    False := by
  have hMA := hC.multiAffine
  have hTP0 : rename topProfCollapse (wronskianSub Q (w3Sub 0)) ≠ 0 :=
    tpAlive_y0_of_allDeg_clearedGradX hC hα hΔ hg1
  have hS3_indep0 (a b c : K) : eval ![a, b, c] S₃ = eval ![0, b, c] S₃ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hS0
      · rfl
      · rfl
  have hP3_indep0 (a b c : K) : eval ![a, b, c] P₃ = eval ![0, b, c] P₃ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hP0
      · rfl
      · rfl
  -- Helper: top profile map `tpMap x₀ x₁ x₂ l₀ l₁ l₂ l₃`
  let tpMap (x₀ x₁ x₂ l₀ l₁ l₂ l₃ : K) : NonTop4 → K := fun u ↦
    if Cube.weight u.1 = 0 then x₀
    else if Cube.weight u.1 = 1 then x₁
    else if Cube.weight u.1 = 2 then x₂
    else (![l₀, l₁, l₂, l₃] : Fin 4 → K) (GlobalO1LevelIdeal.lagW3Idx u.1)
  have htp_eq_comp (g : NonTop4 → K) :
      g ∘ topProfCollapse = tpMap (g bSub) (g (w1Sub 0)) (g (w2Sub 0 1 (by decide)))
        (g (w3Sub 0)) (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3)) := by
    funext u; dsimp only [Function.comp_apply, tpMap, topProfCollapse]
    have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
    by_cases h0 : Cube.weight u.1 = 0
    · have hu : u = bSub := (show ∀ w : NonTop4, Cube.weight w.1 = 0 → w = bSub by decide) u h0
      subst hu; simp [h0]
    · by_cases h1 : Cube.weight u.1 = 1
      · simp [h1]
      · by_cases h2 : Cube.weight u.1 = 2
        · simp [h2]
        · have h3 : Cube.weight u.1 = 3 := by omega
          have hcases := (show ∀ w : NonTop4, Cube.weight w.1 = 3 →
            w = w3Sub 0 ∨ w = w3Sub 1 ∨ w = w3Sub 2 ∨ w = w3Sub 3 by decide) u h3
          rcases hcases with rfl | rfl | rfl | rfl
          · simp [show Cube.weight (w3Sub 0).1 = 3 by decide,
              show GlobalO1LevelIdeal.lagW3Idx (w3Sub 0).1 = 0 by decide]
          · simp [show Cube.weight (w3Sub 1).1 = 3 by decide,
              show GlobalO1LevelIdeal.lagW3Idx (w3Sub 1).1 = 1 by decide]
          · simp [show Cube.weight (w3Sub 2).1 = 3 by decide,
              show GlobalO1LevelIdeal.lagW3Idx (w3Sub 2).1 = 2 by decide]
          · simp [show Cube.weight (w3Sub 3).1 = 3 by decide,
              show GlobalO1LevelIdeal.lagW3Idx (w3Sub 3).1 = 3 by decide]
  have htp_diag (x₀ x₁ x₂ z : K) : tpMap x₀ x₁ x₂ z z z z = wLowNonTop x₀ x₁ x₂ z := by
    funext u; dsimp only [tpMap, wLowNonTop, wLowCollapse]
    have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
    by_cases h0 : Cube.weight u.1 = 0
    · simp [h0]
    · by_cases h1 : Cube.weight u.1 = 1
      · simp [h1]
      · by_cases h2 : Cube.weight u.1 = 2
        · simp [h2]
        · have h3 : Cube.weight u.1 = 3 := by omega
          have hcases := (show ∀ w : NonTop4, Cube.weight w.1 = 3 →
            w = w3Sub 0 ∨ w = w3Sub 1 ∨ w = w3Sub 2 ∨ w = w3Sub 3 by decide) u h3
          rcases hcases with rfl | rfl | rfl | rfl <;>
            simp [h3, show GlobalO1LevelIdeal.lagW3Idx (w3Sub 0).1 = 0 by decide,
              show GlobalO1LevelIdeal.lagW3Idx (w3Sub 1).1 = 1 by decide,
              show GlobalO1LevelIdeal.lagW3Idx (w3Sub 2).1 = 2 by decide,
              show GlobalO1LevelIdeal.lagW3Idx (w3Sub 3).1 = 3 by decide]
  -- Layer identity: `S₃(0, x₂, z) B_layer + P₃(0, x₂, z) A_layer = 0`!
  have hlayer_BA (x₀ x₁ x₂ z : K) :
      eval ![0, x₂, z] S₃ * eval (wLowNonTop x₀ x₁ x₂ z) (topBSub Q) +
        eval ![0, x₂, z] P₃ * eval (wLowNonTop x₀ x₁ x₂ z) (topASub Q) = 0 := by
    have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
      hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
    have hpoly0 : rename (Fin.succ : Fin 3 → Fin 4) S₃ * rename wLowCollapse (topBSub Q) +
        rename (Fin.succ : Fin 3 → Fin 4) P₃ * rename wLowCollapse (topASub Q) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4 fun x hx ↦ ?_
      have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by funext i; fin_cases i <;> rfl
      rw [eval_rename, hmid] at hx
      have hx_eq : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [map_add, map_mul, map_mul]
      have hBx : eval x (rename wLowCollapse (topBSub Q)) = eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) := by
        conv_lhs => rw [hx_eq]; exact eval_rename_wLowCollapse (topBSub Q) _ _ _ _
      have hAx : eval x (rename wLowCollapse (topASub Q)) = eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) := by
        conv_lhs => rw [hx_eq]; exact eval_rename_wLowCollapse (topASub Q) _ _ _ _
      rw [hBx, hAx, eval_rename, eval_rename, hmid]
      have hm : midTriple x = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [hm, hS3_indep0, hP3_indep0]
      have hαv := congrArg (MvPolynomial.eval (midTriple x)) hα_eq
      have hβv := congrArg (MvPolynomial.eval (midTriple x)) hβ_eq
      rw [map_mul, hm, hS3_indep0] at hαv; rw [map_neg, map_mul, hm, hP3_indep0] at hβv
      have hd_ev : eval (midTriple x) d ≠ 0 := left_ne_zero_of_mul (hαv ▸ hx)
      have hS_ev : eval ![0, x 2, x 3] S₃ ≠ 0 := right_ne_zero_of_mul (hαv ▸ hx)
      have hrel : eval ![0, x 2, x 3] S₃ * x4Val Q x = eval ![0, x 2, x 3] P₃ := by
        have hd_ev' : eval ![x 1, x 2, x 3] d ≠ 0 := by rwa [← hm]
        unfold x4Val; rw [hm, hαv, hβv]; field_simp [hd_ev', hS_ev]
      have hQ0 : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) +
          x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) = 0 := by
        have hprof : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
          funext w; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
        have hext : eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x)) Q =
            eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) +
              x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) := by
          have hlin := eval_update_linear (hMA top4V) (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) (x4Val Q x)
          have hu1 : update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) top4V (x4Val Q x) =
              extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
            funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
          have hu0 : update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) top4V 0 =
              extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0 := by
            funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
          rw [hu1] at hlin
          rw [hlin, eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, eval_killVarBT,
            eval_evalZeroVar, hu0]
        rw [← hext, ← hprof, splitProfX_eq_weightFin5, ← eval_layerPoly, layerPoly_eq_allDegDecomp hMA]
        have hm5 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) ∘ midToFin5 = midTriple x := by
          funext i; fin_cases i <;> rfl
        simp only [map_add, map_mul, eval_rename, eval_X, hm5]
        have h0 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 0 = x 0 := rfl
        have h4 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 4 = x4Val Q x := rfl
        rw [h0, h4]
        have hdisc : eval (midTriple x) (allDegAlpha Q) * eval (midTriple x) (allDegDelta Q) -
            eval (midTriple x) (allDegBeta Q) * eval (midTriple x) (allDegGamma Q) = 0 := by
          have := congrArg (MvPolynomial.eval (midTriple x)) hΔ; simpa [allDegDisc] using this
        unfold x4Val; field_simp [hx]; linear_combination hdisc
      linear_combination eval ![0, x 2, x 3] S₃ * hQ0 -
        eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) * hrel
    have hev := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, z]) hpoly0
    rw [map_zero, map_add, map_mul, map_mul, eval_rename_wLowCollapse, eval_rename_wLowCollapse,
      eval_rename, eval_rename] at hev
    have hmid : (![x₀, x₁, x₂, z] : Fin 4 → K) ∘ (Fin.succ : Fin 3 → Fin 4) = ![x₁, x₂, z] := by
      funext i; fin_cases i <;> rfl
    rwa [hmid, hS3_indep0, hP3_indep0] at hev
  -- Construct a nonzero polynomial guard `G_base : MvPolynomial (Fin 3) K` on `(x₀, x₁, x₂)` where:
  -- 1. `S₃(0, x₁, x₂) ≠ 0`,
  -- 2. `S_k(x₂) ≠ 0` (when `S_k ≠ 0`),
  -- 3. `∃ z, A_layer(x₀, x₁, x₂, z) * (P_k(x₂) S₃(0, x₂, z) - S_k(x₂) P₃(0, x₂, z)) ≠ 0`!
  have hA_wLow : rename wLowCollapse (topASub Q) ≠ 0 := wLowA_ne_of_allDegAlpha_ne hMA hα
  let E_diag : MvPolynomial (Fin 4) K :=
    rename wLowCollapse (topASub Q) *
      (Polynomial.aeval (X (2 : Fin 4)) P_k * rename (![0, 2, 3] : Fin 3 → Fin 4) S₃ -
        Polynomial.aeval (X (2 : Fin 4)) S_k * rename (![0, 2, 3] : Fin 3 → Fin 4) P₃)
  have hE_diag_ne : E_diag ≠ 0 := by
    refine mul_ne_zero hA_wLow ?_
    obtain ⟨x₂, z, hne⟩ := hnondeg
    intro h0
    have hev := congrArg (MvPolynomial.eval ![0, 0, x₂, z]) h0
    rw [map_zero, map_sub, map_mul, map_mul, eval_rename, eval_rename] at hev
    have hcomp : (![0, 0, x₂, z] : Fin 4 → K) ∘ (![0, 2, 3] : Fin 3 → Fin 4) = ![0, x₂, z] := by
      funext i; fin_cases i <;> rfl
    rw [hcomp, eval_poly_aeval_X, eval_poly_aeval_X] at hev
    exact hne hev
  obtain ⟨y₀, hy₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hE_diag_ne
  let z₀ : K := y₀ 3
  let E_at_z0 : MvPolynomial (Fin 3) K := MvPolynomial.aeval ![X 0, X 1, X 2, C z₀] E_diag
  have hEz0_ne : E_at_z0 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![y₀ 0, y₀ 1, y₀ 2]) h0
    rw [map_zero, eval_aeval_eq_pk] at hev
    have hfun : (fun i : Fin 4 ↦ eval ![y₀ 0, y₀ 1, y₀ 2] (![X 0, X 1, X 2, C z₀] i)) = y₀ := by
      funext i; fin_cases i <;> simp [z₀]
    rw [hfun] at hev; exact hy₀ hev
  -- Now prove `rename topProfCollapse (wronskianSub Q (w3Sub 0)) = 0` on the Zariski-open locus!
  apply hTP0
  let embBase : Fin 3 → NonTop4 := ![bSub, w1Sub 0, w2Sub 0 1 (by decide)]
  let embAlpha : Fin 3 → NonTop4 := ![bSub, w1Sub 0, w2Sub 0 1 (by decide)]
  have hS3_tp_ne : rename embBase (rename (![0, 1, 2] : Fin 3 → Fin 3) S₃) ≠ 0 := by
    rw [rename_rename]
    exact fun h0 ↦ hS3_ne (MvPolynomial.rename_injective _ (topProf_emb_inj_pk.comp (by decide))
      (h0.trans (map_zero _).symm))
  -- Build a nonzero guard on `NonTop4` where `eval ![g bSub, g (w1Sub 0), g (w2Sub 0 1)]` avoids zeros!
  let G_Sk : MvPolynomial (Fin 3) K := by
    classical
    exact if S_k = 0 then 1 else liftVar2 S_k
  have hG_Sk_ne : G_Sk ≠ 0 := by
    classical
    dsimp only [G_Sk]; split_ifs with h
    · exact one_ne_zero
    · exact liftVar2_ne_zero_iff.mpr h
  -- Note `eval ![x₀, x₁, x₂] S₃ = eval ![0, x₁, x₂] S₃`!
  let G3 : MvPolynomial (Fin 3) K := S₃ * E_at_z0 * G_Sk * allDegAlpha Q
  have hG3_ne : G3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hS3_ne hEz0_ne) hG_Sk_ne) hα
  have hG_tp_ne : rename embBase G3 ≠ 0 := fun h0 ↦
    hG3_ne (MvPolynomial.rename_injective embBase topProf_emb_inj_pk (h0.trans (map_zero _).symm))
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_tp_ne fun g hg ↦ ?_
  rw [eval_rename] at hg
  have hgb : g ∘ embBase = ![g bSub, g (w1Sub 0), g (w2Sub 0 1 (by decide))] := by
    funext i; fin_cases i <;> rfl
  rw [hgb, map_mul, map_mul, map_mul] at hg
  set x₀ := g bSub
  set x₁ := g (w1Sub 0)
  set x₂ := g (w2Sub 0 1 (by decide))
  have hS3_g : eval ![0, x₁, x₂] S₃ ≠ 0 := by
    have := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hg))
    rwa [hS3_indep0] at this
  have hEz0_g : eval ![x₀, x₁, x₂] E_at_z0 ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hg))
  have hGSk_g : eval ![x₀, x₁, x₂] G_Sk ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hg)
  have hα_g : eval ![x₀, x₁, x₂] (allDegAlpha Q) ≠ 0 := right_ne_zero_of_mul hg
  set r : K := eval ![0, x₁, x₂] P₃ / eval ![0, x₁, x₂] S₃
  have hr_eq : r = -eval ![x₀, x₁, x₂] (allDegBeta Q) / eval ![x₀, x₁, x₂] (allDegAlpha Q) := by
    have hαv := congrArg (MvPolynomial.eval ![x₀, x₁, x₂]) hα_eq
    have hβv := congrArg (MvPolynomial.eval ![x₀, x₁, x₂]) hβ_eq
    rw [map_mul, hS3_indep0] at hαv; rw [map_neg, map_mul, hP3_indep0] at hβv
    have hd_ev : eval ![x₀, x₁, x₂] d ≠ 0 := left_ne_zero_of_mul (hαv ▸ hα_g)
    dsimp only [r]; rw [hαv, hβv]; field_simp [hd_ev, hS3_g]
  -- Define 3-variable multiaffine polynomials in `(l₁, l₂, l₃)` at fixed `(x₀, x₁, x₂)`:
  let lift3 (l₀ : K) : NonTop4 → MvPolynomial (Fin 3) K := fun u ↦
    if Cube.weight u.1 = 0 then C x₀
    else if Cube.weight u.1 = 1 then C x₁
    else if Cube.weight u.1 = 2 then C x₂
    else if u = w3Sub 0 then C l₀
    else if u = w3Sub 1 then X 0
    else if u = w3Sub 2 then X 1
    else X 2
  have hlift3_ev (l₀ l₁ l₂ l₃ : K) (R : MvPolynomial NonTop4 K) :
      eval ![l₁, l₂, l₃] (MvPolynomial.aeval (lift3 l₀) R) =
        eval (tpMap x₀ x₁ x₂ l₀ l₁ l₂ l₃) R := by
    rw [eval_aeval_eq_pk]
    refine congrArg (fun f ↦ eval f R) (funext fun u ↦ ?_)
    dsimp only [lift3, tpMap]
    have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
    by_cases h0 : Cube.weight u.1 = 0
    · simp [h0]
    · by_cases h1 : Cube.weight u.1 = 1
      · simp [h1]
      · by_cases h2 : Cube.weight u.1 = 2
        · simp [h2]
        · have h3 : Cube.weight u.1 = 3 := by omega
          have hcases := (show ∀ w : NonTop4, Cube.weight w.1 = 3 →
            w = w3Sub 0 ∨ w = w3Sub 1 ∨ w = w3Sub 2 ∨ w = w3Sub 3 by decide) u h3
          rcases hcases with rfl | rfl | rfl | rfl
          · simp [h0, h1, h2, show GlobalO1LevelIdeal.lagW3Idx (w3Sub 0).1 = 0 by decide]
          · simp [h0, h1, h2, show w3Sub 1 ≠ w3Sub 0 by decide,
              show GlobalO1LevelIdeal.lagW3Idx (w3Sub 1).1 = 1 by decide]
          · simp [h0, h1, h2, show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 1 by decide,
              show GlobalO1LevelIdeal.lagW3Idx (w3Sub 2).1 = 2 by decide]
          · simp [h0, h1, h2, show w3Sub 3 ≠ w3Sub 0 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
              show w3Sub 3 ≠ w3Sub 2 by decide,
              show GlobalO1LevelIdeal.lagW3Idx (w3Sub 3).1 = 3 by decide]
  have hlift3_deg (l₀ : K) (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1) (j : Fin 3) :
      (MvPolynomial.aeval (lift3 l₀) R).degreeOf j ≤ 1 := by
    let targetU : NonTop4 := ![w3Sub 1, w3Sub 2, w3Sub 3] j
    have htarget_map : lift3 l₀ targetU = X j := by
      fin_cases j
      · change lift3 l₀ (w3Sub 1) = X 0
        simp [lift3, show Cube.weight (w3Sub 1).1 = 3 by decide, show w3Sub 1 ≠ w3Sub 0 by decide]
      · change lift3 l₀ (w3Sub 2) = X 1
        simp [lift3, show Cube.weight (w3Sub 2).1 = 3 by decide, show w3Sub 2 ≠ w3Sub 0 by decide,
          show w3Sub 2 ≠ w3Sub 1 by decide]
      · change lift3 l₀ (w3Sub 3) = X 2
        simp [lift3, show Cube.weight (w3Sub 3).1 = 3 by decide, show w3Sub 3 ≠ w3Sub 0 by decide,
          show w3Sub 3 ≠ w3Sub 1 by decide, show w3Sub 3 ≠ w3Sub 2 by decide]
    have hnot_j (S : MvPolynomial NonTop4 K) (hS : targetU ∉ S.vars) :
        (MvPolynomial.aeval (lift3 l₀) S).degreeOf j = 0 := by
      have hconst (y : Fin 3 → K) (t : K) :
          eval (update y j t) (MvPolynomial.aeval (lift3 l₀) S) =
            eval y (MvPolynomial.aeval (lift3 l₀) S) := by
        rw [eval_aeval_eq_pk, eval_aeval_eq_pk]
        refine eval_congr_vars fun u hu ↦ ?_
        have hne : u ≠ targetU := fun h ↦ hS (by subst h; exact hu)
        dsimp only [lift3]
        by_cases h0 : Cube.weight u.1 = 0
        · simp [h0]
        · by_cases h1 : Cube.weight u.1 = 1
          · simp [h1]
          · by_cases h2 : Cube.weight u.1 = 2
            · simp [h2]
            · have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
              have h3 : Cube.weight u.1 = 3 := by omega
              have hcases := (show ∀ w : NonTop4, Cube.weight w.1 = 3 →
                w = w3Sub 0 ∨ w = w3Sub 1 ∨ w = w3Sub 2 ∨ w = w3Sub 3 by decide) u h3
              rcases hcases with rfl | rfl | rfl | rfl
              · simp [h0, h1, h2]
              · have hjne : (0 : Fin 3) ≠ j := fun h ↦ hne (by subst h; rfl)
                simp [h0, h1, h2, show w3Sub 1 ≠ w3Sub 0 by decide, update_of_ne hjne]
              · have hjne : (1 : Fin 3) ≠ j := fun h ↦ hne (by subst h; rfl)
                simp [h0, h1, h2, show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 1 by decide,
                  update_of_ne hjne]
              · have hjne : (2 : Fin 3) ≠ j := fun h ↦ hne (by subst h; rfl)
                simp [h0, h1, h2, show w3Sub 3 ≠ w3Sub 0 by decide, show w3Sub 3 ≠ w3Sub 1 by decide,
                  show w3Sub 3 ≠ w3Sub 2 by decide, update_of_ne hjne]
      have hsub0 : MvPolynomial.aeval (lift3 l₀) S - evalZeroVar j (MvPolynomial.aeval (lift3 l₀) S) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun y _ ↦ ?_
        rw [map_sub, eval_evalZeroVar, hconst y 0, sub_self]
      rw [sub_eq_zero.mp hsub0, MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      change m j ≤ 0
      by_contra hmj
      have hmj_ne : m j ≠ 0 := by omega
      exact notMem_vars_evalZeroVar j _ ((mem_vars_iff_mem_support j).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmj_ne⟩)
    have hlin := congrArg (MvPolynomial.aeval (lift3 l₀)) (eq_X_mul_pderiv_add_evalZeroVar (hR targetU))
    rw [map_add, map_mul, aeval_X, htarget_map] at hlin
    rw [hlin]
    have h1 : (X j * MvPolynomial.aeval (lift3 l₀) (pderiv targetU R)).degreeOf j ≤ 1 := by
      refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
      rw [hnot_j _ (notMem_vars_pderiv_of_degreeOf_le_one (hR targetU)), add_zero]
      simp
    have h0 : (MvPolynomial.aeval (lift3 l₀) (evalZeroVar targetU R)).degreeOf j ≤ 1 := by
      rw [hnot_j _ (notMem_vars_evalZeroVar targetU R)]; exact Nat.zero_le 1
    exact (MvPolynomial.degreeOf_add_le j _ _).trans (max_le h1 h0)
  -- Define `D_TP, A_r, B_r : MvPolynomial (Fin 3) K` in `(l₁, l₂, l₃)`:
  let A_r : MvPolynomial (Fin 3) K := MvPolynomial.aeval (lift3 r) (topASub Q)
  let B_r : MvPolynomial (Fin 3) K := MvPolynomial.aeval (lift3 r) (topBSub Q)
  let dA : MvPolynomial (Fin 3) K := MvPolynomial.aeval (lift3 0) (pderiv (w3Sub 0) (topASub Q))
  let dB : MvPolynomial (Fin 3) K := MvPolynomial.aeval (lift3 0) (pderiv (w3Sub 0) (topBSub Q))
  let D_TP : MvPolynomial (Fin 3) K := C (S_k.eval x₂) * dB + C (P_k.eval x₂) * dA
  have hAr_deg (j : Fin 3) : A_r.degreeOf j ≤ 1 := hlift3_deg r (topASub Q) (degreeOf_topASub_le_one hMA) j
  have hBr_deg (j : Fin 3) : B_r.degreeOf j ≤ 1 := hlift3_deg r (topBSub Q) (degreeOf_topBSub_le_one hMA) j
  -- `G0` at `l₀ = r`: `S_k(x₂) B_r + P_k(x₂) A_r = 0`!
  have hG0_r (l₁ l₂ l₃ : K) :
      S_k.eval x₂ * eval ![l₁, l₂, l₃] B_r + P_k.eval x₂ * eval ![l₁, l₂, l₃] A_r = 0 := by
    rw [hlift3_ev, hlift3_ev]
    let g' : NonTop4 → K := tpMap x₀ x₁ x₂ r l₁ l₂ l₃
    have hcomp_s1 : update g' (w3Sub 0) r ∘ s1Collapse4 = tpMap x₀ x₁ x₂ r l₁ l₂ l₃ := by
      have hself : update g' (w3Sub 0) r = g' := by
        have hv : g' (w3Sub 0) = r := by
          simp [g', tpMap, show Cube.weight (w3Sub 0).1 = 3 by decide,
            show GlobalO1LevelIdeal.lagW3Idx (w3Sub 0).1 = 0 by decide]
        rw [← hv, update_eq_self]
      rw [hself]
      funext u; dsimp only [Function.comp_apply, g', tpMap]
      have hwt : Cube.weight (s1Collapse4 u).1 = Cube.weight u.1 :=
        (show ∀ v : NonTop4, Cube.weight (s1Collapse4 v).1 = Cube.weight v.1 by decide) u
      by_cases h0 : Cube.weight u.1 = 0
      · simp [hwt, h0]
      · by_cases h1 : Cube.weight u.1 = 1
        · simp [hwt, h1]
        · by_cases h2 : Cube.weight u.1 = 2
          · simp [hwt, h2]
          · have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
            have h3 : Cube.weight u.1 = 3 := by omega
            have hs : s1Collapse4 u = u :=
              (show ∀ v : NonTop4, Cube.weight v.1 = 3 → s1Collapse4 v = v by decide) u h3
            simp [hs, h0, h1, h2]
    have hg'_params : g' bSub = x₀ ∧ g' (w1Sub 1) = x₁ ∧ g' (w2Sub 1 2 (by decide)) = x₂ := by
      refine ⟨?_, ?_, ?_⟩
      · simp [g', tpMap, show Cube.weight bSub.1 = 0 by decide]
      · simp [g', tpMap, show Cube.weight (w1Sub 1).1 = 1 by decide]
      · simp [g', tpMap, show Cube.weight (w2Sub 1 2 (by decide)).1 = 2 by decide]
    have hα_g' : eval ![x₀, g' (w1Sub 1), g' (w2Sub 1 2 (by decide))] (allDegAlpha Q) ≠ 0 := by
      rw [hg'_params.2.1, hg'_params.2.2]; exact hα_g
    have h := hG0.2 g' x₀ hα_g'
    simp only [hg'_params.1, hg'_params.2.1, hg'_params.2.2, eval_liftVar2, eval_rename] at h
    rw [← hr_eq, hcomp_s1] at h
    exact h
  -- Express `W_{l₀}(tpMap x₀ x₁ x₂ l₀ l₁ l₂ l₃)` and `(l₀ - r) * D_TP` via `multiaffine_taylor1`!
  have htp_upd0 (l₀ l₁ l₂ l₃ t : K) :
      update (tpMap x₀ x₁ x₂ l₀ l₁ l₂ l₃) (w3Sub 0) t = tpMap x₀ x₁ x₂ t l₁ l₂ l₃ := by
    funext u; dsimp only [tpMap]
    by_cases hu : u = w3Sub 0
    · subst hu; simp [show Cube.weight (w3Sub 0).1 = 3 by decide,
        show GlobalO1LevelIdeal.lagW3Idx (w3Sub 0).1 = 0 by decide]
    · rw [update_of_ne hu]
      by_cases h0 : Cube.weight u.1 = 0
      · simp [h0]
      · by_cases h1 : Cube.weight u.1 = 1
        · simp [h1]
        · by_cases h2 : Cube.weight u.1 = 2
          · simp [h2]
          · have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
            have h3 : Cube.weight u.1 = 3 := by omega
            have hcases := (show ∀ w : NonTop4, Cube.weight w.1 = 3 →
              w = w3Sub 0 ∨ w = w3Sub 1 ∨ w = w3Sub 2 ∨ w = w3Sub 3 by decide) u h3
            rcases hcases with rfl | rfl | rfl | rfl
            · exact absurd rfl hu
            · simp [h0, h1, h2, show GlobalO1LevelIdeal.lagW3Idx (w3Sub 1).1 = 1 by decide]
            · simp [h0, h1, h2, show GlobalO1LevelIdeal.lagW3Idx (w3Sub 2).1 = 2 by decide]
            · simp [h0, h1, h2, show GlobalO1LevelIdeal.lagW3Idx (w3Sub 3).1 = 3 by decide]
  have hpd_indep0 (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) (l₀ l₁ l₂ l₃ : K) :
      eval (tpMap x₀ x₁ x₂ l₀ l₁ l₂ l₃) (pderiv (w3Sub 0) R) =
        eval (tpMap x₀ x₁ x₂ 0 l₁ l₂ l₃) (pderiv (w3Sub 0) R) := by
    rw [← htp_upd0 0 l₁ l₂ l₃ l₀]
    refine eval_congr_vars fun u hu ↦ ?_
    rw [update_of_ne (fun h : u = w3Sub 0 ↦ notMem_vars_pderiv_of_degreeOf_le_one hR (h ▸ hu))]
  have hF_fac (l₀ l₁ l₂ l₃ : K) :
      S_k.eval x₂ * eval (tpMap x₀ x₁ x₂ l₀ l₁ l₂ l₃) (topBSub Q) +
        P_k.eval x₂ * eval (tpMap x₀ x₁ x₂ l₀ l₁ l₂ l₃) (topASub Q) =
      (l₀ - r) * eval ![l₁, l₂, l₃] D_TP := by
    have hB := multiaffine_taylor1 (degreeOf_topBSub_le_one hMA (w3Sub 0))
      (tpMap x₀ x₁ x₂ 0 l₁ l₂ l₃) l₀ r
    have hA := multiaffine_taylor1 (degreeOf_topASub_le_one hMA (w3Sub 0))
      (tpMap x₀ x₁ x₂ 0 l₁ l₂ l₃) l₀ r
    rw [htp_upd0, htp_upd0] at hB hA
    rw [hB, hA, hpd_indep0 _ (degreeOf_topBSub_le_one hMA (w3Sub 0)),
      hpd_indep0 _ (degreeOf_topASub_le_one hMA (w3Sub 0))]
    have h0 := hG0_r l₁ l₂ l₃
    rw [hlift3_ev, hlift3_ev] at h0
    dsimp only [D_TP, dB, dA]
    rw [map_add, map_mul, map_mul, eval_C, eval_C, hlift3_ev, hlift3_ev]
    linear_combination h0
  -- Key identity: `S_k(x₂) * W_{l₀} = -A_r * D_TP` and `P_k(x₂) * W_{l₀} = B_r * D_TP`!
  have hW_id (l₀ l₁ l₂ l₃ : K) :
      S_k.eval x₂ * eval (tpMap x₀ x₁ x₂ l₀ l₁ l₂ l₃) (wronskianSub Q (w3Sub 0)) =
        -eval ![l₁, l₂, l₃] A_r * eval ![l₁, l₂, l₃] D_TP ∧
      P_k.eval x₂ * eval (tpMap x₀ x₁ x₂ l₀ l₁ l₂ l₃) (wronskianSub Q (w3Sub 0)) =
        eval ![l₁, l₂, l₃] B_r * eval ![l₁, l₂, l₃] D_TP := by
    have hB := multiaffine_taylor1 (degreeOf_topBSub_le_one hMA (w3Sub 0))
      (tpMap x₀ x₁ x₂ 0 l₁ l₂ l₃) l₀ r
    have hA := multiaffine_taylor1 (degreeOf_topASub_le_one hMA (w3Sub 0))
      (tpMap x₀ x₁ x₂ 0 l₁ l₂ l₃) l₀ r
    rw [htp_upd0, htp_upd0] at hB hA
    have hW_ev : eval (tpMap x₀ x₁ x₂ l₀ l₁ l₂ l₃) (wronskianSub Q (w3Sub 0)) =
        eval ![l₁, l₂, l₃] dA * eval ![l₁, l₂, l₃] B_r -
        eval ![l₁, l₂, l₃] A_r * eval ![l₁, l₂, l₃] dB := by
      unfold wronskianSub
      rw [map_sub, map_mul, map_mul, hA, hB,
        hpd_indep0 _ (degreeOf_topBSub_le_one hMA (w3Sub 0)) l₀,
        hpd_indep0 _ (degreeOf_topASub_le_one hMA (w3Sub 0)) l₀,
        hpd_indep0 _ (degreeOf_topBSub_le_one hMA (w3Sub 0)) r,
        hpd_indep0 _ (degreeOf_topASub_le_one hMA (w3Sub 0)) r]
      dsimp only [A_r, B_r, dA, dB]
      rw [hlift3_ev, hlift3_ev, hlift3_ev, hlift3_ev]; ring
    have h0 := hG0_r l₁ l₂ l₃
    dsimp only [D_TP]
    rw [hW_ev, map_add, map_mul, map_mul, eval_C, eval_C]
    constructor
    · linear_combination eval ![l₁, l₂, l₃] dA * h0
    · linear_combination -eval ![l₁, l₂, l₃] dB * h0
  -- Check `D_TP(z₀, z₀, z₀) ≠ 0` from `hEz0_g`!
  have hD_diag_ne : eval ![z₀, z₀, z₀] D_TP ≠ 0 := by
    intro hD0
    have hF := hF_fac z₀ z₀ z₀ z₀
    rw [htp_diag, hD0, mul_zero] at hF
    have hL := hlayer_BA x₀ x₁ x₂ z₀
    have hmul : eval (wLowNonTop x₀ x₁ x₂ z₀) (topASub Q) *
        (P_k.eval x₂ * eval ![0, x₂, z₀] S₃ - S_k.eval x₂ * eval ![0, x₂, z₀] P₃) = 0 := by
      linear_combination eval ![0, x₂, z₀] S₃ * hF - S_k.eval x₂ * hL
    apply hEz0_g
    dsimp only [E_at_z0, E_diag]
    rw [eval_aeval_eq_pk]
    have hfun : (fun i : Fin 4 ↦ eval ![x₀, x₁, x₂] (![X 0, X 1, X 2, C z₀] i)) = ![x₀, x₁, x₂, z₀] := by
      funext i; fin_cases i <;> simp
    rw [hfun, map_mul, map_sub, map_mul, map_mul, eval_rename_wLowCollapse, eval_rename, eval_rename]
    have hcomp : (![x₀, x₁, x₂, z₀] : Fin 4 → K) ∘ (![0, 2, 3] : Fin 3 → Fin 4) = ![x₀, x₂, z₀] := by
      funext i; fin_cases i <;> rfl
    rw [hcomp, hS3_indep0, hP3_indep0, eval_poly_aeval_X, eval_poly_aeval_X]
    exact hmul
  -- Helper: if a multiaffine `M : MvPolynomial (Fin 3) K` satisfies `M * D_TP = 0` on `(w, v, v)`
  -- and `(w, w, v)`, then since `D_TP(z₀, z₀, z₀) ≠ 0`, `M = 0` by `multiaffine3_eq_zero_of_diag`!
  have hkill_M {M : MvPolynomial (Fin 3) K}
      (hM0 : M.degreeOf 0 ≤ 1) (hM1 : M.degreeOf 1 ≤ 1) (hM2 : M.degreeOf 2 ≤ 1)
      (hm_wvv : ∀ w v : K, eval ![w, v, v] M * eval ![w, v, v] D_TP = 0)
      (hm_wwv : ∀ w v : K, eval ![w, w, v] M * eval ![w, w, v] D_TP = 0) :
      M = 0 := by
    have hM_wvv : ∀ w v : K, eval ![w, v, v] M = 0 := by
      let m2 : MvPolynomial (Fin 2) K := rename (![0, 1, 1] : Fin 3 → Fin 2) M
      let d2 : MvPolynomial (Fin 2) K := rename (![0, 1, 1] : Fin 3 → Fin 2) D_TP
      have hd2_ne : d2 ≠ 0 := fun h0 ↦ hD_diag_ne <| by
        have := congrArg (MvPolynomial.eval ![z₀, z₀]) h0
        rw [map_zero, eval_rename] at this
        have hc : (![z₀, z₀] : Fin 2 → K) ∘ (![0, 1, 1] : Fin 3 → Fin 2) = ![z₀, z₀, z₀] := by
          funext i; fin_cases i <;> rfl
        rwa [hc] at this
      have hprod0 : m2 * d2 = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial (Fin 2) K)) one_ne_zero fun y _ ↦ ?_
        rw [map_mul, eval_rename, eval_rename]
        have hc : y ∘ (![0, 1, 1] : Fin 3 → Fin 2) = ![y 0, y 1, y 1] := by funext i; fin_cases i <;> rfl
        rw [hc]; exact hm_wvv (y 0) (y 1)
      have hm20 : m2 = 0 := (mul_eq_zero.mp hprod0).resolve_right hd2_ne
      intro w v
      have := congrArg (MvPolynomial.eval ![w, v]) hm20
      rw [map_zero, eval_rename] at this
      have hc : (![w, v] : Fin 2 → K) ∘ (![0, 1, 1] : Fin 3 → Fin 2) = ![w, v, v] := by
        funext i; fin_cases i <;> rfl
      rwa [hc] at this
    have hM_wwv : ∀ w v : K, eval ![w, w, v] M = 0 := by
      let m2 : MvPolynomial (Fin 2) K := rename (![0, 0, 1] : Fin 3 → Fin 2) M
      let d2 : MvPolynomial (Fin 2) K := rename (![0, 0, 1] : Fin 3 → Fin 2) D_TP
      have hd2_ne : d2 ≠ 0 := fun h0 ↦ hD_diag_ne <| by
        have := congrArg (MvPolynomial.eval ![z₀, z₀]) h0
        rw [map_zero, eval_rename] at this
        have hc : (![z₀, z₀] : Fin 2 → K) ∘ (![0, 0, 1] : Fin 3 → Fin 2) = ![z₀, z₀, z₀] := by
          funext i; fin_cases i <;> rfl
        rwa [hc] at this
      have hprod0 : m2 * d2 = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial (Fin 2) K)) one_ne_zero fun y _ ↦ ?_
        rw [map_mul, eval_rename, eval_rename]
        have hc : y ∘ (![0, 0, 1] : Fin 3 → Fin 2) = ![y 0, y 0, y 1] := by funext i; fin_cases i <;> rfl
        rw [hc]; exact hm_wwv (y 0) (y 1)
      have hm20 : m2 = 0 := (mul_eq_zero.mp hprod0).resolve_right hd2_ne
      intro w v
      have := congrArg (MvPolynomial.eval ![w, v]) hm20
      rw [map_zero, eval_rename] at this
      have hc : (![w, v] : Fin 2 → K) ∘ (![0, 0, 1] : Fin 3 → Fin 2) = ![w, w, v] := by
        funext i; fin_cases i <;> rfl
      rwa [hc] at this
    exact multiaffine3_eq_zero_of_diag hM0 hM1 hM2 hM_wvv hM_wwv
  rw [eval_rename, htp_eq_comp g]
  change eval (tpMap x₀ x₁ x₂ (g (w3Sub 0)) (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3)))
    (wronskianSub Q (w3Sub 0)) = 0
  by_cases hSk0 : S_k = 0
  · -- Polar case (`S_k = 0`, so `P_k ≠ 0` and in fact `P_k.eval x₂ ≠ 0` by `hEz0_g`!)
    have hPk_ev : P_k.eval x₂ ≠ 0 := by
      intro h0
      apply hD_diag_ne
      dsimp only [D_TP]; rw [hSk0, Polynomial.eval_zero, h0]; simp
    have hBr0 : B_r = 0 := hkill_M (hBr_deg 0) (hBr_deg 1) (hBr_deg 2)
      (fun w v ↦ by
        have h := (hW_id 0 w v v).2
        rw [hW_wvv x₀ x₁ x₂ 0 w v, mul_zero] at h
        exact h.symm)
      (fun w v ↦ by
        have h := (hW_id 0 w w v).2
        rw [hW_wwv x₀ x₁ x₂ 0 w v, mul_zero] at h
        exact h.symm)
    have h := (hW_id (g (w3Sub 0)) (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3))).2
    rw [hBr0, map_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hPk_ev
  · -- Non-polar case (`S_k ≠ 0`, so `S_k.eval x₂ ≠ 0` by `hGSk_g`!)
    have hSk_ev : S_k.eval x₂ ≠ 0 := by
      dsimp only [G_Sk] at hGSk_g
      simp only [hSk0, ↓reduceIte, eval_liftVar2] at hGSk_g
      exact hGSk_g
    have hAr0 : A_r = 0 := hkill_M (hAr_deg 0) (hAr_deg 1) (hAr_deg 2)
      (fun w v ↦ by
        have h := (hW_id 0 w v v).1
        rw [hW_wvv x₀ x₁ x₂ 0 w v, mul_zero] at h
        linear_combination h)
      (fun w v ↦ by
        have h := (hW_id 0 w w v).1
        rw [hW_wwv x₀ x₁ x₂ 0 w v, mul_zero] at h
        linear_combination h)
    have h := (hW_id (g (w3Sub 0)) (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3))).1
    rw [hAr0, map_zero, neg_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hSk_ev

end SharedPolarEngine

/-! ## Section 4. Theorems 1A, 1B, 1C, Nonconstant-`κ` Reduction (§2.2–§2.3), and Master Theorem 1 -/

section Theorem1And1C

variable {K : Type*} [Field K]

private theorem polyInVar_pderiv_eq_derivative_pk {σ : Type*} [DecidableEq σ]
    (k : σ) (g : σ → K) (f : MvPolynomial σ K) :
    polyInVar k g (pderiv k f) = (polyInVar k g f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [polyInVar]
  | add p q hp hq =>
    dsimp only [polyInVar] at hp hq ⊢
    rw [map_add, map_add, map_add, Polynomial.derivative_add, hp, hq]
  | mul_X p i ih =>
    dsimp only [polyInVar] at ih ⊢
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul,
      Polynomial.derivative_mul, aeval_X]
    by_cases hik : i = k
    · subst hik; simp only [Pi.single_eq_same, map_one, mul_one, update_self,
        Polynomial.derivative_X]; rw [ih]; ring
    · simp only [Pi.single_eq_of_ne hik, map_zero, mul_zero, add_zero, update_of_ne hik,
        Polynomial.derivative_C, mul_zero]; rw [ih]; ring

private theorem pderiv_eq_zero_of_dvd_pderiv_pk [CharZero K] {σ : Type*} [DecidableEq σ]
    [Fintype σ] (k : σ) {f : MvPolynomial σ K} (hf : f ≠ 0) (hdvd : f ∣ pderiv k f) :
    pderiv k f = 0 := by
  by_contra hne
  obtain ⟨c, hc⟩ := hdvd
  have hc_ne : c ≠ 0 := fun h0 ↦ hne (by rw [hc, h0, mul_zero])
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hf hc_ne)
  rw [map_mul] at hg
  have hfg : eval g f ≠ 0 := left_ne_zero_of_mul hg
  have hcg : eval g c ≠ 0 := right_ne_zero_of_mul hg
  have hP_ne : polyInVar k g f ≠ 0 := fun h0 ↦ hfg (by
    have := congrArg (fun r : Polynomial K ↦ r.eval (g k)) h0
    rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this)
  have hC_ne : polyInVar k g c ≠ 0 := fun h0 ↦ hcg (by
    have := congrArg (fun r : Polynomial K ↦ r.eval (g k)) h0
    rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this)
  have hmul_poly : (polyInVar k g f).derivative = polyInVar k g f * polyInVar k g c := by
    rw [← polyInVar_pderiv_eq_derivative_pk, hc, polyInVar, map_mul]; rfl
  have hder_ne : (polyInVar k g f).derivative ≠ 0 := by
    rw [hmul_poly]; exact mul_ne_zero hP_ne hC_ne
  have hlt : (polyInVar k g f).derivative.natDegree < (polyInVar k g f).natDegree :=
    Polynomial.natDegree_derivative_lt (fun h0 ↦ hder_ne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]))
  rw [hmul_poly, Polynomial.natDegree_mul hP_ne hC_ne] at hlt
  omega

private theorem notMem_vars_of_pderiv_eq_zero_pk [CharZero K] {σ : Type*} [DecidableEq σ]
    (k : σ) {f : MvPolynomial σ K} (h0 : pderiv k f = 0) : k ∉ f.vars := by
  intro hk
  obtain ⟨m, hm_supp, hmk⟩ := (mem_vars_iff_mem_support k).mp hk
  have hm_ne : f.coeff m ≠ 0 := mem_support_iff.mp hm_supp
  have hmk_pos : 0 < m k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmk)
  let m' : σ →₀ ℕ := m - Finsupp.single k 1
  have hm_eq : m' + Finsupp.single k 1 = m := by
    ext j; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hj
    · subst hj; omega
    · omega
  have hc := congrArg (fun r ↦ r.coeff m') h0
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_pderiv, hm_eq] at hc
  have hnat : ((m' k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hmk_eq : m k = m' k + 1 := by
    have := congrArg (fun (s : σ →₀ ℕ) ↦ s k) hm_eq
    simpa [Finsupp.add_apply, Finsupp.single_apply] using this.symm
  rcases mul_eq_zero.mp hc with h1 | h2
  · exact hm_ne h1
  · exact hnat (by simpa [hmk_eq] using h2)

private theorem notMem_vars_pair_of_wronskian_zero [CharZero K] {σ : Type*} [DecidableEq σ]
    [Fintype σ] (k : σ) {S P : MvPolynomial σ K} (hS : S ≠ 0)
    (hcop : ∀ r : MvPolynomial σ K, r ∣ P → r ∣ S → IsUnit r)
    (hW0 : S * pderiv k P - P * pderiv k S = 0) :
    k ∉ S.vars ∧ k ∉ P.vars := by
  have hcross : P * pderiv k S = S * pderiv k P := (sub_eq_zero.mp hW0).symm
  have hrel : IsRelPrime S P := fun r hrS hrP ↦ hcop r hrP hrS
  have hS_dvd : S ∣ pderiv k S := hrel.dvd_of_dvd_mul_left ⟨pderiv k P, by rw [hcross]⟩
  have hpdS : pderiv k S = 0 := pderiv_eq_zero_of_dvd_pderiv_pk k hS hS_dvd
  have hpdP : pderiv k P = 0 := by
    rw [hpdS, mul_zero] at hcross
    exact (mul_eq_zero.mp hcross.symm).resolve_left hS
  exact ⟨notMem_vars_of_pderiv_eq_zero_pk k hpdS, notMem_vars_of_pderiv_eq_zero_pk k hpdP⟩

private theorem exists_coprime_SP_of_wronskian0_pk [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) (hW0 : wronskian0 Q = 0) :
    ∃ (d S₃ P₃ : MvPolynomial (Fin 3) K),
      d ≠ 0 ∧ S₃ ≠ 0 ∧ allDegAlpha Q = d * S₃ ∧ allDegBeta Q = -(d * P₃) ∧
      (∀ r : MvPolynomial (Fin 3) K, r ∣ P₃ → r ∣ S₃ → IsUnit r) ∧
      (0 : Fin 3) ∉ S₃.vars ∧ (0 : Fin 3) ∉ P₃.vars := by
  obtain ⟨d, S₃, P₃, hd, hS3, hα_eq, hβ_eq, hcop⟩ :=
    exists_coprime_factor (allDegAlpha Q) (-allDegBeta Q) hα
  have hβ_neg : allDegBeta Q = -(d * P₃) := by linear_combination -hβ_eq
  have hmul : d * d * (S₃ * pderiv 0 P₃ - P₃ * pderiv 0 S₃) = 0 := by
    have hW := hW0; unfold wronskian0 at hW
    rw [hα_eq, hβ_neg, map_neg, Derivation.leibniz, Derivation.leibniz] at hW
    simp only [smul_eq_mul] at hW
    linear_combination -hW
  have hWSP : S₃ * pderiv 0 P₃ - P₃ * pderiv 0 S₃ = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd hd)
  obtain ⟨hS0, hP0⟩ := notMem_vars_pair_of_wronskian_zero 0 hS3 (fun r hrP hrS ↦ hcop r hrS hrP) hWSP
  exact ⟨d, S₃, P₃, hd, hS3, hα_eq, hβ_neg, fun r hrP hrS ↦ hcop r hrS hrP, hS0, hP0⟩

private theorem wronskian2_ne_zero_of_singW3Supp_1_pk [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hSupp : SingW3SuppEq Q {1}) :
    wronskian2 Q ≠ 0 := by
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hg1 : clearedGradX Q (lagW3 1) ≠ 0 := (hSupp 1).mpr (by simp)
  have hg0 : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne; exact absurd ((hSupp 0).mp hne) (by decide)
  have hg2 : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hSupp 2).mp hne) (by decide)
  have hg3 : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hSupp 3).mp hne) (by decide)
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hα4 hg1)
  rw [map_mul, eval_rename] at hx
  have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by funext i; fin_cases i <;> rfl
  rw [hmid] at hx
  have hxα : eval (midTriple x) (allDegAlpha Q) ≠ 0 := left_ne_zero_of_mul hx
  have hxg1 : eval x (clearedGradX Q (lagW3 1)) ≠ 0 := right_ne_zero_of_mul hx
  rw [eval_clearedGradX Q (lagW3 1) x hxα] at hxg1
  have hpd1_ne : eval (splitProfX Q x) (pderiv (lagW3 1) Q) ≠ 0 := right_ne_zero_of_mul hxg1
  have hpd_zero (q : Fin 4) (hq : clearedGradX Q (lagW3 q) = 0) :
      eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 := by
    have h := congrArg (MvPolynomial.eval x) hq
    rw [map_zero, eval_clearedGradX Q (lagW3 q) x hxα] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hxα)
  have hsum := sum_layer_pderiv_splitProfX_eq_wronskian hMA hΔ 2 hxα
  have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 2) =
      {lagW3 0, lagW3 1, lagW3 2, lagW3 3} := by decide
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    hpd_zero 0 hg0, hpd_zero 2 hg2, hpd_zero 3 hg3, zero_add, add_zero, add_zero] at hsum
  intro hW2
  have hev : eval (midTriple x) (wronskian2 Q) = 0 := by rw [hW2, map_zero]
  change eval (midTriple x) (allDegAlpha Q) ^ 2 * eval (splitProfX Q x) (pderiv (lagW3 1) Q) =
    eval x (allDegA Q) * eval (midTriple x) (wronskian2 Q) at hsum
  rw [hev, mul_zero] at hsum
  exact mul_ne_zero (pow_ne_zero 2 hxα) hpd1_ne hsum

/-- Any `F : MvPolynomial (Fin 3) K` independent of variables `0` and `1` is `liftVar2 p` for a
univariate polynomial `p : Polynomial K`. -/
private theorem eq_liftVar2_of_notMem_vars [Infinite K] {F : MvPolynomial (Fin 3) K}
    (h0 : (0 : Fin 3) ∉ F.vars) (h1 : (1 : Fin 3) ∉ F.vars) :
    ∃ p : Polynomial K, F = liftVar2 p := by
  let p : Polynomial K := polyInVar 2 (0 : Fin 3 → K) F
  refine ⟨p, ?_⟩
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun x _ ↦ ?_)
  rw [map_sub, eval_liftVar2, eval_polyInVar]
  refine sub_eq_zero.mpr (eval_congr_vars fun i hi ↦ ?_)
  fin_cases i
  · exact absurd hi h0
  · exact absurd hi h1
  · simp

private theorem eq_C_of_vars_empty [Infinite K] {F : MvPolynomial (Fin 3) K}
    (h0 : (0 : Fin 3) ∉ F.vars) (h1 : (1 : Fin 3) ∉ F.vars) (h2 : (2 : Fin 3) ∉ F.vars) :
    F = C (eval 0 F) := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun x _ ↦ ?_)
  rw [map_sub, eval_C]
  refine sub_eq_zero.mpr (eval_congr_vars fun i hi ↦ ?_)
  fin_cases i
  · exact absurd hi h0
  · exact absurd hi h1
  · exact absurd hi h2

/-- Transfer `ConstG0` after dividing out a common factor `g ≠ 0` from `(g * S, g * P)`. -/
private theorem constG0_of_mul_factor [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {d S₃ P₃ g S P : MvPolynomial (Fin 3) K}
    (hα : allDegAlpha Q ≠ 0) (hS3_ne : S₃ ≠ 0) (hg_ne : g ≠ 0) (hSP : S ≠ 0 ∨ P ≠ 0)
    (hα_eq : allDegAlpha Q = d * S₃) (hβ_eq : allDegBeta Q = -(d * P₃))
    (hS0 : (0 : Fin 3) ∉ S₃.vars) (hP0 : (0 : Fin 3) ∉ P₃.vars)
    (hG0 : ConstG0 Q (g * S) (g * P)) :
    ConstG0 Q S P := by
  refine ⟨hSP, fun g' t hαt ↦ ?_⟩
  have hS3_indep0 (a b c : K) : eval ![a, b, c] S₃ = eval ![0, b, c] S₃ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hS0
      · rfl
      · rfl
  have hP3_indep0 (a b c : K) : eval ![a, b, c] P₃ = eval ![0, b, c] P₃ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hP0
      · rfl
      · rfl
  -- Clear `S₃` on `NonTop4` and cancel `rename emb3 g ≠ 0` as a polynomial in `MvPolynomial NonTop4 K`!
  let emb3 : Fin 3 → NonTop4 := ![bSub, w1Sub 1, w2Sub 1 2 (by decide)]
  have hemb3_inj : Injective emb3 := by decide
  have hg_ren_ne : rename emb3 g ≠ 0 := fun h0 ↦
    hg_ne (MvPolynomial.rename_injective emb3 hemb3_inj (h0.trans (map_zero _).symm))
  have hS3_ren_ne : rename emb3 S₃ ≠ 0 := fun h0 ↦
    hS3_ne (MvPolynomial.rename_injective emb3 hemb3_inj (h0.trans (map_zero _).symm))
  have hdeg_s1 (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
      (rename s1Collapse4 R).degreeOf (w3Sub 0) ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 R (w3Sub 0)
      (fun u hu ↦ (show ∀ v : NonTop4, s1Collapse4 v = s1Collapse4 (w3Sub 0) ↔ v = w3Sub 0 by decide) u |>.mp hu)
    rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at h1
    exact h1.trans hR
  have hdegB := hdeg_s1 (topBSub Q) (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hdegA := hdeg_s1 (topASub Q) (degreeOf_topASub_le_one hMA (w3Sub 0))
  -- Cleared polynomial `F_cl : MvPolynomial NonTop4 K` for `S₃ * (S * B|_{𝒢₀} + P * A|_{𝒢₀})`:
  let B_cl : MvPolynomial NonTop4 K :=
    rename emb3 S₃ * evalZeroVar (w3Sub 0) (rename s1Collapse4 (topBSub Q)) +
    rename emb3 P₃ * pderiv (w3Sub 0) (rename s1Collapse4 (topBSub Q))
  let A_cl : MvPolynomial NonTop4 K :=
    rename emb3 S₃ * evalZeroVar (w3Sub 0) (rename s1Collapse4 (topASub Q)) +
    rename emb3 P₃ * pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q))
  let F_cl : MvPolynomial NonTop4 K := rename emb3 S * B_cl + rename emb3 P * A_cl
  have hF_cl_ev (v : NonTop4 → K) (hSv : eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] S₃ ≠ 0) :
      eval v F_cl = eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] S₃ *
        (eval ![v bSub, v (w1Sub 1), v (w2Sub 1 2 (by decide))] S *
            eval (update v (w3Sub 0) (eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] P₃ /
              eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] S₃)) (rename s1Collapse4 (topBSub Q)) +
          eval ![v bSub, v (w1Sub 1), v (w2Sub 1 2 (by decide))] P *
            eval (update v (w3Sub 0) (eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] P₃ /
              eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] S₃)) (rename s1Collapse4 (topASub Q))) := by
    have hc : v ∘ emb3 = ![v bSub, v (w1Sub 1), v (w2Sub 1 2 (by decide))] := by
      funext i; fin_cases i <;> rfl
    dsimp only [F_cl, B_cl, A_cl]
    rw [eval_update_linear hdegB, eval_update_linear hdegA]
    simp only [map_add, map_mul, eval_rename, hc, hS3_indep0, hP3_indep0]
    field_simp [hSv]
  -- Pick `t₀` slot `w3Sub 1` for `allDegAlpha(t₀, s, w) ≠ 0`!
  let embα : Fin 3 → NonTop4 := ![w3Sub 1, w1Sub 1, w2Sub 1 2 (by decide)]
  have hembα_inj : Injective embα := by decide
  have hα_ren_ne : rename embα (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective embα hembα_inj (h0.trans (map_zero _).symm))
  have hF_cl0 : F_cl = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hg_ren_ne hα_ren_ne) fun v hv ↦ ?_
    rw [map_mul, eval_rename, eval_rename] at hv
    have hc3 : v ∘ emb3 = ![v bSub, v (w1Sub 1), v (w2Sub 1 2 (by decide))] := by
      funext i; fin_cases i <;> rfl
    have hcα : v ∘ embα = ![v (w3Sub 1), v (w1Sub 1), v (w2Sub 1 2 (by decide))] := by
      funext i; fin_cases i <;> rfl
    have hgv : eval ![v bSub, v (w1Sub 1), v (w2Sub 1 2 (by decide))] g ≠ 0 := by
      rw [← hc3]; exact left_ne_zero_of_mul hv
    have hαv_ne : eval ![v (w3Sub 1), v (w1Sub 1), v (w2Sub 1 2 (by decide))] (allDegAlpha Q) ≠ 0 := by
      rw [← hcα]; exact right_ne_zero_of_mul hv
    have hαv := congrArg (MvPolynomial.eval ![v (w3Sub 1), v (w1Sub 1), v (w2Sub 1 2 (by decide))]) hα_eq
    have hβv := congrArg (MvPolynomial.eval ![v (w3Sub 1), v (w1Sub 1), v (w2Sub 1 2 (by decide))]) hβ_eq
    rw [map_mul, hS3_indep0] at hαv; rw [map_neg, map_mul, hP3_indep0] at hβv
    have hd_ev : eval ![v (w3Sub 1), v (w1Sub 1), v (w2Sub 1 2 (by decide))] d ≠ 0 :=
      left_ne_zero_of_mul (hαv ▸ hαv_ne)
    have hSv : eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] S₃ ≠ 0 :=
      right_ne_zero_of_mul (hαv ▸ hαv_ne)
    have hr_eq : -eval ![v (w3Sub 1), v (w1Sub 1), v (w2Sub 1 2 (by decide))] (allDegBeta Q) /
        eval ![v (w3Sub 1), v (w1Sub 1), v (w2Sub 1 2 (by decide))] (allDegAlpha Q) =
        eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] P₃ /
          eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] S₃ := by
      rw [hαv, hβv]; field_simp [hd_ev, hSv]
    have h := hG0.2 v (v (w3Sub 1)) hαv_ne
    dsimp only at h
    rw [map_mul, map_mul, hr_eq] at h
    have hrel : eval ![v bSub, v (w1Sub 1), v (w2Sub 1 2 (by decide))] S *
          eval (update v (w3Sub 0) (eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] P₃ /
            eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] S₃)) (rename s1Collapse4 (topBSub Q)) +
        eval ![v bSub, v (w1Sub 1), v (w2Sub 1 2 (by decide))] P *
          eval (update v (w3Sub 0) (eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] P₃ /
            eval ![0, v (w1Sub 1), v (w2Sub 1 2 (by decide))] S₃)) (rename s1Collapse4 (topASub Q)) = 0 :=
      (mul_eq_zero.mp (by linear_combination h)).resolve_left hgv
    rw [hF_cl_ev v hSv, hrel, mul_zero]
  have hαv := congrArg (MvPolynomial.eval ![t, g' (w1Sub 1), g' (w2Sub 1 2 (by decide))]) hα_eq
  have hβv := congrArg (MvPolynomial.eval ![t, g' (w1Sub 1), g' (w2Sub 1 2 (by decide))]) hβ_eq
  rw [map_mul, hS3_indep0] at hαv; rw [map_neg, map_mul, hP3_indep0] at hβv
  have hd_ev : eval ![t, g' (w1Sub 1), g' (w2Sub 1 2 (by decide))] d ≠ 0 :=
    left_ne_zero_of_mul (hαv ▸ hαt)
  have hSg' : eval ![0, g' (w1Sub 1), g' (w2Sub 1 2 (by decide))] S₃ ≠ 0 :=
    right_ne_zero_of_mul (hαv ▸ hαt)
  have hr_eq : -eval ![t, g' (w1Sub 1), g' (w2Sub 1 2 (by decide))] (allDegBeta Q) /
      eval ![t, g' (w1Sub 1), g' (w2Sub 1 2 (by decide))] (allDegAlpha Q) =
      eval ![0, g' (w1Sub 1), g' (w2Sub 1 2 (by decide))] P₃ /
        eval ![0, g' (w1Sub 1), g' (w2Sub 1 2 (by decide))] S₃ := by
    rw [hαv, hβv]; field_simp [hd_ev, hSg']
  dsimp only
  rw [hr_eq]
  have hev := congrArg (MvPolynomial.eval g') hF_cl0
  rw [map_zero, hF_cl_ev g' hSg'] at hev
  exact (mul_eq_zero.mp hev).resolve_left hSg'

-- ============================================================================
-- Shared `S₁` & `S₂` `mobius_root_kill` Engines (`W_{l₀}|_{TP}(w,v,v) = 0` and `(w,w,v) = 0`)
-- ============================================================================

omit [Field K] in
private theorem s1LowerMap_to_tp_eval (x₀ x₁ x₂ l₀ w v : K) :
    (![x₀, x₁, x₂, l₀, x₁, x₂, v, w] : Fin 8 → K) ∘ s1LowerMap =
      fun u : NonTop4 ↦
        if Cube.weight u.1 = 0 then x₀
        else if Cube.weight u.1 = 1 then x₁
        else if Cube.weight u.1 = 2 then x₂
        else (![l₀, w, v, v] : Fin 4 → K) (GlobalO1LevelIdeal.lagW3Idx u.1) := by
  funext u; dsimp only [Function.comp_apply]
  have hcases := (show ∀ t : NonTop4,
    (Cube.weight t.1 = 0 ∧ s1LowerMap t = 0) ∨
    (Cube.weight t.1 = 1 ∧ (s1LowerMap t = 1 ∨ s1LowerMap t = 4)) ∨
    (Cube.weight t.1 = 2 ∧ (s1LowerMap t = 2 ∨ s1LowerMap t = 5)) ∨
    (t = w3Sub 0 ∧ s1LowerMap t = 3) ∨
    (t = w3Sub 1 ∧ s1LowerMap t = 7) ∨
    (t = w3Sub 2 ∧ s1LowerMap t = 6) ∨
    (t = w3Sub 3 ∧ s1LowerMap t = 6) by decide) u
  rcases hcases with ⟨h0, hs⟩ | ⟨h1, hs | hs⟩ | ⟨h2, hs | hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · simp [h0, hs]
  · simp [h1, hs]
  · simp [h1, hs]
  · simp [h2, hs]
  · simp [h2, hs]
  · simp [hs, show Cube.weight (w3Sub 0).1 = 3 by decide,
      show GlobalO1LevelIdeal.lagW3Idx (w3Sub 0).1 = 0 by decide]
  · simp [hs, show Cube.weight (w3Sub 1).1 = 3 by decide,
      show GlobalO1LevelIdeal.lagW3Idx (w3Sub 1).1 = 1 by decide]
  · simp [hs, show Cube.weight (w3Sub 2).1 = 3 by decide,
      show GlobalO1LevelIdeal.lagW3Idx (w3Sub 2).1 = 2 by decide]
  · simp [hs, show Cube.weight (w3Sub 3).1 = 3 by decide,
      show GlobalO1LevelIdeal.lagW3Idx (w3Sub 3).1 = 3 by decide]

omit [Field K] in
private theorem s2LowerMap_to_tp_eval (x₀ x₁ x₂ l₀ w v : K) :
    (![x₀, x₁, x₂, l₀, x₁, x₂, v, w] : Fin 8 → K) ∘ s2LowerMap =
      fun u : NonTop4 ↦
        if Cube.weight u.1 = 0 then x₀
        else if Cube.weight u.1 = 1 then x₁
        else if Cube.weight u.1 = 2 then x₂
        else (![l₀, w, w, v] : Fin 4 → K) (GlobalO1LevelIdeal.lagW3Idx u.1) := by
  funext u; dsimp only [Function.comp_apply]
  have hcases := (show ∀ t : NonTop4,
    (Cube.weight t.1 = 0 ∧ s2LowerMap t = 0) ∨
    (Cube.weight t.1 = 1 ∧ (s2LowerMap t = 1 ∨ s2LowerMap t = 4)) ∨
    (Cube.weight t.1 = 2 ∧ (s2LowerMap t = 2 ∨ s2LowerMap t = 5)) ∨
    (t = w3Sub 0 ∧ s2LowerMap t = 3) ∨
    (t = w3Sub 1 ∧ s2LowerMap t = 7) ∨
    (t = w3Sub 2 ∧ s2LowerMap t = 7) ∨
    (t = w3Sub 3 ∧ s2LowerMap t = 6) by decide) u
  rcases hcases with ⟨h0, hs⟩ | ⟨h1, hs | hs⟩ | ⟨h2, hs | hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · simp [h0, hs]
  · simp [h1, hs]
  · simp [h1, hs]
  · simp [h2, hs]
  · simp [h2, hs]
  · simp [hs, show Cube.weight (w3Sub 0).1 = 3 by decide,
      show GlobalO1LevelIdeal.lagW3Idx (w3Sub 0).1 = 0 by decide]
  · simp [hs, show Cube.weight (w3Sub 1).1 = 3 by decide,
      show GlobalO1LevelIdeal.lagW3Idx (w3Sub 1).1 = 1 by decide]
  · simp [hs, show Cube.weight (w3Sub 2).1 = 3 by decide,
      show GlobalO1LevelIdeal.lagW3Idx (w3Sub 2).1 = 2 by decide]
  · simp [hs, show Cube.weight (w3Sub 3).1 = 3 by decide,
      show GlobalO1LevelIdeal.lagW3Idx (w3Sub 3).1 = 3 by decide]

private theorem s1Upper_fin5_map : ∀ u : NonTop4, Cube.weight u.1 ≤ 2 →
    s1UpperDirectMap u = 4 ∨ s1UpperDirectMap u = 5 ∨ s1UpperDirectMap u = 6 ∨ s1UpperDirectMap u = 7 := by
  decide

private theorem s2Upper_fin5_map : ∀ u : NonTop4, Cube.weight u.1 ≤ 2 →
    s2UpperDirectMap u = 4 ∨ s2UpperDirectMap u = 5 ∨ s2UpperDirectMap u = 6 ∨ s2UpperDirectMap u = 7 := by
  decide

/-- **`S₁` Möbius Root Kill:** Given ANY nonzero `F : MvPolynomial (Fin 5) K` in `(b, s, v, w; z)`
such that `F(x 4, x 5, x 6, x 7; z**(x)) = 0` for all `x : Fin 8 → K` with `A(x ∘ s1LowerMap) ≠ 0`,
varying `x₃` (`3 : Fin 8`, unique slot `w3Sub 0` of `s1LowerMap`) kills `W_{l₀}(L**) = 0`,
hence `W_{l₀}|_{TP}(w, v, v) = 0`! -/
private theorem tp_wvv_eq_zero_of_s1_poly_kill [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0)
    {F : MvPolynomial (Fin 5) K} (hF_ne : F ≠ 0)
    (hvan : ∀ x : Fin 8 → K, eval (x ∘ s1LowerMap) (topASub Q) ≠ 0 →
      eval ![x 4, x 5, x 6, x 7,
        -eval (x ∘ s1LowerMap) (topBSub Q) / eval (x ∘ s1LowerMap) (topASub Q)] F = 0) :
    ∀ x₀ x₁ x₂ l₀ w v : K,
      eval (fun u : NonTop4 ↦
        if Cube.weight u.1 = 0 then x₀
        else if Cube.weight u.1 = 1 then x₁
        else if Cube.weight u.1 = 2 then x₂
        else (![l₀, w, v, v] : Fin 4 → K) (GlobalO1LevelIdeal.lagW3Idx u.1))
        (wronskianSub Q (w3Sub 0)) = 0 := by
  have hA_wLow : rename wLowCollapse (topASub Q) ≠ 0 := wLowA_ne_of_allDegAlpha_ne hMA hα
  have hA_L_ne : rename s1LowerMap (topASub Q) ≠ 0 := fun h0 ↦ hA_wLow <| by
    have hcomp : wLowCollapse = (![0, 1, 2, 3, 1, 2, 3, 3] : Fin 8 → Fin 4) ∘ s1LowerMap :=
      funext fun u ↦ (s1LowerMap_layer u).symm
    rw [hcomp, ← rename_rename, h0, map_zero]
  obtain ⟨y₀, hy₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hF_ne
  let z₀ : K := y₀ 4
  let F_at_z0 : MvPolynomial (Fin 8) K := MvPolynomial.aeval ![X 4, X 5, X 6, X 7, C z₀] F
  have hFz0_ne : F_at_z0 ≠ 0 := fun h0 ↦ hy₀ <| by
    have hev := congrArg (MvPolynomial.eval ![0, 0, 0, 0, y₀ 0, y₀ 1, y₀ 2, y₀ 3]) h0
    rw [map_zero, eval_aeval_eq_pk] at hev
    have hf : (fun i : Fin 5 ↦ eval ![0, 0, 0, 0, y₀ 0, y₀ 1, y₀ 2, y₀ 3] (![X 4, X 5, X 6, X 7, C z₀] i)) = y₀ := by
      funext i; fin_cases i <;> simp [z₀]
    rwa [hf] at hev
  have hW_s1_0 : rename s1LowerMap (wronskianSub Q (w3Sub 0)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hA_L_ne hFz0_ne) fun x hx ↦ ?_
    rw [map_mul, eval_rename] at hx
    have hAx : eval (x ∘ s1LowerMap) (topASub Q) ≠ 0 := left_ne_zero_of_mul hx
    have hFx : eval x F_at_z0 ≠ 0 := right_ne_zero_of_mul hx
    let Pz : Polynomial K := polyInVar 4 ![x 4, x 5, x 6, x 7, 0] F
    have hPz_ne : Pz ≠ 0 := fun h0 ↦ hFx <| by
      have hev := congrArg (fun p : Polynomial K ↦ p.eval z₀) h0
      rw [Polynomial.eval_zero, eval_polyInVar] at hev
      dsimp only [F_at_z0]; rw [eval_aeval_eq_pk]
      have hf : (fun i : Fin 5 ↦ eval x (![X 4, X 5, X 6, X 7, C z₀] i)) =
          update ![x 4, x 5, x 6, x 7, 0] 4 z₀ := by
        funext i; fin_cases i <;> simp
      rwa [hf]
    let g := x ∘ s1LowerMap
    have hupd_g (t : K) : update x 3 t ∘ s1LowerMap = update g (w3Sub 0) t := by
      funext u; dsimp only [Function.comp_apply, g]
      by_cases hu : u = w3Sub 0
      · subst hu; rw [update_self, (s1LowerMap_w3Sub0_uniq (w3Sub 0)).mpr rfl, update_self]
      · have hne : s1LowerMap u ≠ 3 := fun h ↦ hu ((s1LowerMap_w3Sub0_uniq u).mp h)
        rw [update_of_ne hne, update_of_ne hu]; rfl
    have ha_nz : eval g (evalZeroVar (w3Sub 0) (topASub Q)) ≠ 0 ∨
        eval g (pderiv (w3Sub 0) (topASub Q)) ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hlin := eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 0)) g (g (w3Sub 0))
      rw [update_eq_self, hboth.1, hboth.2] at hlin
      exact hAx (by linear_combination hlin)
    have hdet0 := mobius_root_kill hPz_ne
      (a₀ := eval g (evalZeroVar (w3Sub 0) (topASub Q)))
      (a₁ := eval g (pderiv (w3Sub 0) (topASub Q)))
      (b₀ := eval g (evalZeroVar (w3Sub 0) (topBSub Q)))
      (b₁ := eval g (pderiv (w3Sub 0) (topBSub Q)))
      ha_nz fun t hdt ↦ by
      have hAt : eval (update x 3 t ∘ s1LowerMap) (topASub Q) ≠ 0 := by
        rw [hupd_g t, eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 0))]
        exact hdt
      have hBt : eval (update x 3 t ∘ s1LowerMap) (topBSub Q) =
          eval g (evalZeroVar (w3Sub 0) (topBSub Q)) + t * eval g (pderiv (w3Sub 0) (topBSub Q)) := by
        rw [hupd_g t, eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub 0))]
      have hAt_eq : eval (update x 3 t ∘ s1LowerMap) (topASub Q) =
          eval g (evalZeroVar (w3Sub 0) (topASub Q)) + t * eval g (pderiv (w3Sub 0) (topASub Q)) := by
        rw [hupd_g t, eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 0))]
      have hv := hvan (update x 3 t) hAt
      rw [hBt, hAt_eq] at hv
      have h4 : update x 3 t 4 = x 4 := update_of_ne (by decide) t x
      have h5 : update x 3 t 5 = x 5 := update_of_ne (by decide) t x
      have h6 : update x 3 t 6 = x 6 := update_of_ne (by decide) t x
      have h7 : update x 3 t 7 = x 7 := update_of_ne (by decide) t x
      rw [h4, h5, h6, h7] at hv
      rw [eval_polyInVar]
      have hvec : update ![x 4, x 5, x 6, x 7, 0] 4
          (-(eval g (evalZeroVar (w3Sub 0) (topBSub Q)) + t * eval g (pderiv (w3Sub 0) (topBSub Q))) /
            (eval g (evalZeroVar (w3Sub 0) (topASub Q)) + t * eval g (pderiv (w3Sub 0) (topASub Q)))) =
          ![x 4, x 5, x 6, x 7,
            -(eval g (evalZeroVar (w3Sub 0) (topBSub Q)) + t * eval g (pderiv (w3Sub 0) (topBSub Q))) /
              (eval g (evalZeroVar (w3Sub 0) (topASub Q)) + t * eval g (pderiv (w3Sub 0) (topASub Q)))] := by
        funext i; fin_cases i <;> rfl
      rw [hvec]; exact hv
    rw [eval_rename]
    change eval g (wronskianSub Q (w3Sub 0)) = 0
    unfold wronskianSub
    have hlinA := congrArg (MvPolynomial.eval g) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)))
    have hlinB := congrArg (MvPolynomial.eval g) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0)))
    simp only [map_sub, map_add, map_mul, eval_X] at hlinA hlinB ⊢
    linear_combination eval g (pderiv (w3Sub 0) (topASub Q)) * hlinB -
      eval g (pderiv (w3Sub 0) (topBSub Q)) * hlinA + hdet0
  intro x₀ x₁ x₂ l₀ w v
  have hev := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, l₀, x₁, x₂, v, w]) hW_s1_0
  rwa [map_zero, eval_rename, s1LowerMap_to_tp_eval] at hev

/-- **`S₂` Möbius Root Kill:** Twin of `tp_wvv_eq_zero_of_s1_poly_kill` on `S₂`, yielding
`W_{l₀}|_{TP}(w, w, v) = 0`! -/
private theorem tp_wwv_eq_zero_of_s2_poly_kill [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0)
    {F : MvPolynomial (Fin 5) K} (hF_ne : F ≠ 0)
    (hvan : ∀ x : Fin 8 → K, eval (x ∘ s2LowerMap) (topASub Q) ≠ 0 →
      eval ![x 4, x 5, x 6, x 7,
        -eval (x ∘ s2LowerMap) (topBSub Q) / eval (x ∘ s2LowerMap) (topASub Q)] F = 0) :
    ∀ x₀ x₁ x₂ l₀ w v : K,
      eval (fun u : NonTop4 ↦
        if Cube.weight u.1 = 0 then x₀
        else if Cube.weight u.1 = 1 then x₁
        else if Cube.weight u.1 = 2 then x₂
        else (![l₀, w, w, v] : Fin 4 → K) (GlobalO1LevelIdeal.lagW3Idx u.1))
        (wronskianSub Q (w3Sub 0)) = 0 := by
  have hA_wLow : rename wLowCollapse (topASub Q) ≠ 0 := wLowA_ne_of_allDegAlpha_ne hMA hα
  have hA_L_ne : rename s2LowerMap (topASub Q) ≠ 0 := fun h0 ↦ hA_wLow <| by
    have hcomp : wLowCollapse = (![0, 1, 2, 3, 1, 2, 3, 3] : Fin 8 → Fin 4) ∘ s2LowerMap :=
      funext fun u ↦ (s2LowerMap_layer u).symm
    rw [hcomp, ← rename_rename, h0, map_zero]
  obtain ⟨y₀, hy₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hF_ne
  let z₀ : K := y₀ 4
  let F_at_z0 : MvPolynomial (Fin 8) K := MvPolynomial.aeval ![X 4, X 5, X 6, X 7, C z₀] F
  have hFz0_ne : F_at_z0 ≠ 0 := fun h0 ↦ hy₀ <| by
    have hev := congrArg (MvPolynomial.eval ![0, 0, 0, 0, y₀ 0, y₀ 1, y₀ 2, y₀ 3]) h0
    rw [map_zero, eval_aeval_eq_pk] at hev
    have hf : (fun i : Fin 5 ↦ eval ![0, 0, 0, 0, y₀ 0, y₀ 1, y₀ 2, y₀ 3] (![X 4, X 5, X 6, X 7, C z₀] i)) = y₀ := by
      funext i; fin_cases i <;> simp [z₀]
    rwa [hf] at hev
  have hW_s2_0 : rename s2LowerMap (wronskianSub Q (w3Sub 0)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hA_L_ne hFz0_ne) fun x hx ↦ ?_
    rw [map_mul, eval_rename] at hx
    have hAx : eval (x ∘ s2LowerMap) (topASub Q) ≠ 0 := left_ne_zero_of_mul hx
    have hFx : eval x F_at_z0 ≠ 0 := right_ne_zero_of_mul hx
    let Pz : Polynomial K := polyInVar 4 ![x 4, x 5, x 6, x 7, 0] F
    have hPz_ne : Pz ≠ 0 := fun h0 ↦ hFx <| by
      have hev := congrArg (fun p : Polynomial K ↦ p.eval z₀) h0
      rw [Polynomial.eval_zero, eval_polyInVar] at hev
      dsimp only [F_at_z0]; rw [eval_aeval_eq_pk]
      have hf : (fun i : Fin 5 ↦ eval x (![X 4, X 5, X 6, X 7, C z₀] i)) =
          update ![x 4, x 5, x 6, x 7, 0] 4 z₀ := by
        funext i; fin_cases i <;> simp
      rwa [hf]
    let g := x ∘ s2LowerMap
    have hupd_g (t : K) : update x 3 t ∘ s2LowerMap = update g (w3Sub 0) t := by
      funext u; dsimp only [Function.comp_apply, g]
      by_cases hu : u = w3Sub 0
      · subst hu; rw [update_self, (s2LowerMap_w3Sub0_uniq (w3Sub 0)).mpr rfl, update_self]
      · have hne : s2LowerMap u ≠ 3 := fun h ↦ hu ((s2LowerMap_w3Sub0_uniq u).mp h)
        rw [update_of_ne hne, update_of_ne hu]; rfl
    have ha_nz : eval g (evalZeroVar (w3Sub 0) (topASub Q)) ≠ 0 ∨
        eval g (pderiv (w3Sub 0) (topASub Q)) ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hlin := eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 0)) g (g (w3Sub 0))
      rw [update_eq_self, hboth.1, hboth.2] at hlin
      exact hAx (by linear_combination hlin)
    have hdet0 := mobius_root_kill hPz_ne
      (a₀ := eval g (evalZeroVar (w3Sub 0) (topASub Q)))
      (a₁ := eval g (pderiv (w3Sub 0) (topASub Q)))
      (b₀ := eval g (evalZeroVar (w3Sub 0) (topBSub Q)))
      (b₁ := eval g (pderiv (w3Sub 0) (topBSub Q)))
      ha_nz fun t hdt ↦ by
      have hAt : eval (update x 3 t ∘ s2LowerMap) (topASub Q) ≠ 0 := by
        rw [hupd_g t, eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 0))]
        exact hdt
      have hBt : eval (update x 3 t ∘ s2LowerMap) (topBSub Q) =
          eval g (evalZeroVar (w3Sub 0) (topBSub Q)) + t * eval g (pderiv (w3Sub 0) (topBSub Q)) := by
        rw [hupd_g t, eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub 0))]
      have hAt_eq : eval (update x 3 t ∘ s2LowerMap) (topASub Q) =
          eval g (evalZeroVar (w3Sub 0) (topASub Q)) + t * eval g (pderiv (w3Sub 0) (topASub Q)) := by
        rw [hupd_g t, eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 0))]
      have hv := hvan (update x 3 t) hAt
      rw [hBt, hAt_eq] at hv
      have h4 : update x 3 t 4 = x 4 := update_of_ne (by decide) t x
      have h5 : update x 3 t 5 = x 5 := update_of_ne (by decide) t x
      have h6 : update x 3 t 6 = x 6 := update_of_ne (by decide) t x
      have h7 : update x 3 t 7 = x 7 := update_of_ne (by decide) t x
      rw [h4, h5, h6, h7] at hv
      rw [eval_polyInVar]
      have hvec : update ![x 4, x 5, x 6, x 7, 0] 4
          (-(eval g (evalZeroVar (w3Sub 0) (topBSub Q)) + t * eval g (pderiv (w3Sub 0) (topBSub Q))) /
            (eval g (evalZeroVar (w3Sub 0) (topASub Q)) + t * eval g (pderiv (w3Sub 0) (topASub Q)))) =
          ![x 4, x 5, x 6, x 7,
            -(eval g (evalZeroVar (w3Sub 0) (topBSub Q)) + t * eval g (pderiv (w3Sub 0) (topBSub Q))) /
              (eval g (evalZeroVar (w3Sub 0) (topASub Q)) + t * eval g (pderiv (w3Sub 0) (topASub Q)))] := by
        funext i; fin_cases i <;> rfl
      rw [hvec]; exact hv
    rw [eval_rename]
    change eval g (wronskianSub Q (w3Sub 0)) = 0
    unfold wronskianSub
    have hlinA := congrArg (MvPolynomial.eval g) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)))
    have hlinB := congrArg (MvPolynomial.eval g) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0)))
    simp only [map_sub, map_add, map_mul, eval_X] at hlinA hlinB ⊢
    linear_combination eval g (pderiv (w3Sub 0) (topASub Q)) * hlinB -
      eval g (pderiv (w3Sub 0) (topBSub Q)) * hlinA + hdet0
  intro x₀ x₁ x₂ l₀ w v
  have hev := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, l₀, x₁, x₂, v, w]) hW_s2_0
  rwa [map_zero, eval_rename, s2LowerMap_to_tp_eval] at hev

/-- Helper: map `NonTop4 → Fin 5` representing `(Y|_{S₁}; z, z, z, z)` in variables `(b, s, v, w; z)`. -/
private def s1UpperFin5Map (u : NonTop4) : Fin 5 :=
  if Cube.weight u.1 ≤ 2 then
    if s1UpperDirectMap u = 4 then 0
    else if s1UpperDirectMap u = 5 then 1
    else if s1UpperDirectMap u = 6 then 2
    else 3
  else 4

/-- Helper: map `NonTop4 → Fin 5` representing `(Y|_{S₂}; z, z, z, z)` in variables `(b, s, v, w; z)`. -/
private def s2UpperFin5Map (u : NonTop4) : Fin 5 :=
  if Cube.weight u.1 ≤ 2 then
    if s2UpperDirectMap u = 4 then 0
    else if s2UpperDirectMap u = 5 then 1
    else if s2UpperDirectMap u = 6 then 2
    else 3
  else 4

omit [Field K] in
private theorem s1UpperFin5_eval (x : Fin 8 → K) (z : K) :
    (![x 4, x 5, x 6, x 7, z] : Fin 5 → K) ∘ s1UpperFin5Map =
      fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then x (s1UpperDirectMap u) else z := by
  funext u; dsimp only [Function.comp_apply, s1UpperFin5Map]
  by_cases hle : Cube.weight u.1 ≤ 2
  · simp only [hle, ↓reduceIte]
    rcases s1Upper_fin5_map u hle with h | h | h | h <;> simp [h]
  · simp [hle]

omit [Field K] in
private theorem s2UpperFin5_eval (x : Fin 8 → K) (z : K) :
    (![x 4, x 5, x 6, x 7, z] : Fin 5 → K) ∘ s2UpperFin5Map =
      fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then x (s2UpperDirectMap u) else z := by
  funext u; dsimp only [Function.comp_apply, s2UpperFin5Map]
  by_cases hle : Cube.weight u.1 ≤ 2
  · simp only [hle, ↓reduceIte]
    rcases s2Upper_fin5_map u hle with h | h | h | h <;> simp [h]
  · simp [hle]

private theorem s1UpperFin5_vw_eq_wLow : ∀ u : NonTop4,
    (![(0 : Fin 4), 1, 2, 2, 3] : Fin 5 → Fin 4) (s1UpperFin5Map u) = wLowCollapse u := by decide

private theorem s2UpperFin5_vw_eq_wLow : ∀ u : NonTop4,
    (![(0 : Fin 4), 1, 2, 2, 3] : Fin 5 → Fin 4) (s2UpperFin5Map u) = wLowCollapse u := by decide

/-- **Unified Constant-Ratio Kill (Theorems 1A + 1B):**
Excludes `ConstG0 Q (C s₀) (C p₀)` for ANY `(s₀, p₀) ≠ (0, 0)` (covering BOTH polar `s₀ = 0, p₀ = 1`
and constant scalar `s₀ = 1, p₀ = k`) under `AllDegCandidate Q`, `SingW3SuppEq Q {1}`, `wronskian0 Q = 0`,
and `¬ InactiveLagHessZero Q`! -/
theorem false_of_const_SP_G0 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hSupp : SingW3SuppEq Q {1})
    (hH_ne : ¬ InactiveLagHessZero Q)
    {s₀ p₀ : K} (hsp : s₀ ≠ 0 ∨ p₀ ≠ 0)
    (hG0 : ConstG0 Q (C s₀) (C p₀)) :
    False := by
  have hMA := hC.multiAffine
  have hg1 : clearedGradX Q (lagW3 1) ≠ 0 := (hSupp 1).mpr (by simp)
  have hg0 : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne; exact absurd ((hSupp 0).mp hne) (by decide)
  have hg2 : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hSupp 2).mp hne) (by decide)
  have hg3 : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hSupp 3).mp hne) (by decide)
  have hWy1_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 1)) ≠ 0 := by
    have hwLow := wLowWronskian_ne_of_clearedGradX_ne hMA hα hΔ (w3Sub 1) hg1
    intro h0; apply hwLow
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
      funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, h0, map_zero]
  have hWy0_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0 :=
    s1Alive_y0_of_s1Alive_y1 hC hWy1_s1
  obtain ⟨d, S₃, P₃, hd_ne, hS3_ne, hα_eq, hβ_eq, hcop3, hS0, hP0⟩ :=
    exists_coprime_SP_of_wronskian0_pk hα hW0
  have hW2_ne : wronskian2 Q ≠ 0 := wronskian2_ne_zero_of_singW3Supp_1_pk hMA hα hΔ hSupp
  have hS3_indep0 (a b c : K) : eval ![a, b, c] S₃ = eval ![0, b, c] S₃ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hS0
      · rfl
      · rfl
  have hP3_indep0 (a b c : K) : eval ![a, b, c] P₃ = eval ![0, b, c] P₃ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hP0
      · rfl
      · rfl
  -- Non-degeneracy: `p₀ * S₃ - s₀ * P₃ ≠ 0` (else `S₃ = 0` or `wronskian2 Q = 0`)!
  have hcomb_ne : C p₀ * S₃ - C s₀ * P₃ ≠ 0 := by
    intro h0
    by_cases hs : s₀ = 0
    · have hp : p₀ ≠ 0 := hsp.resolve_left (not_not.mpr hs)
      rw [hs, map_zero, zero_mul, sub_zero] at h0
      exact hS3_ne ((mul_eq_zero.mp h0).resolve_left (C_ne_zero.mpr hp))
    · apply hW2_ne
      have hP_eq : P₃ = C (p₀ / s₀) * S₃ := by
        have h1 : C s₀ * P₃ = C p₀ * S₃ := (sub_eq_zero.mp h0).symm
        calc P₃ = C (s₀⁻¹) * (C s₀ * P₃) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul]
          _ = C (s₀⁻¹) * (C p₀ * S₃) := by rw [h1]
          _ = C (p₀ / s₀) * S₃ := by rw [← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm s₀⁻¹ p₀]
      unfold wronskian2
      rw [hα_eq, hβ_eq, hP_eq, map_neg, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
        pderiv_C]
      simp only [smul_eq_mul]; ring
  have hnondeg : ∃ x₂ z : K, (Polynomial.C p₀).eval x₂ * eval ![0, x₂, z] S₃ -
      (Polynomial.C s₀).eval x₂ * eval ![0, x₂, z] P₃ ≠ 0 := by
    obtain ⟨v, hv⟩ := CubeType.exists_eval_ne_zero_iff.mpr hcomb_ne
    refine ⟨v 1, v 2, ?_⟩
    have hv_eq : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    rw [hv_eq, map_sub, map_mul, map_mul, eval_C, eval_C, hS3_indep0, hP3_indep0] at hv
    simpa [Polynomial.eval_C] using hv
  -- Check `C s₀ * B_layer + C p₀ * A_layer ≠ 0` (at `v = w`, both `S₁` and `S₂` equal-lag polynomials restrict to it!)
  have hlayer_ne : C s₀ * rename wLowCollapse (topBSub Q) + C p₀ * rename wLowCollapse (topASub Q) ≠ 0 := by
    intro h0
    have hA_wLow : rename wLowCollapse (topASub Q) ≠ 0 := wLowA_ne_of_allDegAlpha_ne hMA hα
    have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h ↦
      hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h.trans (map_zero _).symm))
    have hcomb4 : rename (Fin.succ : Fin 3 → Fin 4) (C p₀ * S₃ - C s₀ * P₃) ≠ 0 := fun h ↦
      hcomb_ne (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h.trans (map_zero _).symm))
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr
      (mul_ne_zero (mul_ne_zero hα4 hA_wLow) hcomb4)
    rw [map_mul, map_mul] at hx
    have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by funext i; fin_cases i <;> rfl
    have hx_eq : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    have hm : midTriple x = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    have hxα : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by
      have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
      rwa [eval_rename, hmid] at h1
    have hxA : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) ≠ 0 := by
      have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
      rwa [hx_eq, eval_rename_wLowCollapse] at h1
    have hxC : p₀ * eval ![0, x 2, x 3] S₃ - s₀ * eval ![0, x 2, x 3] P₃ ≠ 0 := by
      have h1 := right_ne_zero_of_mul hx
      rwa [eval_rename, hmid, hm, map_sub, map_mul, map_mul, eval_C, eval_C, hS3_indep0, hP3_indep0] at h1
    have hax := axis_linear_eq_zero hMA hΔ hα hα_eq hβ_eq hS0 hP0 0 hg0 (x 0) (x 1) (x 2) (x 3) (x 3)
    have hself : update (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (w3Sub 0) (x 3) =
        wLowNonTop (x 0) (x 1) (x 2) (x 3) := by
      have hqval : wLowNonTop (x 0) (x 1) (x 2) (x 3) (w3Sub 0) = x 3 := by
        unfold wLowNonTop wLowCollapse; simp [show Cube.weight (w3Sub 0).1 = 3 by decide]
      conv_lhs => arg 3; rw [← hqval]
      exact update_eq_self _ _
    rw [hself] at hax
    have hev0 := congrArg (MvPolynomial.eval ![x 0, x 1, x 2, x 3]) h0
    rw [map_zero, map_add, map_mul, map_mul, eval_C, eval_C,
      eval_rename_wLowCollapse, eval_rename_wLowCollapse] at hev0
    have hprod : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) *
        (p₀ * eval ![0, x 2, x 3] S₃ - s₀ * eval ![0, x 2, x 3] P₃) = 0 := by
      linear_combination eval ![0, x 2, x 3] S₃ * hev0 - s₀ * hax
    exact mul_ne_zero hxA hxC hprod
  -- Step 1–2 (`S₁`): `W_{l₀}|_{TP}(w, v, v) = 0`!
  let F₁ : MvPolynomial (Fin 5) K :=
    C s₀ * rename s1UpperFin5Map (topBSub Q) + C p₀ * rename s1UpperFin5Map (topASub Q)
  have hF₁_ne : F₁ ≠ 0 := fun h0 ↦ hlayer_ne <| by
    have h1 := congrArg (rename (![(0 : Fin 4), 1, 2, 2, 3] : Fin 5 → Fin 4)) h0
    rw [map_zero, map_add, map_mul, map_mul, rename_C, rename_C, rename_rename, rename_rename] at h1
    have hc : (![(0 : Fin 4), 1, 2, 2, 3] : Fin 5 → Fin 4) ∘ s1UpperFin5Map = wLowCollapse :=
      funext s1UpperFin5_vw_eq_wLow
    rwa [hc] at h1
  have hW_wvv := tp_wvv_eq_zero_of_s1_poly_kill hMA hα hF₁_ne fun x hAx ↦ by
    have h := s1Spec_eval_eq_zero hC hα hΔ hS3_ne hα_eq hβ_eq hS0 hP0 hg0 hG0 hWy0_s1 hWy1_s1 x hAx
    dsimp only [F₁]
    rw [map_add, map_mul, map_mul, eval_C, eval_C, eval_rename, eval_rename, s1UpperFin5_eval]
    simpa [eval_C] using h
  -- Step 2b: `l₃` alive on `Fam₀`!
  have hWy3_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 3)) ≠ 0 :=
    s1Alive_y3_of_tp_wvv_of_hNe hMA hα hΔ hg0 hg2 hg3 hH_ne hW_wvv
  -- Step 3–4 (`S₂`): `W_{l₀}|_{TP}(w, w, v) = 0`!
  let F₂ : MvPolynomial (Fin 5) K :=
    C s₀ * rename s2UpperFin5Map (topBSub Q) + C p₀ * rename s2UpperFin5Map (topASub Q)
  have hF₂_ne : F₂ ≠ 0 := fun h0 ↦ hlayer_ne <| by
    have h1 := congrArg (rename (![(0 : Fin 4), 1, 2, 2, 3] : Fin 5 → Fin 4)) h0
    rw [map_zero, map_add, map_mul, map_mul, rename_C, rename_C, rename_rename, rename_rename] at h1
    have hc : (![(0 : Fin 4), 1, 2, 2, 3] : Fin 5 → Fin 4) ∘ s2UpperFin5Map = wLowCollapse :=
      funext s2UpperFin5_vw_eq_wLow
    rwa [hc] at h1
  have hW_wwv := tp_wwv_eq_zero_of_s2_poly_kill hMA hα hF₂_ne fun x hAx ↦ by
    have h := s2Spec_eval_eq_zero hC hα hΔ hS3_ne hα_eq hβ_eq hS0 hP0 hg3 hG0 hWy0_s1 hWy3_s1 x hAx
    dsimp only [F₂]
    rw [map_add, map_mul, map_mul, eval_C, eval_C, eval_rename, eval_rename, s2UpperFin5_eval]
    simpa [eval_C] using h
  -- Step 5: Multiaffine finish against **Theorem TP0**!
  have hG0_lift : ConstG0 Q (liftVar2 (Polynomial.C s₀)) (liftVar2 (Polynomial.C p₀)) := by
    have hc1 : liftVar2 (Polynomial.C s₀) = C s₀ := by simp [liftVar2, MvPolynomial.algebraMap_eq]
    have hc2 : liftVar2 (Polynomial.C p₀) = C p₀ := by simp [liftVar2, MvPolynomial.algebraMap_eq]
    rwa [hc1, hc2]
  exact false_of_tp_wvv_and_wwv_of_constKw hC hα hΔ hg1 hd_ne hS3_ne hα_eq hβ_eq hS0 hP0
    hG0_lift hnondeg hW_wvv hW_wwv

/-- **Theorem 1A (Polar `A|_{𝒢₀} ≡ 0` Kill):**
On `Sing {1}` (`AllDegCandidate Q`, `[CharZero K]`), `PolarG0 Q` (`A|_{𝒢₀} ≡ 0`) with
`¬ InactiveLagHessZero Q` is impossible! -/
theorem false_of_polarG0 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hSupp : SingW3SuppEq Q {1})
    (hH_ne : ¬ InactiveLagHessZero Q)
    (hPol : PolarG0 Q) :
    False :=
  false_of_const_SP_G0 (s₀ := 0) (p₀ := 1) hC hα hΔ hW0 hSupp hH_ne (Or.inr one_ne_zero)
    (by simpa [PolarG0] using hPol)

/-- **Theorem 1B (Constant Scalar `κ = k ∈ K` Kill):**
On `Sing {1}` (`AllDegCandidate Q`, `[CharZero K]`), `ConstScalarG0 Q k` (`B|_{𝒢₀} + k A|_{𝒢₀} ≡ 0`)
with `¬ InactiveLagHessZero Q` is impossible! -/
theorem false_of_constScalarG0 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hSupp : SingW3SuppEq Q {1})
    (hH_ne : ¬ InactiveLagHessZero Q)
    (k : K) (hSc : ConstScalarG0 Q k) :
    False :=
  false_of_const_SP_G0 (s₀ := 1) (p₀ := k) hC hα hΔ hW0 hSupp hH_ne (Or.inl one_ne_zero)
    (by simpa [ConstScalarG0] using hSc)

/-- Helper: clear a polynomial `P(z) = ∑ i, c_i z^i` at `z = N / D` with denominator `D^deg`. -/
private def clearRatPoly {σ : Type*} (p : Polynomial K) (N D : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * N ^ i * D ^ (p.natDegree - i)

private theorem eval_clearRatPoly {σ : Type*} (p : Polynomial K) (N D : MvPolynomial σ K)
    (x : σ → K) (hD : eval x D ≠ 0) :
    eval x (clearRatPoly p N D) = eval x D ^ p.natDegree * p.eval (eval x N / eval x D) := by
  unfold clearRatPoly
  rw [map_sum, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_mul, eval_C, map_pow, map_pow, div_pow]
  have hpow : eval x D ^ p.natDegree = eval x D ^ (p.natDegree - i) * eval x D ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]; field_simp [pow_ne_zero i hD]

/-- **Theorem 1C (`core` Commuting Rational `κ(w) = -P_k(w)/S_k(w)` Kill):**
On `Sing {1}` (`AllDegCandidate Q`, `[CharZero K]`), when `wronskian1 Q = 0` (so `φ(s, w) = f(w) = P_f(w)/S_f(w)`),
`S_f(z) B(Y; z,z,z,z) + P_f(z) A(Y; z,z,z,z) = 0` identically in `(Y, z)`, and `¬ InactiveLagHessZero Q`,
NO rational `κ(w) = -P_k(w)/S_k(w)` (`S_k ≠ 0`) can satisfy `ConstG0 Q (liftVar2 S_k) (liftVar2 P_k)`! -/
theorem false_of_core_ratKwG0 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hSupp : SingW3SuppEq Q {1})
    (hH_ne : ¬ InactiveLagHessZero Q)
    {S_f P_f S_k P_k : Polynomial K} (hSf_ne : S_f ≠ 0) (hSk_ne : S_k ≠ 0)
    {d : MvPolynomial (Fin 3) K} (hd_ne : d ≠ 0)
    (hα_eq : allDegAlpha Q = d * liftVar2 S_f) (hβ_eq : allDegBeta Q = -(d * liftVar2 P_f))
    (heqLag : ∀ (Y : NonTop4 → K) (z : K),
      S_f.eval z * eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else z) (topBSub Q) +
        P_f.eval z * eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else z) (topASub Q) = 0)
    (hG0 : ConstG0 Q (liftVar2 S_k) (liftVar2 P_k)) :
    False := by
  have hMA := hC.multiAffine
  have hg1 : clearedGradX Q (lagW3 1) ≠ 0 := (hSupp 1).mpr (by simp)
  have hg0 : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne; exact absurd ((hSupp 0).mp hne) (by decide)
  have hg2 : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hSupp 2).mp hne) (by decide)
  have hg3 : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hSupp 3).mp hne) (by decide)
  have hWy1_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 1)) ≠ 0 := by
    have hwLow := wLowWronskian_ne_of_clearedGradX_ne hMA hα hΔ (w3Sub 1) hg1
    intro h0; apply hwLow
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
      funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, h0, map_zero]
  have hWy0_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0 :=
    s1Alive_y0_of_s1Alive_y1 hC hWy1_s1
  have hW2_ne : wronskian2 Q ≠ 0 := wronskian2_ne_zero_of_singW3Supp_1_pk hMA hα hΔ hSupp
  have hlift_vars0 (p : Polynomial K) : (0 : Fin 3) ∉ (liftVar2 p).vars := by
    refine notMem_vars_of_pderiv_eq_zero_pk 0 ?_
    unfold liftVar2
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Derivation.leibniz, pderiv_C,
        Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      simp
  have hSf_vars0 : (0 : Fin 3) ∉ (liftVar2 S_f).vars := hlift_vars0 S_f
  have hPf_vars0 : (0 : Fin 3) ∉ (liftVar2 P_f).vars := hlift_vars0 P_f
  have hS3_ne : liftVar2 S_f ≠ 0 := liftVar2_ne_zero_iff.mpr hSf_ne
  -- Linear independence of `S_f` and `P_f` (from `wronskian2 Q ≠ 0`):
  -- for ANY `c₁, c₂ : K` with `c₂ ≠ 0`, `C c₁ * S_f - C c₂ * P_f ≠ 0`!
  have hSf_Pf_indep (c₁ c₂ : K) (hc₂ : c₂ ≠ 0) : Polynomial.C c₁ * S_f - Polynomial.C c₂ * P_f ≠ 0 := by
    intro h0
    have hP_eq : P_f = Polynomial.C (c₁ / c₂) * S_f := by
      have h1 : Polynomial.C c₂ * P_f = Polynomial.C c₁ * S_f := (sub_eq_zero.mp h0).symm
      calc P_f = Polynomial.C (c₂⁻¹) * (Polynomial.C c₂ * P_f) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₂, map_one, one_mul]
        _ = Polynomial.C (c₂⁻¹) * (Polynomial.C c₁ * S_f) := by rw [h1]
        _ = Polynomial.C (c₁ / c₂) * S_f := by
            rw [← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm c₂⁻¹ c₁]
    apply hW2_ne; unfold wronskian2
    have hPf_lift : liftVar2 P_f = C (c₁ / c₂) * liftVar2 S_f := by
      rw [hP_eq, liftVar2, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]; rfl
    rw [hα_eq, hβ_eq, hPf_lift, map_neg, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      pderiv_C]
    simp only [smul_eq_mul]; ring
  have hnondeg : ∃ x₂ z : K, P_k.eval x₂ * eval ![0, x₂, z] (liftVar2 S_f) -
      S_k.eval x₂ * eval ![0, x₂, z] (liftVar2 P_f) ≠ 0 := by
    classical
    obtain ⟨x₂, hx₂⟩ := Infinite.exists_notMem_finset S_k.roots.toFinset
    have hSk_x2 : S_k.eval x₂ ≠ 0 := fun h ↦
      hx₂ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hSk_ne).mpr h))
    let R := Polynomial.C (P_k.eval x₂) * S_f - Polynomial.C (S_k.eval x₂) * P_f
    have hR_ne : R ≠ 0 := hSf_Pf_indep (P_k.eval x₂) (S_k.eval x₂) hSk_x2
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset R.roots.toFinset
    have hRz : R.eval z ≠ 0 := fun h ↦
      hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr h))
    refine ⟨x₂, z, ?_⟩
    simp only [eval_liftVar2]
    simpa [R] using hRz
  -- Helper: clear `A(Y; z, z, z, z)` at `z = N / D` with denominator `D^4`!
  let clearTopA (Ymap : NonTop4 → Fin 8) (N D : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
    ∑ m ∈ (topASub Q).support, C ((topASub Q).coeff m) *
      ∏ v : NonTop4,
        if Cube.weight v.1 ≤ 2 then X (Ymap v) ^ m v
        else if m v = 0 then D else N
  have hclearTopA_ev (Ymap : NonTop4 → Fin 8) (N D : MvPolynomial (Fin 8) K)
      (x : Fin 8 → K) (hD : eval x D ≠ 0) :
      eval x (clearTopA Ymap N D) =
        eval x D ^ 4 *
          eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then x (Ymap u) else eval x N / eval x D)
            (topASub Q) := by
    dsimp only [clearTopA]
    rw [map_sum]
    conv_rhs => rw [(topASub Q).as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [map_mul, eval_C, map_prod, eval_monomial]
    have hcard : (Finset.univ.filter (fun v : NonTop4 ↦ ¬ Cube.weight v.1 ≤ 2)).card = 4 := by decide
    have hD4 : eval x D ^ 4 =
        ∏ v ∈ Finset.univ.filter (fun v : NonTop4 ↦ ¬ Cube.weight v.1 ≤ 2), eval x D := by
      rw [Finset.prod_const, hcard]
    have hsupp_prod : (m.prod fun v e ↦
          (if Cube.weight v.1 ≤ 2 then x (Ymap v) else eval x N / eval x D) ^ e) =
        ∏ v : NonTop4, (if Cube.weight v.1 ≤ 2 then x (Ymap v) else eval x N / eval x D) ^ m v := by
      rw [Finsupp.prod]
      exact Finset.prod_subset (Finset.subset_univ m.support) fun v _ hv ↦ by
        rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
    rw [hD4, hsupp_prod, mul_left_comm]
    have hmul_p :
        (∏ v ∈ Finset.univ.filter (fun v : NonTop4 ↦ ¬ Cube.weight v.1 ≤ 2), eval x D) *
        (∏ v : NonTop4, (if Cube.weight v.1 ≤ 2 then x (Ymap v) else eval x N / eval x D) ^ m v) =
        ∏ v : NonTop4, (if ¬ Cube.weight v.1 ≤ 2 then eval x D else 1) *
          (if Cube.weight v.1 ≤ 2 then x (Ymap v) else eval x N / eval x D) ^ m v := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
    rw [hmul_p]; congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hle : Cube.weight v.1 ≤ 2
    · simp only [hle, ↓reduceIte, not_true_eq_false, one_mul, map_pow, eval_X]
    · simp only [hle, ↓reduceIte, not_false_eq_true]
      have hdle : m v ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support v hm).trans (degreeOf_topASub_le_one hMA v)
      by_cases hmv0 : m v = 0
      · simp [hmv0]
      · have hmv1 : m v = 1 := by omega
        simp only [hmv1, one_ne_zero, ↓reduceIte, pow_one]
        exact (mul_div_cancel₀ _ hD).symm
  -- Helper: clear `P_k(x₃) * S_f(z) - S_k(x₃) * P_f(z)` at `z = N / D`!
  let clearR (N D : MvPolynomial (Fin 8) K) : MvPolynomial (Fin 8) K :=
    Polynomial.aeval (X (3 : Fin 8)) P_k * clearRatPoly S_f N D * D ^ P_f.natDegree -
    Polynomial.aeval (X (3 : Fin 8)) S_k * clearRatPoly P_f N D * D ^ S_f.natDegree
  have hclearR_ev (N D : MvPolynomial (Fin 8) K) (x : Fin 8 → K) (hD : eval x D ≠ 0) :
      eval x (clearR N D) =
        eval x D ^ (S_f.natDegree + P_f.natDegree) *
          (P_k.eval (x 3) * S_f.eval (eval x N / eval x D) -
            S_k.eval (x 3) * P_f.eval (eval x N / eval x D)) := by
    dsimp only [clearR]
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      eval_poly_aeval_X, eval_poly_aeval_X, eval_clearRatPoly S_f N D x hD,
      eval_clearRatPoly P_f N D x hD, pow_add]
    ring
  have hA_wLow : rename wLowCollapse (topASub Q) ≠ 0 := wLowA_ne_of_allDegAlpha_ne hMA hα
  -- **Step 1–2 (`S₁`):** Product `clearTopA * clearR = 0`, kill `clearR = 0` by `mobius_root_kill` in `w` (`7`)!
  let N₁ : MvPolynomial (Fin 8) K := -rename s1LowerMap (topBSub Q)
  let D₁ : MvPolynomial (Fin 8) K := rename s1LowerMap (topASub Q)
  have hD₁_ne : D₁ ≠ 0 := fun h0 ↦ hA_wLow <| by
    dsimp only [D₁] at h0
    have hc : wLowCollapse = (![0, 1, 2, 3, 1, 2, 3, 3] : Fin 8 → Fin 4) ∘ s1LowerMap :=
      funext fun u ↦ (s1LowerMap_layer u).symm
    rw [hc, ← rename_rename, h0, map_zero]
  have hprod₁ : clearTopA s1UpperDirectMap N₁ D₁ * clearR N₁ D₁ = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hD₁_ne fun x hx ↦ ?_
    have hAx : eval (x ∘ s1LowerMap) (topASub Q) ≠ 0 := by rwa [eval_rename] at hx
    have hs1 := s1Spec_eval_eq_zero hC hα hΔ hS3_ne hα_eq hβ_eq hSf_vars0 hPf_vars0 hg0 hG0 hWy0_s1 hWy1_s1 x hAx
    dsimp only at hs1
    rw [eval_liftVar2, eval_liftVar2] at hs1
    have hx3_ev : (![x 1, x 2, x 3] : Fin 3 → K) 2 = x 3 := rfl
    rw [hx3_ev] at hs1
    set z := -eval (x ∘ s1LowerMap) (topBSub Q) / eval (x ∘ s1LowerMap) (topASub Q)
    have hND : eval x N₁ / eval x D₁ = z := by
      dsimp only [N₁, D₁, z]; rw [map_neg, eval_rename, eval_rename]
    have hL := heqLag (fun u ↦ x (s1UpperDirectMap u)) z
    have hmul : eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then x (s1UpperDirectMap u) else z) (topASub Q) *
        (P_k.eval (x 3) * S_f.eval z - S_k.eval (x 3) * P_f.eval z) = 0 := by
      linear_combination S_f.eval z * hs1 - S_k.eval (x 3) * hL
    rw [map_mul, hclearTopA_ev s1UpperDirectMap N₁ D₁ x hx, hclearR_ev N₁ D₁ x hx, hND]
    linear_combination eval x D₁ ^ 4 * eval x D₁ ^ (S_f.natDegree + P_f.natDegree) * hmul
  have hR₁_ne : clearR N₁ D₁ ≠ 0 := by
    intro hR0
    have hW1_wLow : rename wLowCollapse (wronskianSub Q (w3Sub 1)) ≠ 0 :=
      wLowWronskian_ne_of_clearedGradX_ne hMA hα hΔ (w3Sub 1) hg1
    have hW1_L1 : rename s1LowerMap (wronskianSub Q (w3Sub 1)) ≠ 0 := fun h0 ↦ hW1_wLow <| by
      have hc : wLowCollapse = (![0, 1, 2, 3, 1, 2, 3, 3] : Fin 8 → Fin 4) ∘ s1LowerMap :=
        funext fun u ↦ (s1LowerMap_layer u).symm
      rw [hc, ← rename_rename, h0, map_zero]
    have hSk3_ne : Polynomial.aeval (X (3 : Fin 8)) S_k ≠ 0 := fun h0 ↦ hSk_ne <| by
      classical
      by_contra hne
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset S_k.roots.toFinset
      apply ht; refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)
      have := congrArg (MvPolynomial.eval ![0, 0, 0, t, 0, 0, 0, 0]) h0
      rwa [map_zero, eval_poly_aeval_X] at this
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr
      (mul_ne_zero (mul_ne_zero hD₁_ne hW1_L1) hSk3_ne)
    rw [map_mul, map_mul, eval_rename, eval_rename, eval_poly_aeval_X] at hx
    have hAx : eval (x ∘ s1LowerMap) (topASub Q) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hW1x : eval (x ∘ s1LowerMap) (wronskianSub Q (w3Sub 1)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hSkx : S_k.eval (x 3) ≠ 0 := right_ne_zero_of_mul hx
    let R_x3 : Polynomial K := Polynomial.C (P_k.eval (x 3)) * S_f - Polynomial.C (S_k.eval (x 3)) * P_f
    have hRx3_ne : R_x3 ≠ 0 := hSf_Pf_indep (P_k.eval (x 3)) (S_k.eval (x 3)) hSkx
    let g := x ∘ s1LowerMap
    have hupd_g (t : K) : update x 7 t ∘ s1LowerMap = update g (w3Sub 1) t := by
      funext u; dsimp only [Function.comp_apply, g]
      by_cases hu : u = w3Sub 1
      · subst hu; rw [update_self, (s1LowerMap_w3Sub1_uniq (w3Sub 1)).mpr rfl, update_self]
      · have hne : s1LowerMap u ≠ 7 := fun h ↦ hu ((s1LowerMap_w3Sub1_uniq u).mp h)
        rw [update_of_ne hne, update_of_ne hu]; rfl
    have ha_nz : eval g (evalZeroVar (w3Sub 1) (topASub Q)) ≠ 0 ∨
        eval g (pderiv (w3Sub 1) (topASub Q)) ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hlin := eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 1)) g (g (w3Sub 1))
      rw [update_eq_self, hboth.1, hboth.2] at hlin
      exact hAx (by linear_combination hlin)
    have hdet0 := mobius_root_kill hRx3_ne
      (a₀ := eval g (evalZeroVar (w3Sub 1) (topASub Q)))
      (a₁ := eval g (pderiv (w3Sub 1) (topASub Q)))
      (b₀ := eval g (evalZeroVar (w3Sub 1) (topBSub Q)))
      (b₁ := eval g (pderiv (w3Sub 1) (topBSub Q)))
      ha_nz fun t hdt ↦ by
      have hDt : eval (update x 7 t) D₁ ≠ 0 := by
        dsimp only [D₁]; rw [eval_rename, hupd_g t, eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 1))]
        exact hdt
      have hev := congrArg (MvPolynomial.eval (update x 7 t)) hR0
      rw [map_zero, hclearR_ev N₁ D₁ (update x 7 t) hDt] at hev
      have h0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hDt)
      have h3 : update x 7 t 3 = x 3 := update_of_ne (by decide) t x
      have hN_eq : eval (update x 7 t) N₁ =
          -(eval g (evalZeroVar (w3Sub 1) (topBSub Q)) + t * eval g (pderiv (w3Sub 1) (topBSub Q))) := by
        dsimp only [N₁]; rw [map_neg, eval_rename, hupd_g t,
          eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub 1))]
      have hD_eq : eval (update x 7 t) D₁ =
          eval g (evalZeroVar (w3Sub 1) (topASub Q)) + t * eval g (pderiv (w3Sub 1) (topASub Q)) := by
        dsimp only [D₁]; rw [eval_rename, hupd_g t, eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 1))]
      rw [h3, hN_eq, hD_eq] at h0
      simpa [R_x3] using h0
    apply hW1x; unfold wronskianSub
    have hlinA := congrArg (MvPolynomial.eval g) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 1)))
    have hlinB := congrArg (MvPolynomial.eval g) (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 1)))
    simp only [map_sub, map_add, map_mul, eval_X] at hlinA hlinB ⊢
    linear_combination eval g (pderiv (w3Sub 1) (topASub Q)) * hlinB -
      eval g (pderiv (w3Sub 1) (topBSub Q)) * hlinA + hdet0
  have hA₁0 : clearTopA s1UpperDirectMap N₁ D₁ = 0 := (mul_eq_zero.mp hprod₁).resolve_right hR₁_ne
  have hF₁_ne : rename s1UpperFin5Map (topASub Q) ≠ 0 := fun h0 ↦ hA_wLow <| by
    have h1 := congrArg (rename (![(0 : Fin 4), 1, 2, 2, 3] : Fin 5 → Fin 4)) h0
    rw [map_zero, rename_rename] at h1
    have hc : (![(0 : Fin 4), 1, 2, 2, 3] : Fin 5 → Fin 4) ∘ s1UpperFin5Map = wLowCollapse :=
      funext s1UpperFin5_vw_eq_wLow
    rwa [hc] at h1
  have hW_wvv := tp_wvv_eq_zero_of_s1_poly_kill hMA hα hF₁_ne fun x hAx ↦ by
    have hDx : eval x D₁ ≠ 0 := by rwa [eval_rename]
    have hev := congrArg (MvPolynomial.eval x) hA₁0
    rw [map_zero, hclearTopA_ev s1UpperDirectMap N₁ D₁ x hDx] at hev
    have h0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 4 hDx)
    have hND : eval x N₁ / eval x D₁ = -eval (x ∘ s1LowerMap) (topBSub Q) / eval (x ∘ s1LowerMap) (topASub Q) := by
      dsimp only [N₁, D₁]; rw [map_neg, eval_rename, eval_rename]
    rw [hND] at h0
    rw [eval_rename, s1UpperFin5_eval]; exact h0
  -- **Step 2b:** `l₃` alive on `Fam₀`!
  have hWy3_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 3)) ≠ 0 :=
    s1Alive_y3_of_tp_wvv_of_hNe hMA hα hΔ hg0 hg2 hg3 hH_ne hW_wvv
  -- **Step 3–4 (`S₂`):** Product `clearTopA * clearR = 0`, kill `clearR = 0` by `rat_root_kill` in `w` (`7`)!
  let N₂ : MvPolynomial (Fin 8) K := -rename s2LowerMap (topBSub Q)
  let D₂ : MvPolynomial (Fin 8) K := rename s2LowerMap (topASub Q)
  have hD₂_ne : D₂ ≠ 0 := fun h0 ↦ hA_wLow <| by
    dsimp only [D₂] at h0
    have hc : wLowCollapse = (![0, 1, 2, 3, 1, 2, 3, 3] : Fin 8 → Fin 4) ∘ s2LowerMap :=
      funext fun u ↦ (s2LowerMap_layer u).symm
    rw [hc, ← rename_rename, h0, map_zero]
  have hprod₂ : clearTopA s2UpperDirectMap N₂ D₂ * clearR N₂ D₂ = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hD₂_ne fun x hx ↦ ?_
    have hAx : eval (x ∘ s2LowerMap) (topASub Q) ≠ 0 := by rwa [eval_rename] at hx
    have hs2 := s2Spec_eval_eq_zero hC hα hΔ hS3_ne hα_eq hβ_eq hSf_vars0 hPf_vars0 hg3 hG0 hWy0_s1 hWy3_s1 x hAx
    dsimp only at hs2
    rw [eval_liftVar2, eval_liftVar2] at hs2
    have hx3_ev : (![x 1, x 2, x 3] : Fin 3 → K) 2 = x 3 := rfl
    rw [hx3_ev] at hs2
    set z := -eval (x ∘ s2LowerMap) (topBSub Q) / eval (x ∘ s2LowerMap) (topASub Q)
    have hND : eval x N₂ / eval x D₂ = z := by
      dsimp only [N₂, D₂, z]; rw [map_neg, eval_rename, eval_rename]
    have hL := heqLag (fun u ↦ x (s2UpperDirectMap u)) z
    have hmul : eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then x (s2UpperDirectMap u) else z) (topASub Q) *
        (P_k.eval (x 3) * S_f.eval z - S_k.eval (x 3) * P_f.eval z) = 0 := by
      linear_combination S_f.eval z * hs2 - S_k.eval (x 3) * hL
    rw [map_mul, hclearTopA_ev s2UpperDirectMap N₂ D₂ x hx, hclearR_ev N₂ D₂ x hx, hND]
    linear_combination eval x D₂ ^ 4 * eval x D₂ ^ (S_f.natDegree + P_f.natDegree) * hmul
  have hR₂_ne : clearR N₂ D₂ ≠ 0 := by
    intro hR0
    -- Compute `(p' q - p q').eval x₃` on the layered point `x = ![x₀, x₁, x₂, x₃, x₁, x₂, x₃, x₃]`:
    -- it equals `W_{l₁}(layer) + W_{l₂}(layer) = W_{l₁}(layer) + 0 ≠ 0`!
    have hW1_wLow : rename wLowCollapse (wronskianSub Q (w3Sub 1)) ≠ 0 :=
      wLowWronskian_ne_of_clearedGradX_ne hMA hα hΔ (w3Sub 1) hg1
    have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
      hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
    have hSk4_ne : Polynomial.aeval (X (3 : Fin 4)) S_k ≠ 0 := fun h0 ↦ hSk_ne <| by
      classical
      by_contra hne
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset S_k.roots.toFinset
      apply ht; refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)
      have := congrArg (MvPolynomial.eval ![0, 0, 0, t]) h0
      rwa [map_zero, eval_poly_aeval_X] at this
    obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hα4 hA_wLow) hW1_wLow) hSk4_ne)
    have hmid : y ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple y := by funext i; fin_cases i <;> rfl
    have hy_eq : y = ![y 0, y 1, y 2, y 3] := by funext i; fin_cases i <;> rfl
    rw [map_mul, map_mul, map_mul, eval_rename, hmid, eval_poly_aeval_X] at hy
    have hyα : eval (midTriple y) (allDegAlpha Q) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
    have hyA : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (topASub Q) ≠ 0 := by
      have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
      rwa [hy_eq, eval_rename_wLowCollapse] at h1
    have hyW1 : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (wronskianSub Q (w3Sub 1)) ≠ 0 := by
      have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hy)
      rwa [hy_eq, eval_rename_wLowCollapse] at h1
    have hySk : S_k.eval (y 3) ≠ 0 := right_ne_zero_of_mul hy
    -- Also `W_{l₂}(layer) = 0` from `hg2`!
    have hyW2 : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (wronskianSub Q (w3Sub 2)) = 0 := by
      have hprof : splitProfX Q y = extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (x4Val Q y) := by
        funext w; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
      have hext (g : NonTop4 → K) (t : K) :
          eval (extTop4 g t) Q = eval g (topBSub Q) + t * eval g (topASub Q) := by
        have hlin := eval_update_linear (hMA top4V) (extTop4 g 0) t
        have hu1 : update (extTop4 g 0) top4V t = extTop4 g t := by
          funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
        have hu0 : update (extTop4 g 0) top4V 0 = extTop4 g 0 := by
          funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
        rw [hu1] at hlin
        rw [hlin, eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, eval_killVarBT,
          eval_evalZeroVar, hu0]
      have hBA : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (topBSub Q) +
          x4Val Q y * eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (topASub Q) = 0 := by
        rw [← hext, ← hprof, splitProfX_eq_weightFin5, ← eval_layerPoly, layerPoly_eq_allDegDecomp hMA]
        have hm5 : (![y 0, y 1, y 2, y 3, x4Val Q y] : Fin 5 → K) ∘ midToFin5 = midTriple y := by
          funext i; fin_cases i <;> rfl
        simp only [map_add, map_mul, eval_rename, eval_X, hm5]
        have h0 : (![y 0, y 1, y 2, y 3, x4Val Q y] : Fin 5 → K) 0 = y 0 := rfl
        have h4 : (![y 0, y 1, y 2, y 3, x4Val Q y] : Fin 5 → K) 4 = x4Val Q y := rfl
        rw [h0, h4]
        have hdisc : eval (midTriple y) (allDegAlpha Q) * eval (midTriple y) (allDegDelta Q) -
            eval (midTriple y) (allDegBeta Q) * eval (midTriple y) (allDegGamma Q) = 0 := by
          have := congrArg (MvPolynomial.eval (midTriple y)) hΔ; simpa [allDegDisc] using this
        unfold x4Val; field_simp [hyα]; linear_combination hdisc
      have hpd2 : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub 2) (topBSub Q)) +
          x4Val Q y * eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub 2) (topASub Q)) = 0 := by
        have hQ1 := eval_update_linear (hMA (w3Sub 2).1) (extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (x4Val Q y)) 1
        have hQ0 := eval_update_linear (hMA (w3Sub 2).1) (extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (x4Val Q y)) 0
        have hupd (s : K) : update (extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (x4Val Q y)) (w3Sub 2).1 s =
            extTop4 (update (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (w3Sub 2) s) (x4Val Q y) := by
          funext w; unfold extTop4
          by_cases hw : w = top4V
          · subst hw; rw [update_of_ne (w3Sub 2).2.symm]; simp
          · by_cases hwv : w = (w3Sub 2).1
            · subst hwv
              rw [update_self, dite_eq_right (fun h ↦ (w3Sub 2).2 h), update_self]
            · have hne : (⟨w, hw⟩ : NonTop4) ≠ w3Sub 2 := fun h' ↦ hwv (congrArg Subtype.val h')
              simp [hw, hwv, hne]
        rw [hupd 1, hext] at hQ1; rw [hupd 0, hext] at hQ0
        have hB1 := eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub 2)) (wLowNonTop (y 0) (y 1) (y 2) (y 3)) 1
        have hB0 := eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub 2)) (wLowNonTop (y 0) (y 1) (y 2) (y 3)) 0
        have hA1 := eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 2)) (wLowNonTop (y 0) (y 1) (y 2) (y 3)) 1
        have hA0 := eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 2)) (wLowNonTop (y 0) (y 1) (y 2) (y 3)) 0
        rw [hB1, hA1] at hQ1; rw [hB0, hA0] at hQ0
        have h := congrArg (MvPolynomial.eval y) hg2
        rw [map_zero, eval_clearedGradX Q (lagW3 2) y hyα] at h
        have h0 : eval (extTop4 (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (x4Val Q y)) (pderiv (w3Sub 2).1 Q) = 0 := by
          rw [← hprof]; exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hyα)
        linear_combination h0 + (hQ1 - hQ0)
      unfold wronskianSub; rw [map_sub, map_mul, map_mul]
      linear_combination eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub 2) (topASub Q)) * hBA -
        eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (topASub Q) * hpd2
    -- Now apply `rat_root_kill` in variable `7` (`w`) at `x := ![y 0, y 1, y 2, y 3, y 1, y 2, y 3, y 3]`!
    let x : Fin 8 → K := ![y 0, y 1, y 2, y 3, y 1, y 2, y 3, y 3]
    have hx_layer : x ∘ s2LowerMap = wLowNonTop (y 0) (y 1) (y 2) (y 3) := by
      funext u; dsimp only [Function.comp_apply, x, wLowNonTop]
      rw [← s2LowerMap_layer u]
      generalize s2LowerMap u = k; fin_cases k <;> rfl
    let p : Polynomial K := polyInVar 7 x N₂
    let q : Polynomial K := polyInVar 7 x D₂
    have hq_ne : q ≠ 0 := fun h0 ↦ hyA <| by
      have hev := congrArg (fun f : Polynomial K ↦ f.eval (y 3)) h0
      rw [Polynomial.eval_zero, eval_polyInVar] at hev
      have hself : update x 7 (y 3) = x := by
        have hv : x 7 = y 3 := rfl
        conv_lhs => arg 3; rw [← hv]
        exact update_eq_self _ _
      rwa [hself, eval_rename, hx_layer] at hev
    let R_y3 : Polynomial K := Polynomial.C (P_k.eval (y 3)) * S_f - Polynomial.C (S_k.eval (y 3)) * P_f
    have hRy3_ne : R_y3 ≠ 0 := hSf_Pf_indep (P_k.eval (y 3)) (S_k.eval (y 3)) hySk
    have hwr0 := rat_root_kill hRy3_ne hq_ne fun t hqt ↦ by
      have hDt : eval (update x 7 t) D₂ ≠ 0 := by rwa [← eval_polyInVar 7 x D₂ t]
      have hev := congrArg (MvPolynomial.eval (update x 7 t)) hR0
      rw [map_zero, hclearR_ev N₂ D₂ (update x 7 t) hDt] at hev
      have h0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hDt)
      have h3 : update x 7 t 3 = y 3 := by rw [update_of_ne (by decide : (3 : Fin 8) ≠ 7)]; rfl
      rw [h3, ← eval_polyInVar 7 x N₂ t, ← eval_polyInVar 7 x D₂ t] at h0
      simpa [R_y3, p, q] using h0
    -- Compute `pderiv 7 (rename s2LowerMap R)` = `rename s2LowerMap (pderiv (w3Sub 1) R + pderiv (w3Sub 2) R)`!
    have hpd7 (R : MvPolynomial NonTop4 K) :
        pderiv 7 (rename s2LowerMap R) = rename s2LowerMap (pderiv (w3Sub 1) R + pderiv (w3Sub 2) R) := by
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [map_add, ha, hb]; ring
      | mul_X a u ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add]
        by_cases hu1 : u = w3Sub 1
        · subst hu1
          simp [show s2LowerMap (w3Sub 1) = 7 by decide, Pi.single_eq_of_ne (by decide : w3Sub 1 ≠ w3Sub 2)]
          ring
        · by_cases hu2 : u = w3Sub 2
          · subst hu2
            simp [show s2LowerMap (w3Sub 2) = 7 by decide, Pi.single_eq_of_ne (by decide : w3Sub 2 ≠ w3Sub 1)]
            ring
          · have hne7 : s2LowerMap u ≠ 7 := fun h ↦ by
              rcases (s2LowerMap_w_slots u).mp h with h1 | h2
              · exact hu1 h1
              · exact hu2 h2
            simp [Pi.single_eq_of_ne hne7, Pi.single_eq_of_ne hu1, Pi.single_eq_of_ne hu2]; ring
    have hev_wr := congrArg (fun f : Polynomial K ↦ f.eval (y 3)) hwr0
    have hself : update x 7 (y 3) = x := by
      have hv : x 7 = y 3 := rfl
      conv_lhs => arg 3; rw [← hv]
      exact update_eq_self _ _
    simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, q,
      ← polyInVar_pderiv_eq_derivative_pk, eval_polyInVar, hself] at hev_wr
    dsimp only [N₂, D₂] at hev_wr
    rw [map_neg, map_neg, map_neg, hpd7 (topBSub Q), hpd7 (topASub Q), eval_rename, eval_rename,
      eval_rename, eval_rename, hx_layer, map_add, map_add] at hev_wr
    apply hyW1
    have hsumW : eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (wronskianSub Q (w3Sub 1)) +
        eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (wronskianSub Q (w3Sub 2)) = 0 := by
      unfold wronskianSub; rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul]
      linear_combination hev_wr
    rw [hyW2, add_zero] at hsumW; exact hsumW
  have hA₂0 : clearTopA s2UpperDirectMap N₂ D₂ = 0 := (mul_eq_zero.mp hprod₂).resolve_right hR₂_ne
  have hF₂_ne : rename s2UpperFin5Map (topASub Q) ≠ 0 := fun h0 ↦ hA_wLow <| by
    have h1 := congrArg (rename (![(0 : Fin 4), 1, 2, 2, 3] : Fin 5 → Fin 4)) h0
    rw [map_zero, rename_rename] at h1
    have hc : (![(0 : Fin 4), 1, 2, 2, 3] : Fin 5 → Fin 4) ∘ s2UpperFin5Map = wLowCollapse :=
      funext s2UpperFin5_vw_eq_wLow
    rwa [hc] at h1
  have hW_wwv := tp_wwv_eq_zero_of_s2_poly_kill hMA hα hF₂_ne fun x hAx ↦ by
    have hDx : eval x D₂ ≠ 0 := by rwa [eval_rename]
    have hev := congrArg (MvPolynomial.eval x) hA₂0
    rw [map_zero, hclearTopA_ev s2UpperDirectMap N₂ D₂ x hDx] at hev
    have h0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 4 hDx)
    have hND : eval x N₂ / eval x D₂ = -eval (x ∘ s2LowerMap) (topBSub Q) / eval (x ∘ s2LowerMap) (topASub Q) := by
      dsimp only [N₂, D₂]; rw [map_neg, eval_rename, eval_rename]
    rw [hND] at h0
    rw [eval_rename, s2UpperFin5_eval]; exact h0
  -- **Step 5:** Multiaffine finish against **Theorem TP0**!
  exact false_of_tp_wvv_and_wwv_of_constKw hC hα hΔ hg1 hd_ne hS3_ne hα_eq hβ_eq hSf_vars0 hPf_vars0
    hG0 hnondeg hW_wvv hW_wwv

-- ============================================================================
-- Nonconstant-`κ` Reduction (Astra #11 §2.2–§2.3) & Master Theorem 1
-- ============================================================================

private theorem d0a01_Lm_params : ∀ m : Fin 5, m = 2 ∨ m = 3 ∨ m = 4 →
    d0a01Collapse5 (lowerInitSub m bSub) = emptyInit ∧
    d0a01Collapse5 (lowerInitSub m (w1Sub 1)) = w1Init 1 ∧
    d0a01Collapse5 (lowerInitSub m (w2Sub 1 2 (by decide))) = w2Init 1 2 (by decide) ∧
    d0a01Collapse5 (lowerInitSub m (w3Sub 0)) = edgeY5 0 2 (by decide) := by decide

private theorem d0a01_Lm_not_e02 : ∀ m : Fin 5, m = 2 ∨ m = 3 ∨ m = 4 →
    ∀ u : NonTop4, u ≠ w3Sub 0 → d0a01Collapse5 (lowerInitSub m u) ≠ edgeY5 0 2 (by decide) := by
  decide

private theorem d0a01_U0_le2_fix : ∀ u : NonTop4, (hlt : Cube.weight (Fin.insertNth 0 true u.1) < 4) →
    d0a01Collapse5 ⟨Fin.insertNth 0 true u.1, hlt⟩ = ⟨Fin.insertNth 0 true u.1, hlt⟩ ∧
    (⟨Fin.insertNth 0 true u.1, hlt⟩ : InitialVertex 4).1 0 = true := by decide

private theorem d0a01_U0_le2_not_base : ∀ u : NonTop4, (hlt : Cube.weight (Fin.insertNth 0 true u.1) < 4) →
    (⟨Fin.insertNth 0 true u.1, hlt⟩ : InitialVertex 4) ≠ emptyInit ∧
    (⟨Fin.insertNth 0 true u.1, hlt⟩ : InitialVertex 4) ≠ w1Init 1 ∧
    (⟨Fin.insertNth 0 true u.1, hlt⟩ : InitialVertex 4) ≠ w2Init 1 2 (by decide) ∧
    (⟨Fin.insertNth 0 true u.1, hlt⟩ : InitialVertex 4) ≠ edgeY5 0 2 (by decide) := by decide

private theorem bit0_true_ne_base : ∀ w : InitialVertex 4, w.1 0 = true →
    w ≠ emptyInit ∧ w ≠ w1Init 1 ∧ w ≠ w2Init 1 2 (by decide) ∧ w ≠ edgeY5 0 2 (by decide) := by
  decide

private theorem eqLag_uncollapse_8 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    {d : MvPolynomial (Fin 3) K} {S_f P_f : Polynomial K} (_hSf_ne : S_f ≠ 0)
    (hα_eq : allDegAlpha Q = d * liftVar2 S_f) (hβ_eq : allDegBeta Q = -(d * liftVar2 P_f))
    (hW_eqLag : ∀ (v : NonTop4), Cube.weight v.1 ≤ 2 → ∀ (Y : NonTop4 → K) (z : K),
      eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else z) (wronskianSub Q v) = 0) :
    ∀ (Y : NonTop4 → K) (z : K),
      S_f.eval z * eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else z) (topBSub Q) +
        P_f.eval z * eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else z) (topASub Q) = 0 := by
  -- Map `NonTop4 → NonTop4` putting `w3Sub 0` on all 4 weight-3 slots (`z` = variable `w3Sub 0`)!
  let eqMap : NonTop4 → NonTop4 := fun u ↦ if Cube.weight u.1 ≤ 2 then u else w3Sub 0
  let A_eq : MvPolynomial NonTop4 K := rename eqMap (topASub Q)
  let B_eq : MvPolynomial NonTop4 K := rename eqMap (topBSub Q)
  let F_eq : MvPolynomial NonTop4 K :=
    Polynomial.aeval (X (w3Sub 0)) S_f * B_eq + Polynomial.aeval (X (w3Sub 0)) P_f * A_eq
  have heqMap_uniq (v : NonTop4) (hv : Cube.weight v.1 ≤ 2) :
      ∀ u : NonTop4, eqMap u = eqMap v ↔ u = v := by
    revert v hv; decide
  have heqMap_fix (v : NonTop4) (hv : Cube.weight v.1 ≤ 2) : eqMap v = v := by
    simp [eqMap, hv]
  have hdeg_eq (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
      (v : NonTop4) (hv : Cube.weight v.1 ≤ 2) :
      (rename eqMap R).degreeOf v ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage eqMap R v (fun u hu ↦ (heqMap_uniq v hv u).mp hu)
    rw [heqMap_fix v hv] at h1; exact h1.trans (hR v)
  have hpd_eq (R : MvPolynomial NonTop4 K) (v : NonTop4) (hv : Cube.weight v.1 ≤ 2) :
      pderiv v (rename eqMap R) = rename eqMap (pderiv v R) := by
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a u ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
      by_cases huv : u = v
      · subst huv; simp [heqMap_fix u hv]
      · have hne : eqMap u ≠ v := fun h ↦ huv ((heqMap_uniq v hv u).mp (h.trans (heqMap_fix v hv).symm))
        simp [Pi.single_eq_of_ne huv, Pi.single_eq_of_ne hne]
  have hpd_aeval (p : Polynomial K) (v : NonTop4) (hv : Cube.weight v.1 ≤ 2) :
      pderiv v (Polynomial.aeval (X (w3Sub 0)) p : MvPolynomial NonTop4 K) = 0 := by
    have hne : w3Sub 0 ≠ v := fun h ↦ by rw [← h] at hv; revert hv; decide
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Derivation.leibniz, pderiv_C,
        Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne hne]
      simp
  have hF_deg (v : NonTop4) (hv : Cube.weight v.1 ≤ 2) : F_eq.degreeOf v ≤ 1 := by
    have hdeg_p (p : Polynomial K) :
        (Polynomial.aeval (X (w3Sub 0)) p : MvPolynomial NonTop4 K).degreeOf v = 0 := by
      have hne : w3Sub 0 ≠ v := fun h ↦ by rw [← h] at hv; revert hv; decide
      have hnot : v ∉ (Polynomial.aeval (X (w3Sub 0)) p : MvPolynomial NonTop4 K).vars := by
        induction p using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [map_add]; intro hm
          exact (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim ha hb
        | monomial n c =>
          rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
          intro hm
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
          · exact Finset.notMem_empty _ (by rwa [MvPolynomial.vars_C] at h1)
          · have h3 := MvPolynomial.vars_pow (X (w3Sub 0) : MvPolynomial NonTop4 K) n h2
            rw [MvPolynomial.vars_X] at h3
            exact hne (Finset.mem_singleton.mp h3).symm
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      change m v ≤ 0; by_contra hpos; have hmv : m v ≠ 0 := by omega
      exact hnot ((mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmv⟩)
    refine (MvPolynomial.degreeOf_add_le v _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
      rw [hdeg_p S_f, zero_add]; exact hdeg_eq (topBSub Q) (degreeOf_topBSub_le_one hMA) v hv
    · refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
      rw [hdeg_p P_f, zero_add]; exact hdeg_eq (topASub Q) (degreeOf_topASub_le_one hMA) v hv
  have hW_AF (v : NonTop4) (hv : Cube.weight v.1 ≤ 2) :
      A_eq * pderiv v F_eq - pderiv v A_eq * F_eq = 0 := by
    have hW_eq0 : rename eqMap (wronskianSub Q v) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun Y _ ↦ ?_
      rw [eval_rename]
      have hc : Y ∘ eqMap = fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else Y (w3Sub 0) := by
        funext u; dsimp only [Function.comp_apply, eqMap]; split_ifs <;> rfl
      rw [hc]; exact hW_eqLag v hv Y (Y (w3Sub 0))
    dsimp only [F_eq, A_eq, B_eq]
    rw [map_add, Derivation.leibniz, Derivation.leibniz, hpd_aeval S_f v hv, hpd_aeval P_f v hv,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero, add_zero]
    have hW_exp : rename eqMap (wronskianSub Q v) =
        pderiv v (rename eqMap (topASub Q)) * rename eqMap (topBSub Q) -
        rename eqMap (topASub Q) * pderiv v (rename eqMap (topBSub Q)) := by
      unfold wronskianSub; rw [map_sub, map_mul, map_mul, hpd_eq _ v hv, hpd_eq _ v hv]
    linear_combination -Polynomial.aeval (X (w3Sub 0)) S_f * (hW_exp.symm.trans hW_eq0)
  -- Helper: uncollapsing step along any `c : NonTop4 → NonTop4` fixing `v` uniquely!
  have huncoll (c : NonTop4 → NonTop4) (v v₀ : NonTop4) (hv : Cube.weight v.1 ≤ 2)
      (hc_uniq : ∀ u, c u = v ↔ u = v)
      (hA_c : rename (update id v v₀ ∘ c) A_eq ≠ 0)
      (hF_c : rename (update id v v₀ ∘ c) F_eq = 0) :
      rename c F_eq = 0 := by
    have hc_fix : c v = v := (hc_uniq v).mpr rfl
    have hdeg_c (R : MvPolynomial NonTop4 K) (hR : R.degreeOf v ≤ 1) :
        (rename c R).degreeOf v ≤ 1 := by
      have h1 := degreeOf_rename_le_of_unique_preimage c R v (fun u hu ↦ (hc_uniq u).mp (hu.trans hc_fix))
      rw [hc_fix] at h1; exact h1.trans hR
    have hpd_c (R : MvPolynomial NonTop4 K) : pderiv v (rename c R) = rename c (pderiv v R) := by
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a u ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
        by_cases huv : u = v
        · subst huv; simp [hc_fix]
        · have hne : c u ≠ v := fun h ↦ huv ((hc_uniq u).mp h)
          simp [Pi.single_eq_of_ne huv, Pi.single_eq_of_ne hne]
    refine eq_zero_of_uncollapse_wronskian_zero (v := v) (v₀ := v₀)
      (hdeg_c A_eq (hdeg_eq (topASub Q) (degreeOf_topASub_le_one hMA) v hv))
      (hdeg_c F_eq (hF_deg v hv)) ?_ (by rwa [rename_rename]) (by rwa [rename_rename])
    rw [hpd_c F_eq, hpd_c A_eq, ← map_mul, ← map_mul, ← map_sub, hW_AF v hv, map_zero]
  -- Base case: on `wLow`, `F_eq` vanishes (layer identity) and `A_eq` is nonzero (`wLowA_ne`)!
  let wLowOnNT : NonTop4 → NonTop4 := fun u ↦
    if Cube.weight u.1 = 0 then bSub
    else if Cube.weight u.1 = 1 then w1Sub 0
    else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide)
    else w3Sub 0
  have hA_wLow : rename wLowCollapse (topASub Q) ≠ 0 := wLowA_ne_of_allDegAlpha_ne hMA hα
  have hA_onNT_ne : rename wLowOnNT A_eq ≠ 0 := fun h0 ↦ hA_wLow <| by
    have h1 := congrArg (rename wLowCollapse) h0
    rw [map_zero, rename_rename, rename_rename] at h1
    have hc : (wLowCollapse ∘ wLowOnNT) ∘ eqMap = wLowCollapse := by
      funext u; revert u; decide
    rwa [hc] at h1
  have hF_onNT0 : rename wLowOnNT F_eq = 0 := by
    have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
      hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
    have hlay : Polynomial.aeval (X (3 : Fin 4)) S_f * rename wLowCollapse (topBSub Q) +
        Polynomial.aeval (X (3 : Fin 4)) P_f * rename wLowCollapse (topASub Q) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4 fun x hx ↦ ?_
      have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by funext i; fin_cases i <;> rfl
      have hx_eq : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      have hm : midTriple x = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [eval_rename, hmid] at hx
      have hαv := congrArg (MvPolynomial.eval (midTriple x)) hα_eq
      have hβv := congrArg (MvPolynomial.eval (midTriple x)) hβ_eq
      have hx3_m : (![x 1, x 2, x 3] : Fin 3 → K) 2 = x 3 := rfl
      rw [map_mul, hm, eval_liftVar2, hx3_m] at hαv
      rw [map_neg, map_mul, hm, eval_liftVar2, hx3_m] at hβv
      have hx' : eval ![x 1, x 2, x 3] d * S_f.eval (x 3) ≠ 0 := by rwa [← hαv, ← hm]
      have hd_ev : eval ![x 1, x 2, x 3] d ≠ 0 := left_ne_zero_of_mul hx'
      have hS_ev : S_f.eval (x 3) ≠ 0 := right_ne_zero_of_mul hx'
      have hrel : S_f.eval (x 3) * x4Val Q x = P_f.eval (x 3) := by
        unfold x4Val; rw [hm, hαv, hβv]; field_simp [hd_ev, hS_ev]
      have hQ0 : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) +
          x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) = 0 := by
        have hprof : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
          funext w; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
        have hext : eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x)) Q =
            eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) +
              x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) := by
          have hlin := eval_update_linear (hMA top4V) (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) (x4Val Q x)
          have hu1 : update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) top4V (x4Val Q x) =
              extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
            funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
          have hu0 : update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) top4V 0 =
              extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0 := by
            funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
          rw [hu1] at hlin
          rw [hlin, eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, eval_killVarBT,
            eval_evalZeroVar, hu0]
        rw [← hext, ← hprof, splitProfX_eq_weightFin5, ← eval_layerPoly, layerPoly_eq_allDegDecomp hMA]
        have hm5 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) ∘ midToFin5 = midTriple x := by
          funext i; fin_cases i <;> rfl
        simp only [map_add, map_mul, eval_rename, eval_X, hm5]
        have h0 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 0 = x 0 := rfl
        have h4 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 4 = x4Val Q x := rfl
        rw [h0, h4]
        have hdisc : eval (midTriple x) (allDegAlpha Q) * eval (midTriple x) (allDegDelta Q) -
            eval (midTriple x) (allDegBeta Q) * eval (midTriple x) (allDegGamma Q) = 0 := by
          have := congrArg (MvPolynomial.eval (midTriple x)) hΔ; simpa [allDegDisc] using this
        unfold x4Val; field_simp [hx]; linear_combination hdisc
      rw [map_add, map_mul, map_mul, eval_poly_aeval_X, eval_poly_aeval_X]
      have hBx : eval x (rename wLowCollapse (topBSub Q)) = eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) := by
        conv_lhs => rw [hx_eq]; exact eval_rename_wLowCollapse (topBSub Q) _ _ _ _
      have hAx : eval x (rename wLowCollapse (topASub Q)) = eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) := by
        conv_lhs => rw [hx_eq]; exact eval_rename_wLowCollapse (topASub Q) _ _ _ _
      rw [hBx, hAx]
      linear_combination S_f.eval (x 3) * hQ0 - eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) * hrel
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun Y _ ↦ ?_
    have hev := congrArg (MvPolynomial.eval ![Y bSub, Y (w1Sub 0), Y (w2Sub 0 1 (by decide)), Y (w3Sub 0)]) hlay
    rw [map_zero, map_add, map_mul, map_mul, eval_poly_aeval_X, eval_poly_aeval_X,
      eval_rename_wLowCollapse, eval_rename_wLowCollapse] at hev
    rw [eval_rename]; dsimp only [F_eq, A_eq, B_eq]
    rw [map_add, map_mul, map_mul, eval_poly_aeval_X, eval_poly_aeval_X, eval_rename, eval_rename]
    have hw3 : (Y ∘ wLowOnNT) (w3Sub 0) = Y (w3Sub 0) := by
      dsimp only [Function.comp_apply, wLowOnNT]; simp [show Cube.weight (w3Sub 0).1 = 3 by decide]
    have hprof_eq : (Y ∘ wLowOnNT) ∘ eqMap =
        wLowNonTop (Y bSub) (Y (w1Sub 0)) (Y (w2Sub 0 1 (by decide))) (Y (w3Sub 0)) := by
      funext u; dsimp only [Function.comp_apply, wLowOnNT, eqMap, wLowNonTop, wLowCollapse]
      have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
      by_cases h0 : Cube.weight u.1 = 0
      · simp [h0]
      · by_cases h1 : Cube.weight u.1 = 1
        · simp [h1]
        · by_cases h2 : Cube.weight u.1 = 2
          · simp [h2]
          · have h3 : Cube.weight u.1 = 3 := by omega
            simp [h3, show Cube.weight (w3Sub 0).1 = 3 by decide]
    rwa [hw3, hprof_eq]
  -- Uncollapse the 8 non-representative weight-≤ 2 slots one by one using decidable `if` maps!
  have hstep (c : NonTop4 → NonTop4) (v v₀ : NonTop4) (hv_le2 : Cube.weight v.1 ≤ 2)
      (hc_v : c v = v₀) (hc_ne : ∀ u, u ≠ v → c u ≠ v)
      (hA_c : rename c A_eq ≠ 0) (hF_c : rename c F_eq = 0) :
      let c' : NonTop4 → NonTop4 := fun u ↦ if u = v then v else c u
      rename c' A_eq ≠ 0 ∧ rename c' F_eq = 0 := by
    intro c'
    have hcomp : update id v v₀ ∘ c' = c := by
      funext u; dsimp only [Function.comp_apply, c']
      by_cases hu : u = v
      · subst hu; simp [hc_v]
      · simp [hu, update_of_ne (hc_ne u hu)]
    have huniq : ∀ u, c' u = v ↔ u = v := fun u ↦ by
      dsimp only [c']; by_cases hu : u = v
      · subst hu; simp
      · simp [hu, hc_ne u hu]
    refine ⟨fun h0 ↦ hA_c ?_, huncoll c' v v₀ hv_le2 huniq (by rwa [hcomp]) (by rwa [hcomp])⟩
    have h1 := congrArg (rename (update id v v₀)) h0
    rwa [map_zero, rename_rename, hcomp] at h1
  let c8 : NonTop4 → NonTop4 := wLowOnNT
  let c7 : NonTop4 → NonTop4 := fun u ↦ if u = w1Sub 1 then w1Sub 1 else c8 u
  let c6 : NonTop4 → NonTop4 := fun u ↦ if u = w1Sub 2 then w1Sub 2 else c7 u
  let c5 : NonTop4 → NonTop4 := fun u ↦ if u = w1Sub 3 then w1Sub 3 else c6 u
  let c4 : NonTop4 → NonTop4 := fun u ↦ if u = w2Sub 0 2 (by decide) then w2Sub 0 2 (by decide) else c5 u
  let c3 : NonTop4 → NonTop4 := fun u ↦ if u = w2Sub 0 3 (by decide) then w2Sub 0 3 (by decide) else c4 u
  let c2 : NonTop4 → NonTop4 := fun u ↦ if u = w2Sub 1 2 (by decide) then w2Sub 1 2 (by decide) else c3 u
  let c1 : NonTop4 → NonTop4 := fun u ↦ if u = w2Sub 1 3 (by decide) then w2Sub 1 3 (by decide) else c2 u
  let c0 : NonTop4 → NonTop4 := fun u ↦ if u = w2Sub 2 3 (by decide) then w2Sub 2 3 (by decide) else c1 u
  have h7 := hstep c8 (w1Sub 1) (w1Sub 0) (by decide) (by decide) (by decide) hA_onNT_ne hF_onNT0
  have h6 := hstep c7 (w1Sub 2) (w1Sub 0) (by decide) (by decide) (by decide) h7.1 h7.2
  have h5 := hstep c6 (w1Sub 3) (w1Sub 0) (by decide) (by decide) (by decide) h6.1 h6.2
  have h4 := hstep c5 (w2Sub 0 2 (by decide)) (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide) h5.1 h5.2
  have h3 := hstep c4 (w2Sub 0 3 (by decide)) (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide) h4.1 h4.2
  have h2 := hstep c3 (w2Sub 1 2 (by decide)) (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide) h3.1 h3.2
  have h1 := hstep c2 (w2Sub 1 3 (by decide)) (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide) h2.1 h2.2
  have h0 := hstep c1 (w2Sub 2 3 (by decide)) (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide) h1.1 h1.2
  have hF0 : rename c0 F_eq = 0 := h0.2
  intro Y z
  have hev := congrArg (MvPolynomial.eval (update Y (w3Sub 0) z)) hF0
  rw [map_zero, eval_rename] at hev
  dsimp only [F_eq, A_eq, B_eq] at hev
  rw [map_add, map_mul, map_mul, eval_poly_aeval_X, eval_poly_aeval_X, eval_rename, eval_rename] at hev
  have hc0_eq : (update Y (w3Sub 0) z ∘ c0) (w3Sub 0) = z := by
    have hc0w : c0 (w3Sub 0) = w3Sub 0 := by decide
    simp [Function.comp_apply, hc0w]
  have hc0_comp : (update Y (w3Sub 0) z ∘ c0) ∘ eqMap =
      fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else z := by
    funext u; dsimp only [Function.comp_apply]
    have hcase : (Cube.weight u.1 ≤ 2 ∧ c0 (eqMap u) = u ∧ u ≠ w3Sub 0) ∨
        (¬ Cube.weight u.1 ≤ 2 ∧ c0 (eqMap u) = w3Sub 0) := by revert u; decide
    rcases hcase with ⟨hle, hcu, hne⟩ | ⟨hgt, hcu⟩
    · simp [hle, hcu, update_of_ne hne]
    · simp [hgt, hcu]
  rwa [hc0_eq, hc0_comp] at hev

set_option maxHeartbeats 1200000 in
/-- **Nonconstant `κ(b, s, w)` Reduction (Astra #11 §2.2–§2.3):**
Any coprime `(S_κ, P_κ)` with `S_κ ≠ 0`, `ConstG0 Q S_κ P_κ`, and nonconstant `P_κ / S_κ`
forces `wronskian1 Q = 0`, `S_f(z) B(Y; z,z,z,z) + P_f(z) A(Y; z,z,z,z) = 0`, and
`0, 1 ∉ S_κ.vars, P_κ.vars`, and is then killed by **Theorem 1C** (`false_of_core_ratKwG0`)! -/
private theorem false_of_nonconst_coprime_constG0 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hSupp : SingW3SuppEq Q {1})
    (hH_ne : ¬ InactiveLagHessZero Q)
    {S_κ P_κ : MvPolynomial (Fin 3) K} (hSk_ne : S_κ ≠ 0)
    (hcop_k : ∀ r : MvPolynomial (Fin 3) K, r ∣ P_κ → r ∣ S_κ → IsUnit r)
    (hnonconst : ∃ j : Fin 3, S_κ * pderiv j P_κ - P_κ * pderiv j S_κ ≠ 0)
    (hG0 : ConstG0 Q S_κ P_κ) :
    False := by
  have hMA := hC.multiAffine
  have hg1 : clearedGradX Q (lagW3 1) ≠ 0 := (hSupp 1).mpr (by simp)
  have hg0 : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne; exact absurd ((hSupp 0).mp hne) (by decide)
  have hWy1_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 1)) ≠ 0 := by
    have hwLow := wLowWronskian_ne_of_clearedGradX_ne hMA hα hΔ (w3Sub 1) hg1
    intro h0; apply hwLow
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 :=
      funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, h0, map_zero]
  have hWy0_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0 :=
    s1Alive_y0_of_s1Alive_y1 hC hWy1_s1
  obtain ⟨d, S₃, P₃, hd_ne, hS3_ne, hα_eq, hβ_eq, hcop3, hS0, hP0⟩ :=
    exists_coprime_SP_of_wronskian0_pk hα hW0
  have hS3_indep0 (a b c : K) : eval ![a, b, c] S₃ = eval ![0, b, c] S₃ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hS0
      · rfl
      · rfl
  have hP3_indep0 (a b c : K) : eval ![a, b, c] P₃ = eval ![0, b, c] P₃ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hP0
      · rfl
      · rfl
  -- Step A: Prove `A|_{𝒢₀} ≢ 0` (from `S_κ ≠ 0` + Fact E `hWy0_s1 ≠ 0`), then pull back to `d0a01Collapse5`
  -- at `x₃ = φ(x₁, x₂)` to get `S_κ(x₁, x₂, φ) B(Y; κ₀) + P_κ(x₁, x₂, φ) A(Y; κ₀) = 0` for ALL `Y`!
  have hdeg_s1 (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
      (rename s1Collapse4 R).degreeOf (w3Sub 0) ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 R (w3Sub 0)
      (fun u hu ↦ (show ∀ v : NonTop4, s1Collapse4 v = s1Collapse4 (w3Sub 0) ↔ v = w3Sub 0 by decide) u |>.mp hu)
    rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at h1
    exact h1.trans hR
  have hdegA_s1 := hdeg_s1 (topASub Q) (degreeOf_topASub_le_one hMA (w3Sub 0))
  let embS_nt : Fin 3 → NonTop4 := ![bSub, w1Sub 1, w2Sub 1 2 (by decide)]
  have hembS_nt_inj : Injective embS_nt := by decide
  let A_G0_nt : MvPolynomial NonTop4 K :=
    rename embS_nt S₃ * evalZeroVar (w3Sub 0) (rename s1Collapse4 (topASub Q)) +
    rename embS_nt P₃ * pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q))
  have hA_G0_ne : A_G0_nt ≠ 0 := by
    intro h0; apply hWy0_s1
    let embα_nt : Fin 3 → NonTop4 := ![w3Sub 1, w1Sub 1, w2Sub 1 2 (by decide)]
    have hembα_nt_inj : Injective embα_nt := by decide
    have hα_nt : rename embα_nt (allDegAlpha Q) ≠ 0 := fun h ↦
      hα (MvPolynomial.rename_injective embα_nt hembα_nt_inj (h.trans (map_zero _).symm))
    have hSk_nt : rename embS_nt S_κ ≠ 0 := fun h ↦
      hSk_ne (MvPolynomial.rename_injective embS_nt hembS_nt_inj (h.trans (map_zero _).symm))
    refine s1W_y0_eq_zero_of_both_vanish_G0 (P₃ := P₃) hMA hS3_ne hS0 (mul_ne_zero hSk_nt hα_nt) fun g hg hSg ↦ ?_
    rw [map_mul, eval_rename, eval_rename] at hg
    have hc3 : g ∘ embS_nt = ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] := by
      funext i; fin_cases i <;> rfl
    have hcα : g ∘ embα_nt = ![g (w3Sub 1), g (w1Sub 1), g (w2Sub 1 2 (by decide))] := by
      funext i; fin_cases i <;> rfl
    have hSkg : eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S_κ ≠ 0 := by
      rw [← hc3]; exact left_ne_zero_of_mul hg
    have hαg : eval ![g (w3Sub 1), g (w1Sub 1), g (w2Sub 1 2 (by decide))] (allDegAlpha Q) ≠ 0 := by
      rw [← hcα]; exact right_ne_zero_of_mul hg
    have hA_ev : eval (update g (w3Sub 0) (eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] P₃ /
        eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃)) (rename s1Collapse4 (topASub Q)) = 0 := by
      have hev := congrArg (MvPolynomial.eval g) h0
      dsimp only [A_G0_nt] at hev
      rw [map_zero, map_add, map_mul, map_mul, eval_rename, eval_rename, hc3, hS3_indep0, hP3_indep0] at hev
      rw [eval_update_linear hdegA_s1]
      field_simp [hSg]; linear_combination hev
    have hB_ev : eval (update g (w3Sub 0) (eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] P₃ /
        eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃)) (rename s1Collapse4 (topBSub Q)) = 0 := by
      have hαv := congrArg (MvPolynomial.eval ![g (w3Sub 1), g (w1Sub 1), g (w2Sub 1 2 (by decide))]) hα_eq
      have hβv := congrArg (MvPolynomial.eval ![g (w3Sub 1), g (w1Sub 1), g (w2Sub 1 2 (by decide))]) hβ_eq
      rw [map_mul, hS3_indep0] at hαv; rw [map_neg, map_mul, hP3_indep0] at hβv
      have hd_ev : eval ![g (w3Sub 1), g (w1Sub 1), g (w2Sub 1 2 (by decide))] d ≠ 0 :=
        left_ne_zero_of_mul (hαv ▸ hαg)
      have hr_eq : -eval ![g (w3Sub 1), g (w1Sub 1), g (w2Sub 1 2 (by decide))] (allDegBeta Q) /
          eval ![g (w3Sub 1), g (w1Sub 1), g (w2Sub 1 2 (by decide))] (allDegAlpha Q) =
          eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] P₃ /
            eval ![0, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ := by
        rw [hαv, hβv]; field_simp [hd_ev, hSg]
      have hrel := hG0.2 g (g (w3Sub 1)) hαg
      dsimp only at hrel; rw [hr_eq, hA_ev, mul_zero, add_zero] at hrel
      exact (mul_eq_zero.mp hrel).resolve_left hSkg
    exact ⟨hA_ev, hB_ev⟩
  -- Pull `A_G0_nt` back along `collEmb d0a01Collapse5 s1Collapse4 m` (`m = 2, 3, 4`)!
  have hA_Lm_ne (m : Fin 5) (hm : m ≠ 0) :
      rename (collEmb d0a01Collapse5 s1Collapse4 m) A_G0_nt ≠ 0 := fun h0 ↦
    hA_G0_ne (MvPolynomial.rename_injective _ (collEmb_d0a01_inj m hm) (h0.trans (map_zero _).symm))
  have hA_Lm_no_e02 (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) :
      edgeY5 0 2 (by decide) ∉ (rename (collEmb d0a01Collapse5 s1Collapse4 m) A_G0_nt).vars := by
    intro hmem
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hmem)
    have hu_ne : u ≠ w3Sub 0 := by
      intro h; subst h
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with h1 | h2
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h1a)
          fin_cases i <;> exact (by decide : _ ≠ w3Sub 0) hi
        · exact notMem_vars_evalZeroVar (w3Sub 0) _ h1b
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h2a)
          fin_cases i <;> exact (by decide : _ ≠ w3Sub 0) hi
        · exact notMem_vars_pderiv_of_degreeOf_le_one hdegA_s1 h2b
    have hfix : s1Collapse4 u = u := by
      by_contra hne_fix
      have hne_w30 : u ≠ w3Sub 0 := fun h ↦ hne_fix (by rw [h]; decide)
      have hnot_F : u ∉ (rename s1Collapse4 (topASub Q)).vars := fun hm ↦ by
        obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact hne_fix (by rw [← hw]; exact s1Collapse4_idem_pk w)
      have hpd_F : pderiv u (rename s1Collapse4 (topASub Q)) = 0 :=
        MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot_F
      have hnot_pd : u ∉ (pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q))).vars :=
        notMem_vars_of_pderiv_eq_zero_pk u (by rw [pderiv_comm_pk, hpd_F, map_zero])
      have hnot_ez : u ∉ (evalZeroVar (w3Sub 0) (rename s1Collapse4 (topASub Q))).vars := by
        have heq_ez : evalZeroVar (w3Sub 0) (rename s1Collapse4 (topASub Q)) =
            rename s1Collapse4 (topASub Q) -
              X (w3Sub 0) * pderiv (w3Sub 0) (rename s1Collapse4 (topASub Q)) := by
          have := eq_X_mul_pderiv_add_evalZeroVar hdegA_s1
          linear_combination -this
        rw [heq_ez, sub_eq_add_neg]; intro hm
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with h1 | h2
        · exact hnot_F h1
        · rw [MvPolynomial.vars_neg] at h2
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
          · rw [MvPolynomial.vars_X] at h2a; exact hne_w30 (Finset.mem_singleton.mp h2a)
          · exact hnot_pd h2b
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hu) with h1 | h2
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h1a)
          apply hne_fix; rw [← hi]; fin_cases i <;> decide
        · exact hnot_ez h1b
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h2a)
          apply hne_fix; rw [← hi]; fin_cases i <;> decide
        · exact hnot_pd h2b
    have hfac := d0a01_lower_succ_fac m (by rcases hm with rfl | rfl | rfl <;> decide) u
    rw [hfix] at hfac
    exact d0a01_Lm_not_e02 m hm u hu_ne (hfac.trans heq)
  -- Get the peeled `d0a01` relation!
  have hmain_d0a01 := d0_peeled_linear_rel_on_U0 hC hα hΔ hS3_ne hα_eq hβ_eq hS0 hP0 hG0 hWy0_s1
    1 (by decide) d0a01Collapse5 (edgeY5 0 1 (by decide)) (edgeY5 0 2 (by decide)) (w3Sub 0) 0 hg0
    d0a01_upSlot_inc.1 d0a01_upSlot_inc.2.1 d0a01_dist_verts d0a01_L0_axis_eq
    d0a01_lower_succ_fac collEmb_d0a01_inj d0a01_e01_uniq_L1 d0a01_e01_not_other d0a01_e01_not_up0
    d0a01_up1_le2_fac d0a01_up1_le2_inj d0a01_up1_coll_params
    2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (edgeY5 1 2 (by decide)) (edgeY5 1 3 (by decide)) (edgeY5 1 4 (by decide)) (w3Sub 1) hWy1_s1
    d0a01_e12_uniq d0a01_e13_uniq d0a01_e14_uniq
    (d0a01_e1k_not_up1 2 (by decide) (by decide))
    (d0a01_e1k_not_up1 3 (by decide) (by decide))
    (d0a01_e1k_not_up1 4 (by decide) (by decide))
    (d0a01_e1k_not_lower 2 (by decide) (by decide))
    (fun m hmr _ hm2 ↦ d0a01_e1k_not_lower 3 (by decide) (by decide) m hmr hm2)
    (fun m hmr _ _ hm3 ↦ d0a01_e1k_not_lower 4 (by decide) (by decide) m hmr hm3)
    d0a01_not2_Lk1 d0a01_not3_Lk1 d0a01_not3_Lk2
    d0a01_upSlot_inc.2.2.1 d0a01_upSlot_inc.2.2.2.1 d0a01_upSlot_inc.2.2.2.2
  -- Build the universal cleared identity `hUniv`:
  -- For EVERY `(x₀, x₁, x₂)` with `S₃(0, x₁, x₂) ≠ 0` and `S_κ(x₀, x₁, x₂) ≠ 0`, and EVERY `Y : NonTop4 → K`,
  -- setting `r = φ(x₁, x₂)` and `κ₀ = P_κ(x₀, x₁, x₂) / S_κ(x₀, x₁, x₂)`:
  -- `S_κ(x₁, x₂, r) * B(Y; κ₀) + P_κ(x₁, x₂, r) * A(Y; κ₀) = 0`!
  have hUniv : ∀ (x₀ x₁ x₂ : K) (Y : NonTop4 → K),
      eval ![0, x₁, x₂] S₃ ≠ 0 → eval ![x₀, x₁, x₂] S_κ ≠ 0 →
      let r := eval ![0, x₁, x₂] P₃ / eval ![0, x₁, x₂] S₃
      let κ₀ := eval ![x₀, x₁, x₂] P_κ / eval ![x₀, x₁, x₂] S_κ
      eval ![x₁, x₂, r] S_κ * eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (topBSub Q) +
        eval ![x₁, x₂, r] P_κ * eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (topASub Q) = 0 := by
    -- Clear `S₃` and `S_κ` into a single polynomial `H_univ : MvPolynomial (InitialVertex 4) K`!
    let emb012 : Fin 3 → InitialVertex 4 := ![emptyInit, w1Init 1, w2Init 1 2 (by decide)]
    have hemb012_inj : Injective emb012 := by decide
    let S3_iv : MvPolynomial (InitialVertex 4) K := rename emb012 S₃
    let P3_iv : MvPolynomial (InitialVertex 4) K := rename emb012 P₃
    let Sk_iv : MvPolynomial (InitialVertex 4) K := rename emb012 S_κ
    let Pk_iv : MvPolynomial (InitialVertex 4) K := rename emb012 P_κ
    let clearFin3 (F : MvPolynomial (Fin 3) K) : MvPolynomial (InitialVertex 4) K :=
      ∑ m ∈ F.support, C (F.coeff m) *
        X (w1Init 1) ^ m 0 * X (w2Init 1 2 (by decide)) ^ m 1 *
        P3_iv ^ m 2 * S3_iv ^ (F.degreeOf 2 - m 2)
    have hclearFin3_ev (F : MvPolynomial (Fin 3) K) (a : InitialData 4 K)
        (hS3a : eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃ ≠ 0) :
        eval a (clearFin3 F) = eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃ ^ F.degreeOf 2 *
          eval ![a (w1Init 1), a (w2Init 1 2 (by decide)),
            eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] P₃ /
              eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃] F := by
      have hc : a ∘ emb012 = ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] := by
        funext i; fin_cases i <;> rfl
      dsimp only [clearFin3, S3_iv, P3_iv]
      rw [map_sum]
      conv_rhs => arg 2; rw [F.as_sum, map_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle : m 2 ≤ F.degreeOf 2 := MvPolynomial.le_degreeOf_of_mem_support 2 hm
      rw [map_mul, map_mul, map_mul, map_mul, eval_C, map_pow, map_pow, map_pow, map_pow,
        eval_X, eval_X, eval_rename, eval_rename, hc, hS3_indep0, hP3_indep0, eval_monomial]
      have hmprod : (m.prod fun i e ↦ (![a (w1Init 1), a (w2Init 1 2 (by decide)),
            eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] P₃ /
              eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃] : Fin 3 → K) i ^ e) =
          a (w1Init 1) ^ m 0 * a (w2Init 1 2 (by decide)) ^ m 1 *
          (eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] P₃ /
            eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃) ^ m 2 := by
        rw [Finsupp.prod]
        have hsub : (∏ i ∈ m.support, (![a (w1Init 1), a (w2Init 1 2 (by decide)),
            eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] P₃ /
              eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃] : Fin 3 → K) i ^ m i) =
            ∏ i : Fin 3, (![a (w1Init 1), a (w2Init 1 2 (by decide)),
              eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] P₃ /
                eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃] : Fin 3 → K) i ^ m i :=
          Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
        rw [hsub, Fin.prod_univ_three]; rfl
      rw [hmprod, div_pow]
      have hpow : eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃ ^ F.degreeOf 2 =
          eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃ ^ (F.degreeOf 2 - m 2) *
            eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃ ^ m 2 := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]; field_simp [pow_ne_zero (m 2) hS3a]
    let clearTopU0 (R : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
      ∑ m ∈ R.support, C (R.coeff m) *
        ∏ v : NonTop4,
          if hv : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
            X ⟨Fin.insertNth 0 true v.1, hv⟩ ^ m v
          else if m v = 0 then Sk_iv else Pk_iv
    have hclearTopU0_ev (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
        (a : InitialData 4 K) (hSka : eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ ≠ 0) :
        eval a (clearTopU0 R) = eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ ^ 4 *
          eval (fun u : NonTop4 ↦
            if hu : Cube.weight (Fin.insertNth 0 true u.1) < 4 then a ⟨Fin.insertNth 0 true u.1, hu⟩
            else eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] P_κ /
              eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ) R := by
      have hc : a ∘ emb012 = ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] := by
        funext i; fin_cases i <;> rfl
      dsimp only [clearTopU0, Sk_iv, Pk_iv]
      rw [map_sum]; conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [map_mul, eval_C, map_prod, eval_monomial]
      have hcard : (Finset.univ.filter (fun v : NonTop4 ↦ ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4)).card = 4 := by
        decide
      have hS4 : eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ ^ 4 =
          ∏ _v ∈ Finset.univ.filter (fun v : NonTop4 ↦ ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4),
            eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ := by
        rw [Finset.prod_const, hcard]
      have hsupp : (m.prod fun v e ↦ (if hu : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
            a ⟨Fin.insertNth 0 true v.1, hu⟩
          else eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] P_κ /
            eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ) ^ e) =
          ∏ v : NonTop4, (if hu : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
            a ⟨Fin.insertNth 0 true v.1, hu⟩
          else eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] P_κ /
            eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ) ^ m v := by
        rw [Finsupp.prod]
        exact Finset.prod_subset (Finset.subset_univ _) fun v _ hv ↦ by rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
      rw [hS4, hsupp, mul_left_comm]
      have hmp :
          (∏ _v ∈ Finset.univ.filter (fun v : NonTop4 ↦ ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4),
            eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ) *
          (∏ v : NonTop4, (if hu : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
            a ⟨Fin.insertNth 0 true v.1, hu⟩
          else eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] P_κ /
            eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ) ^ m v) =
          ∏ v : NonTop4, (if ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 then
              eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ else 1) *
            (if hu : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
              a ⟨Fin.insertNth 0 true v.1, hu⟩
            else eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] P_κ /
              eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ) ^ m v := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
      rw [hmp]; congr 1
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hv : Cube.weight (Fin.insertNth 0 true v.1) < 4
      · have h1 : (if h : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
              X ⟨Fin.insertNth 0 true v.1, h⟩ ^ m v else if m v = 0 then rename emb012 S_κ else rename emb012 P_κ) =
            X ⟨Fin.insertNth 0 true v.1, hv⟩ ^ m v := by split_ifs; rfl
        have h2 : (if ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 then
              eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ else 1) = 1 := by
          split_ifs; rfl
        have h3 : (if hu : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
              a ⟨Fin.insertNth 0 true v.1, hu⟩
            else eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] P_κ /
              eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ) =
            a ⟨Fin.insertNth 0 true v.1, hv⟩ := by split_ifs; rfl
        rw [h1, h2, h3, one_mul, map_pow, eval_X]
      · have h2 : (if ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 then
              eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ else 1) =
            eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ := by split_ifs; rfl
        have h3 : (if hu : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
              a ⟨Fin.insertNth 0 true v.1, hu⟩
            else eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] P_κ /
              eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ) =
            eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] P_κ /
              eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ := by split_ifs; rfl
        rw [h2, h3]
        have hdle : m v ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support v hm).trans (hR v)
        by_cases hmv0 : m v = 0
        · have h1 : (if h : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
                X ⟨Fin.insertNth 0 true v.1, h⟩ ^ m v else if m v = 0 then rename emb012 S_κ else rename emb012 P_κ) =
              rename emb012 S_κ := by split_ifs; rfl
          rw [h1, eval_rename, hc, hmv0, pow_zero, mul_one]
        · have hmv1 : m v = 1 := by omega
          have h1 : (if h : Cube.weight (Fin.insertNth 0 true v.1) < 4 then
                X ⟨Fin.insertNth 0 true v.1, h⟩ ^ m v else if m v = 0 then rename emb012 S_κ else rename emb012 P_κ) =
              rename emb012 P_κ := by split_ifs; rfl
          rw [h1, eval_rename, hc, hmv1, pow_one]; field_simp [hSka]
    let H_univ : MvPolynomial (InitialVertex 4) K :=
      clearFin3 S_κ * S3_iv ^ P_κ.degreeOf 2 * clearTopU0 (topBSub Q) +
      clearFin3 P_κ * S3_iv ^ S_κ.degreeOf 2 * clearTopU0 (topASub Q)
    -- Guard polynomial: `allDegAlpha(emptyInit, w1Init 1, w2Init 1 2) * Sk_iv * A_L2 * A_L3 * A_L4 ≠ 0`!
    have hα_iv : rename emb012 (allDegAlpha Q) ≠ 0 := fun h0 ↦
      hα (MvPolynomial.rename_injective emb012 hemb012_inj (h0.trans (map_zero _).symm))
    have hSk_iv : Sk_iv ≠ 0 := fun h0 ↦
      hSk_ne (MvPolynomial.rename_injective emb012 hemb012_inj (h0.trans (map_zero _).symm))
    let G_u : MvPolynomial (InitialVertex 4) K :=
      rename emb012 (allDegAlpha Q) * Sk_iv *
      rename (collEmb d0a01Collapse5 s1Collapse4 2) A_G0_nt *
      rename (collEmb d0a01Collapse5 s1Collapse4 3) A_G0_nt *
      rename (collEmb d0a01Collapse5 s1Collapse4 4) A_G0_nt
    have hGu_ne : G_u ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα_iv hSk_iv)
        (hA_Lm_ne 2 (by decide))) (hA_Lm_ne 3 (by decide))) (hA_Lm_ne 4 (by decide))
    have hH_univ0 : H_univ = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGu_ne fun a ha ↦ ?_
      have hc012 : a ∘ emb012 = ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] := by
        funext i; fin_cases i <;> rfl
      rw [map_mul, map_mul, map_mul, map_mul, eval_rename, eval_rename, hc012] at ha
      have hαa : eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] (allDegAlpha Q) ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have hSka : eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have hAL2 : eval a (rename (collEmb d0a01Collapse5 s1Collapse4 2) A_G0_nt) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have hAL3 : eval a (rename (collEmb d0a01Collapse5 s1Collapse4 3) A_G0_nt) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      have hAL4 : eval a (rename (collEmb d0a01Collapse5 s1Collapse4 4) A_G0_nt) ≠ 0 :=
        right_ne_zero_of_mul ha
      have hαv := congrArg (MvPolynomial.eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))]) hα_eq
      have hβv := congrArg (MvPolynomial.eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))]) hβ_eq
      rw [map_mul, hS3_indep0] at hαv; rw [map_neg, map_mul, hP3_indep0] at hβv
      have hd_ev : eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] d ≠ 0 :=
        left_ne_zero_of_mul (hαv ▸ hαa)
      have hS3a : eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃ ≠ 0 :=
        right_ne_zero_of_mul (hαv ▸ hαa)
      set r := eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] P₃ /
        eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃
      set κ₀ := eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] P_κ /
        eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ
      have hr_eq : -eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] (allDegBeta Q) /
          eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] (allDegAlpha Q) = r := by
        dsimp only [r]; rw [hαv, hβv]; field_simp [hd_ev, hS3a]
      -- Set `a' := update a (edgeY5 0 2) r`!
      let a' : InitialData 4 K := update a (edgeY5 0 2 (by decide)) r
      have ha'_L (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) :
          eval (a' ∘ d0a01Collapse5) (lowerA4 (polyFn Q) m) ≠ 0 ∧
          lowerZ Q id (a' ∘ d0a01Collapse5) m = κ₀ := by
        have hm0 : m ≠ 0 := by rcases hm with rfl | rfl | rfl <;> decide
        have hALm : eval a (rename (collEmb d0a01Collapse5 s1Collapse4 m) A_G0_nt) ≠ 0 := by
          rcases hm with rfl | rfl | rfl; exact hAL2; exact hAL3; exact hAL4
        have hALm' : eval a' (rename (collEmb d0a01Collapse5 s1Collapse4 m) A_G0_nt) ≠ 0 := by
          rwa [show eval a' (rename (collEmb d0a01Collapse5 s1Collapse4 m) A_G0_nt) =
              eval a (rename (collEmb d0a01Collapse5 s1Collapse4 m) A_G0_nt) from
            eval_congr_vars fun w hw ↦ update_of_ne (fun h ↦ hA_Lm_no_e02 m hm (by rw [← h]; exact hw)) r a]
        let g_m : NonTop4 → K := a' ∘ collEmb d0a01Collapse5 s1Collapse4 m
        have hgm_params : g_m bSub = a emptyInit ∧ g_m (w1Sub 1) = a (w1Init 1) ∧
            g_m (w2Sub 1 2 (by decide)) = a (w2Init 1 2 (by decide)) ∧ g_m (w3Sub 0) = r := by
          have hp := d0a01_Lm_params m hm
          have hf0 := d0a01_lower_succ_fac m hm0 bSub
          have hf1 := d0a01_lower_succ_fac m hm0 (w1Sub 1)
          have hf2 := d0a01_lower_succ_fac m hm0 (w2Sub 1 2 (by decide))
          have hf3 := d0a01_lower_succ_fac m hm0 (w3Sub 0)
          rw [show s1Collapse4 bSub = bSub by decide] at hf0
          rw [show s1Collapse4 (w1Sub 1) = w1Sub 1 by decide] at hf1
          rw [show s1Collapse4 (w2Sub 1 2 (by decide)) = w2Sub 1 2 (by decide) by decide] at hf2
          rw [show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide] at hf3
          dsimp only [g_m, Function.comp_apply, a']
          rw [← hf0, ← hf1, ← hf2, ← hf3, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
          refine ⟨update_of_ne (by decide) r a, update_of_ne (by decide) r a,
            update_of_ne (by decide) r a, update_self _ _ _⟩
        have hcomp_Lm : a' ∘ d0a01Collapse5 ∘ lowerInitSub m = update g_m (w3Sub 0) r ∘ s1Collapse4 := by
          have hself : update g_m (w3Sub 0) r = g_m := by
            conv_lhs => arg 3; rw [← hgm_params.2.2.2]
            exact update_eq_self _ _
          rw [hself]
          funext u; dsimp only [Function.comp_apply, g_m]
          exact congrArg a' (d0a01_lower_succ_fac m hm0 u)
        have hAm_ne : eval (a' ∘ d0a01Collapse5) (lowerA4 (polyFn Q) m) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename]
          change eval (a' ∘ d0a01Collapse5 ∘ lowerInitSub m) (topASub Q) ≠ 0
          rw [hcomp_Lm, ← eval_rename, eval_update_linear hdegA_s1]
          rw [eval_rename] at hALm'
          change eval g_m A_G0_nt ≠ 0 at hALm'
          dsimp only [A_G0_nt] at hALm'
          rw [map_add, map_mul, map_mul, eval_rename, eval_rename] at hALm'
          have hcg : g_m ∘ embS_nt = ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] := by
            funext i; fin_cases i
            · exact hgm_params.1
            · exact hgm_params.2.1
            · exact hgm_params.2.2.1
          rw [hcg, hS3_indep0, hP3_indep0] at hALm'
          intro h0; apply hALm'
          have hmul := congrArg (fun t ↦ eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃ * t) h0
          rw [mul_zero] at hmul; dsimp only [r] at hmul
          field_simp [hS3a] at hmul; linear_combination hmul
        refine ⟨hAm_ne, ?_⟩
        have hG0_m := hG0.2 g_m (a emptyInit) (by rw [hgm_params.2.1, hgm_params.2.2.1]; exact hαa)
        dsimp only at hG0_m
        rw [hgm_params.1, hgm_params.2.1, hgm_params.2.2.1, hr_eq, eval_rename, eval_rename,
          ← hcomp_Lm] at hG0_m
        rw [lowerZ_id_eq hMA]
        change -eval (a' ∘ d0a01Collapse5 ∘ lowerInitSub m) (topBSub Q) /
            eval (a' ∘ d0a01Collapse5 ∘ lowerInitSub m) (topASub Q) = κ₀
        have hAm_ne' : eval (a' ∘ d0a01Collapse5 ∘ lowerInitSub m) (topASub Q) ≠ 0 := by
          rwa [lowerA4_eq_rename_topASub hMA, eval_rename] at hAm_ne
        dsimp only [κ₀]; field_simp [hAm_ne', hSka]; linear_combination -hG0_m
      have hAm_all : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval (a' ∘ d0a01Collapse5) (lowerA4 (polyFn Q) m) ≠ 0 := by
        intro m hm0 hm1
        have hm234 : m = 2 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp at hm0 hm1 ⊢
        exact (ha'_L m hm234).1
      have hpeel := hmain_d0a01.2 a' hAm_all κ₀
      have hemb3_a' : a' ∘ (![w1Init 1, w2Init 1 2 (by decide), edgeY5 0 2 (by decide)] : Fin 3 → InitialVertex 4) =
          ![a (w1Init 1), a (w2Init 1 2 (by decide)), r] := by
        funext i; fin_cases i
        · exact update_of_ne (by decide : w1Init 1 ≠ edgeY5 0 2 (by decide)) r a
        · exact update_of_ne (by decide : w2Init 1 2 (by decide) ≠ edgeY5 0 2 (by decide)) r a
        · exact update_self _ r a
      have hprof_a' : update (upperProf Q (a' ∘ d0a01Collapse5) 0) (w3Sub 0) κ₀ =
          fun u : NonTop4 ↦
            if hu : Cube.weight (Fin.insertNth 0 true u.1) < 4 then a ⟨Fin.insertNth 0 true u.1, hu⟩
            else κ₀ := by
        funext u
        by_cases h0 : u = w3Sub 0
        · subst h0
          rw [update_self]
          have hge : ¬ Cube.weight (Fin.insertNth 0 true (w3Sub 0).1) < 4 := by decide
          simp only [hge, ↓reduceDIte]
        · rw [update_of_ne h0]
          by_cases hu : Cube.weight (Fin.insertNth 0 true u.1) < 4
          · simp only [hu, ↓reduceDIte]
            unfold upperProf collapseUpperProf
            simp only [hu, ↓reduceDIte, Function.comp_apply]
            exact update_of_ne (d0a01_U0_le2_not_base u hu).2.2.2 r a
          · simp only [hu, ↓reduceDIte]
            unfold upperProf collapseUpperProf
            simp only [hu, ↓reduceDIte]
            have hm234 : missCoord (Fin.insertNth 0 true u.1) = 2 ∨
                missCoord (Fin.insertNth 0 true u.1) = 3 ∨
                missCoord (Fin.insertNth 0 true u.1) = 4 := by
              have hm0 := missCoord_ne_of_not_lt_pk 0 u hu
              have hm1 : missCoord (Fin.insertNth 0 true u.1) ≠ 1 := fun h ↦ h0 <| by
                rw [eq_upSlot_of_not_lt_pk 0 u hu, h]; exact d0a01_upSlot_inc.1
              generalize missCoord (Fin.insertNth 0 true u.1) = m at hm0 hm1
              fin_cases m <;> simp at hm0 hm1 ⊢
            exact (ha'_L _ hm234).2
      rw [hemb3_a', hprof_a'] at hpeel
      dsimp only [H_univ, S3_iv]
      rw [map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, eval_rename, hc012,
        hS3_indep0, hclearFin3_ev S_κ a hS3a, hclearFin3_ev P_κ a hS3a,
        hclearTopU0_ev (topBSub Q) (degreeOf_topBSub_le_one hMA) a hSka,
        hclearTopU0_ev (topASub Q) (degreeOf_topASub_le_one hMA) a hSka]
      linear_combination
        eval ![0, a (w1Init 1), a (w2Init 1 2 (by decide))] S₃ ^ (S_κ.degreeOf 2 + P_κ.degreeOf 2) *
          eval ![a emptyInit, a (w1Init 1), a (w2Init 1 2 (by decide))] S_κ ^ 4 * hpeel
    -- Now evaluate `H_univ = 0` at ANY `(x₀, x₁, x₂, Y)`!
    intro x₀ x₁ x₂ Y hS3x hSkx
    let a : InitialData 4 K := fun w ↦
      if w = emptyInit then x₀
      else if w = w1Init 1 then x₁
      else if w = w2Init 1 2 (by decide) then x₂
      else if hw : w.1 0 = true then
        Y ⟨Fin.tail w.1, by
          intro htop
          have hwt : Cube.weight w.1 < 4 := w.2
          have h5 : Cube.weight w.1 = 5 := by
            have hall : ∀ i : Fin 5, w.1 i = true := fun i ↦ by
              refine Fin.cases hw (fun j ↦ ?_) i
              have := congrFun htop j
              exact this
            have hfilt : Finset.univ.filter (fun i : Fin 5 ↦ w.1 i = true) = Finset.univ := by
              ext i; simp [hall i]
            unfold Cube.weight; rw [hfilt]; decide
          omega⟩
      else 0
    have ha0 : a emptyInit = x₀ := by simp [a]
    have ha1 : a (w1Init 1) = x₁ := by simp [a, show w1Init 1 ≠ emptyInit by decide]
    have ha2 : a (w2Init 1 2 (by decide)) = x₂ := by
      simp [a, show w2Init 1 2 (by decide) ≠ emptyInit by decide, show w2Init 1 2 (by decide) ≠ w1Init 1 by decide]
    have haY (u : NonTop4) (hu : Cube.weight (Fin.insertNth 0 true u.1) < 4) :
        a ⟨Fin.insertNth 0 true u.1, hu⟩ = Y u := by
      have hnb := d0a01_U0_le2_not_base u hu
      dsimp only [a]
      simp only [hnb.1, hnb.2.1, hnb.2.2.1, ↓reduceIte]
      have hb0 : (Fin.insertNth 0 true u.1 : Fin 5 → Bool) 0 = true := by simp
      rw [dite_eq_left hb0]
      congr 1
    have hev := congrArg (MvPolynomial.eval a) hH_univ0
    have hc012 : a ∘ emb012 = ![x₀, x₁, x₂] := by funext i; fin_cases i <;> simp [emb012, ha0, ha1, ha2]
    dsimp only [H_univ, S3_iv] at hev
    rw [map_zero, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, eval_rename, hc012,
      hS3_indep0, hclearFin3_ev S_κ a (by rwa [ha1, ha2]), hclearFin3_ev P_κ a (by rwa [ha1, ha2]),
      hclearTopU0_ev (topBSub Q) (degreeOf_topBSub_le_one hMA) a (by rwa [ha0, ha1, ha2]),
      hclearTopU0_ev (topASub Q) (degreeOf_topASub_le_one hMA) a (by rwa [ha0, ha1, ha2]),
      ha0, ha1, ha2] at hev
    have hprof_eq : (fun u : NonTop4 ↦
          if hu : Cube.weight (Fin.insertNth 0 true u.1) < 4 then a ⟨Fin.insertNth 0 true u.1, hu⟩
          else eval ![x₀, x₁, x₂] P_κ / eval ![x₀, x₁, x₂] S_κ) =
        fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else eval ![x₀, x₁, x₂] P_κ / eval ![x₀, x₁, x₂] S_κ := by
      funext u
      by_cases hle : Cube.weight u.1 ≤ 2
      · have hu : Cube.weight (Fin.insertNth 0 true u.1) < 4 :=
          (show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 → Cube.weight (Fin.insertNth 0 true v.1) < 4 by decide) u hle
        simp only [hu, ↓reduceDIte, hle, ↓reduceIte]; exact haY u hu
      · have hge : ¬ Cube.weight (Fin.insertNth 0 true u.1) < 4 :=
          (show ∀ v : NonTop4, ¬ Cube.weight v.1 ≤ 2 → ¬ Cube.weight (Fin.insertNth 0 true v.1) < 4 by decide) u hle
        simp only [hge, ↓reduceDIte, hle, ↓reduceIte]
    rw [hprof_eq] at hev
    have hden : eval ![0, x₁, x₂] S₃ ^ (S_κ.degreeOf 2 + P_κ.degreeOf 2) * eval ![x₀, x₁, x₂] S_κ ^ 4 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hS3x) (pow_ne_zero 4 hSkx)
    have hfac : (eval ![0, x₁, x₂] S₃ ^ (S_κ.degreeOf 2 + P_κ.degreeOf 2) * eval ![x₀, x₁, x₂] S_κ ^ 4) *
        (eval ![x₁, x₂, eval ![0, x₁, x₂] P₃ / eval ![0, x₁, x₂] S₃] S_κ *
          eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else eval ![x₀, x₁, x₂] P_κ / eval ![x₀, x₁, x₂] S_κ) (topBSub Q) +
        eval ![x₁, x₂, eval ![0, x₁, x₂] P₃ / eval ![0, x₁, x₂] S₃] P_κ *
          eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else eval ![x₀, x₁, x₂] P_κ / eval ![x₀, x₁, x₂] S_κ) (topASub Q)) = 0 := by
      have hpa : eval ![0, x₁, x₂] S₃ ^ (S_κ.degreeOf 2 + P_κ.degreeOf 2) =
          eval ![0, x₁, x₂] S₃ ^ S_κ.degreeOf 2 * eval ![0, x₁, x₂] S₃ ^ P_κ.degreeOf 2 := pow_add _ _ _
      rw [hpa]; linear_combination hev
    exact (mul_eq_zero.mp hfac).resolve_left hden
  -- Step B: From `hUniv` + `exists_eval_ne_zero_on_rat_graph` + `hnonconst` ⇒ `W_v(Y; z,z,z,z) = 0` for all 11 weight-≤ 2 `v`!
  have hW_eqLag : ∀ (v : NonTop4), Cube.weight v.1 ≤ 2 → ∀ (Y : NonTop4 → K) (z : K),
      eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else z) (wronskianSub Q v) = 0 := by
    -- Reindex `S₃, P₃` from `(0, s, w)` to `(s, w, 0)` so `2 ∉ vars` for `exists_eval_ne_zero_on_rat_graph`!
    let S3_01 : MvPolynomial (Fin 3) K := rename (![2, 0, 1] : Fin 3 → Fin 3) S₃
    let P3_01 : MvPolynomial (Fin 3) K := rename (![2, 0, 1] : Fin 3 → Fin 3) P₃
    have hS3_01_ne : S3_01 ≠ 0 := fun h0 ↦
      hS3_ne (MvPolynomial.rename_injective _ (by decide) (h0.trans (map_zero _).symm))
    have hS3_01_2 : (2 : Fin 3) ∉ S3_01.vars := fun h2 ↦ by
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h2)
      fin_cases i
      · exact hS0 hi
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)
    have hP3_01_2 : (2 : Fin 3) ∉ P3_01.vars := fun h2 ↦ by
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h2)
      fin_cases i
      · exact hP0 hi
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)
    obtain ⟨a₀, b₀, hS01_ne, hSP_ne⟩ :=
      exists_eval_ne_zero_on_rat_graph hS3_01_ne hS3_01_2 hP3_01_2 hcop_k
    have hS3_ab : eval ![0, a₀, b₀] S₃ ≠ 0 := by
      have hc : (![a₀, b₀, 0] : Fin 3 → K) ∘ (![2, 0, 1] : Fin 3 → Fin 3) = ![0, a₀, b₀] := by
        funext i; fin_cases i <;> rfl
      rwa [eval_rename, hc] at hS01_ne
    have hP3_ab : eval ![a₀, b₀, 0] P3_01 = eval ![0, a₀, b₀] P₃ := by
      have hc : (![a₀, b₀, 0] : Fin 3 → K) ∘ (![2, 0, 1] : Fin 3 → Fin 3) = ![0, a₀, b₀] := by
        funext i; fin_cases i <;> rfl
      rw [eval_rename, hc]
    have hS3_ab_eq : eval ![a₀, b₀, 0] S3_01 = eval ![0, a₀, b₀] S₃ := by
      have hc : (![a₀, b₀, 0] : Fin 3 → K) ∘ (![2, 0, 1] : Fin 3 → Fin 3) = ![0, a₀, b₀] := by
        funext i; fin_cases i <;> rfl
      rw [eval_rename, hc]
    rw [hP3_ab, hS3_ab_eq] at hSP_ne
    -- Build a nonzero polynomial `G_k : MvPolynomial (Fin 3) K` whose nonvanishing guarantees
    -- `S₃(0, x₁, x₂) ≠ 0`, `S_κ(x₀, x₁, x₂) ≠ 0`, and `(S_κ(x₁, x₂, φ), P_κ(x₁, x₂, φ)) ≠ (0, 0)`!
    let clearG (F : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
      ∑ m ∈ F.support, C (F.coeff m) * X 1 ^ m 0 * X 2 ^ m 1 * P₃ ^ m 2 * S₃ ^ (F.degreeOf 2 - m 2)
    have hclearG_ev (F : MvPolynomial (Fin 3) K) (x : Fin 3 → K) (hSx : eval ![0, x 1, x 2] S₃ ≠ 0) :
        eval x (clearG F) = eval ![0, x 1, x 2] S₃ ^ F.degreeOf 2 *
          eval ![x 1, x 2, eval ![0, x 1, x 2] P₃ / eval ![0, x 1, x 2] S₃] F := by
      dsimp only [clearG]
      rw [map_sum]; conv_rhs => arg 2; rw [F.as_sum, map_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle : m 2 ≤ F.degreeOf 2 := MvPolynomial.le_degreeOf_of_mem_support 2 hm
      have hx_eq : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
      have hS3x : eval x S₃ = eval ![0, x 1, x 2] S₃ := by conv_lhs => rw [hx_eq]; exact hS3_indep0 _ _ _
      have hP3x : eval x P₃ = eval ![0, x 1, x 2] P₃ := by conv_lhs => rw [hx_eq]; exact hP3_indep0 _ _ _
      rw [map_mul, map_mul, map_mul, map_mul, eval_C, map_pow, map_pow, map_pow, map_pow,
        eval_X, eval_X, hS3x, hP3x, eval_monomial]
      have hmprod : (m.prod fun i e ↦ (![x 1, x 2, eval ![0, x 1, x 2] P₃ / eval ![0, x 1, x 2] S₃] : Fin 3 → K) i ^ e) =
          x 1 ^ m 0 * x 2 ^ m 1 * (eval ![0, x 1, x 2] P₃ / eval ![0, x 1, x 2] S₃) ^ m 2 := by
        rw [Finsupp.prod]
        have hsub := Finset.prod_subset (Finset.subset_univ m.support)
          (f := fun i : Fin 3 ↦ (![x 1, x 2, eval ![0, x 1, x 2] P₃ / eval ![0, x 1, x 2] S₃] : Fin 3 → K) i ^ m i)
          fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
        rw [hsub, Fin.prod_univ_three]; rfl
      rw [hmprod, div_pow]
      have hpow : eval ![0, x 1, x 2] S₃ ^ F.degreeOf 2 =
          eval ![0, x 1, x 2] S₃ ^ (F.degreeOf 2 - m 2) * eval ![0, x 1, x 2] S₃ ^ m 2 := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]; field_simp [pow_ne_zero (m 2) hSx]
    have hcl_ne : clearG S_κ ≠ 0 ∨ clearG P_κ ≠ 0 := by
      rcases hSP_ne with h1 | h2
      · left; intro h0
        have hev := congrArg (MvPolynomial.eval ![0, a₀, b₀]) h0
        rw [map_zero, hclearG_ev S_κ ![0, a₀, b₀] hS3_ab] at hev
        exact mul_ne_zero (pow_ne_zero _ hS3_ab) h1 hev
      · right; intro h0
        have hev := congrArg (MvPolynomial.eval ![0, a₀, b₀]) h0
        rw [map_zero, hclearG_ev P_κ ![0, a₀, b₀] hS3_ab] at hev
        exact mul_ne_zero (pow_ne_zero _ hS3_ab) h2 hev
    classical
    let H_cl : MvPolynomial (Fin 3) K := if clearG S_κ ≠ 0 then clearG S_κ else clearG P_κ
    have hH_cl_ne : H_cl ≠ 0 := by dsimp only [H_cl]; split_ifs with h; exact h; exact hcl_ne.resolve_left h
    obtain ⟨j₀, hj₀⟩ := hnonconst
    -- Pick a point `x : Fin 3 → K` where `S₃(0, x 1, x 2) ≠ 0`, `S_κ(x) ≠ 0`, `H_cl(x) ≠ 0`, and `W_{j₀}(x) ≠ 0`!
    -- Even better: for ANY `v, Y`, let `Pz(z) := W_v(Y; z, z, z, z) : Polynomial K`;
    -- if `Pz ≠ 0`, `rat_root_kill` in coordinate `j₀` kills `W_{j₀}(x)`, contradiction!
    have hW_at_k0 (v : NonTop4) (hv : Cube.weight v.1 ≤ 2) (Y : NonTop4 → K) (x : Fin 3 → K)
        (hSx : eval ![0, x 1, x 2] S₃ ≠ 0) (hSkx : eval ![x 0, x 1, x 2] S_κ ≠ 0)
        (hHclx : eval x H_cl ≠ 0) :
        eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else eval ![x 0, x 1, x 2] P_κ / eval ![x 0, x 1, x 2] S_κ)
          (wronskianSub Q v) = 0 := by
      have h0 := hUniv (x 0) (x 1) (x 2) (update Y v 0) hSx hSkx
      have h1 := hUniv (x 0) (x 1) (x 2) (update Y v 1) hSx hSkx
      set r := eval ![0, x 1, x 2] P₃ / eval ![0, x 1, x 2] S₃
      set κ₀ := eval ![x 0, x 1, x 2] P_κ / eval ![x 0, x 1, x 2] S_κ
      have hprof_u (t : K) :
          (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then update Y v t u else κ₀) =
          update (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) v t := by
        funext u; by_cases huv : u = v
        · subst huv; simp [hv]
        · simp [update_of_ne huv]
      dsimp only at h0 h1
      rw [hprof_u 0, eval_update_linear (degreeOf_topBSub_le_one hMA v),
        eval_update_linear (degreeOf_topASub_le_one hMA v)] at h0
      rw [hprof_u 1, eval_update_linear (degreeOf_topBSub_le_one hMA v),
        eval_update_linear (degreeOf_topASub_le_one hMA v)] at h1
      have hez : eval ![x 1, x 2, r] S_κ *
            eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (evalZeroVar v (topBSub Q)) +
          eval ![x 1, x 2, r] P_κ *
            eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (evalZeroVar v (topASub Q)) = 0 := by
        linear_combination h0
      have hpd : eval ![x 1, x 2, r] S_κ *
            eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (pderiv v (topBSub Q)) +
          eval ![x 1, x 2, r] P_κ *
            eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (pderiv v (topASub Q)) = 0 := by
        linear_combination h1 - h0
      have hW_eq : eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (wronskianSub Q v) =
          eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (pderiv v (topASub Q)) *
            eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (evalZeroVar v (topBSub Q)) -
          eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (evalZeroVar v (topASub Q)) *
            eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (pderiv v (topBSub Q)) := by
        unfold wronskianSub
        have hlinA := congrArg (MvPolynomial.eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀))
          (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA v))
        have hlinB := congrArg (MvPolynomial.eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀))
          (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA v))
        simp only [map_sub, map_add, map_mul, eval_X] at hlinA hlinB ⊢
        linear_combination
          eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (pderiv v (topASub Q)) * hlinB -
          eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (pderiv v (topBSub Q)) * hlinA
      have hSPx : eval ![x 1, x 2, r] S_κ ≠ 0 ∨ eval ![x 1, x 2, r] P_κ ≠ 0 := by
        dsimp only [H_cl] at hHclx
        split_ifs at hHclx with hcs
        · left; rw [hclearG_ev S_κ x hSx] at hHclx; exact right_ne_zero_of_mul hHclx
        · right; rw [hclearG_ev P_κ x hSx] at hHclx; exact right_ne_zero_of_mul hHclx
      rw [hW_eq]
      rcases hSPx with hS | hP
      · have hmul : eval ![x 1, x 2, r] S_κ *
            (eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (pderiv v (topASub Q)) *
              eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (evalZeroVar v (topBSub Q)) -
            eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (evalZeroVar v (topASub Q)) *
              eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (pderiv v (topBSub Q))) = 0 := by
          linear_combination
            eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (pderiv v (topASub Q)) * hez -
            eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (evalZeroVar v (topASub Q)) * hpd
        exact (mul_eq_zero.mp hmul).resolve_left hS
      · have hmul : eval ![x 1, x 2, r] P_κ *
            (eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (pderiv v (topASub Q)) *
              eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (evalZeroVar v (topBSub Q)) -
            eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (evalZeroVar v (topASub Q)) *
              eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (pderiv v (topBSub Q))) = 0 := by
          linear_combination
            eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (evalZeroVar v (topBSub Q)) * hpd -
            eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else κ₀) (pderiv v (topBSub Q)) * hez
        exact (mul_eq_zero.mp hmul).resolve_left hP
    intro v hv Y z
    let Pz : Polynomial K :=
      MvPolynomial.aeval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Polynomial.C (Y u) else Polynomial.X)
        (wronskianSub Q v)
    have hPz_ev (t : K) : Pz.eval t =
        eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else t) (wronskianSub Q v) := by
      have haux : ∀ R : MvPolynomial NonTop4 K,
          (MvPolynomial.aeval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Polynomial.C (Y u) else Polynomial.X) R).eval t =
          eval (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then Y u else t) R := fun R ↦ by
        induction R using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
        | mul_X a u ih =>
          rw [map_mul, Polynomial.eval_mul, map_mul, aeval_X, eval_X, ih]; congr 1
          split_ifs <;> simp
      exact haux _
    suffices hPz0 : Pz = 0 by
      have := congrArg (fun f : Polynomial K ↦ f.eval z) hPz0
      rwa [Polynomial.eval_zero, hPz_ev] at this
    by_contra hPz_ne
    -- Pick `x` where `S₃ * S_κ * H_cl * (S_κ * ∂_{j₀} P_κ - P_κ * ∂_{j₀} S_κ) ≠ 0`,
    -- then `clearRatPoly Pz P_κ S_κ = 0` on `S₃ * S_κ * H_cl ≠ 0`, hence `= 0` identically,
    -- contradicting `rat_root_kill` in `j₀`!
    have hcl_Pz0 : clearRatPoly Pz P_κ S_κ = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero (mul_ne_zero hS3_ne hSk_ne) hH_cl_ne) fun x hx ↦ ?_
      rw [map_mul, map_mul] at hx
      have hx_eq : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
      have hSx : eval ![0, x 1, x 2] S₃ ≠ 0 := by
        have := left_ne_zero_of_mul (left_ne_zero_of_mul hx); rwa [hx_eq, hS3_indep0] at this
      have hSkx : eval ![x 0, x 1, x 2] S_κ ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul hx); rwa [hx_eq] at this
      have hHclx : eval x H_cl ≠ 0 := right_ne_zero_of_mul hx
      rw [eval_clearRatPoly Pz P_κ S_κ x (by rwa [hx_eq]), hPz_ev, hx_eq, hW_at_k0 v hv Y x hSx hSkx hHclx, mul_zero]
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hSk_ne hj₀)
    rw [map_mul] at hx
    have hSkx : eval x S_κ ≠ 0 := left_ne_zero_of_mul hx
    have hWx : eval x (S_κ * pderiv j₀ P_κ - P_κ * pderiv j₀ S_κ) ≠ 0 := right_ne_zero_of_mul hx
    let p := polyInVar j₀ x P_κ
    let q := polyInVar j₀ x S_κ
    have hq_ne : q ≠ 0 := fun h0 ↦ hSkx <| by
      have := congrArg (fun f : Polynomial K ↦ f.eval (x j₀)) h0
      rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this
    have hwr0 := rat_root_kill hPz_ne hq_ne fun t hqt ↦ by
      have hSt : eval (update x j₀ t) S_κ ≠ 0 := by rwa [← eval_polyInVar j₀ x S_κ t]
      have hev := congrArg (MvPolynomial.eval (update x j₀ t)) hcl_Pz0
      rw [map_zero, eval_clearRatPoly Pz P_κ S_κ (update x j₀ t) hSt] at hev
      have h0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hSt)
      rwa [← eval_polyInVar j₀ x P_κ t, ← eval_polyInVar j₀ x S_κ t] at h0
    have hev_wr := congrArg (fun f : Polynomial K ↦ f.eval (x j₀)) hwr0
    simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, q,
      ← polyInVar_pderiv_eq_derivative_pk, eval_polyInVar, update_eq_self] at hev_wr
    apply hWx; rw [map_sub, map_mul, map_mul]; linear_combination hev_wr
  -- Step C: From `hW_eqLag` at the layer ⇒ `wronskian1 Q = 0`, extract `S_f, P_f`, and uncollapse 8 times!
  have hW1 : wronskian1 Q = 0 := by
    have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
      hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
    have hA_wLow : rename wLowCollapse (topASub Q) ≠ 0 := wLowA_ne_of_allDegAlpha_ne hMA hα
    have hA4 : allDegA Q ≠ 0 := by
      intro h0; apply hA_wLow
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial (Fin 4) K)) one_ne_zero fun x _ ↦ ?_
      have hx_eq : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [hx_eq, eval_rename_wLowCollapse]
      have hev := congrArg (MvPolynomial.eval ![x 0, x 1, x 2, x 3]) h0
      rw [map_zero] at hev
      -- Note `eval (wLowNonTop x₀ x₁ x₂ x₃) (topASub Q) = eval ![x₀, x₁, x₂, x₃] (allDegA Q)`!
      have hA_eq : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) =
          eval ![x 0, x 1, x 2, x 3] (allDegA Q) := by
        have hlay (b : K) : eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) b) Q =
            eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) +
              b * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) := by
          have hlin := eval_update_linear (hMA top4V) (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) b
          have hu1 : update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) top4V b =
              extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) b := by
            funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
          have hu0 : update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0) top4V 0 =
              extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0 := by
            funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
          rw [hu1] at hlin
          rw [hlin, eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, eval_killVarBT,
            eval_evalZeroVar, hu0]
        have hdec (b : K) : eval (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) b) Q =
            eval ![x 0, x 1, x 2, x 3] (allDegA Q) * b +
              (eval ![x 1, x 2, x 3] (allDegBeta Q) * x 0 + eval ![x 1, x 2, x 3] (allDegDelta Q)) := by
          have hprof : extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) b =
              fun v ↦ (![x 0, x 1, x 2, x 3, b] : Fin 5 → K) (weightFin5 v) := by
            funext v; unfold extTop4 wLowNonTop wLowCollapse; fin_cases v <;> rfl
          rw [hprof, ← eval_layerPoly, layerPoly_eq_allDegDecomp hMA]
          have hm : ((![x 0, x 1, x 2, x 3, b] : Fin 5 → K) ∘ midToFin5) = ![x 1, x 2, x 3] := by
            funext i; fin_cases i <;> rfl
          have hmid : (![x 0, x 1, x 2, x 3] : Fin 4 → K) ∘ (Fin.succ : Fin 3 → Fin 4) = ![x 1, x 2, x 3] := by
            funext i; fin_cases i <;> rfl
          simp only [map_add, map_mul, eval_rename, eval_X, hm]
          have hA_ev : eval ![x 0, x 1, x 2, x 3] (allDegA Q) =
              eval ![x 1, x 2, x 3] (allDegAlpha Q) * x 0 + eval ![x 1, x 2, x 3] (allDegGamma Q) := by
            unfold allDegA; simp only [map_add, map_mul, eval_rename, eval_X, hmid]; rfl
          rw [hA_ev]
          have h0' : (![x 0, x 1, x 2, x 3, b] : Fin 5 → K) 0 = x 0 := rfl
          have h4' : (![x 0, x 1, x 2, x 3, b] : Fin 5 → K) 4 = b := rfl
          rw [h0', h4']; ring
        have e0 := (hlay 0).symm.trans (hdec 0)
        have e1 := (hlay 1).symm.trans (hdec 1)
        linear_combination e1 - e0
      rw [hA_eq]; exact hev
    have hW1_4 : rename (Fin.succ : Fin 3 → Fin 4) (wronskian1 Q) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero (mul_ne_zero hα4 hA4) hA_wLow) fun x hx ↦ ?_
      have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x := by funext i; fin_cases i <;> rfl
      have hx_eq : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [map_mul, map_mul, eval_rename, hmid] at hx
      have hxα : eval (midTriple x) (allDegAlpha Q) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
      have hxA4 : eval x (allDegA Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
      have hxA : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) ≠ 0 := by
        have h1 := right_ne_zero_of_mul hx; rwa [hx_eq, eval_rename_wLowCollapse] at h1
      have hsum := sum_layer_pderiv_splitProfX_eq_wronskian hMA hΔ 1 hxα
      -- Each weight-2 vertex `v` has `eval (splitProfX Q x) (pderiv v Q) = 0` from `hW_eqLag`!
      have hpd_w2 : ∀ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 1),
          eval (splitProfX Q x) (pderiv v Q) = 0 := by
        intro v hv
        have hv_wt : Cube.weight v = 2 := by
          have := (Finset.mem_filter.mp hv).2
          revert v this; decide
        have hv_ne : v ≠ top4V := fun h ↦ by rw [h] at hv_wt; revert hv_wt; decide
        let u : NonTop4 := ⟨v, hv_ne⟩
        have hu_le2 : Cube.weight u.1 ≤ 2 := le_of_eq hv_wt
        have hWu := hW_eqLag u hu_le2 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x 3)
        have hprof_eq : (fun w : NonTop4 ↦ if Cube.weight w.1 ≤ 2 then wLowNonTop (x 0) (x 1) (x 2) (x 3) w else x 3) =
            wLowNonTop (x 0) (x 1) (x 2) (x 3) := by
          funext w; by_cases hle : Cube.weight w.1 ≤ 2
          · simp [hle]
          · have hlt : Cube.weight w.1 < 4 := (show ∀ t : NonTop4, Cube.weight t.1 < 4 by decide) w
            have h3 : Cube.weight w.1 = 3 := by omega
            simp [wLowNonTop, wLowCollapse, h3]
        rw [hprof_eq] at hWu
        have hprof_sp : splitProfX Q x = extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x) := by
          funext w; rw [splitProfX_eq_weightFin5]; unfold extTop4 wLowNonTop wLowCollapse; fin_cases w <;> rfl
        have hext (g : NonTop4 → K) (t : K) :
            eval (extTop4 g t) Q = eval g (topBSub Q) + t * eval g (topASub Q) := by
          have hlin := eval_update_linear (hMA top4V) (extTop4 g 0) t
          have hu1 : update (extTop4 g 0) top4V t = extTop4 g t := by
            funext w; unfold extTop4; by_cases hw : w = top4V <;> simp [hw]
          have hu0 : update (extTop4 g 0) top4V 0 = extTop4 g 0 := by
            funext w; unfold extTop4; by_cases hw : w = top4V <;> simp [hw]
          rw [hu1] at hlin
          rw [hlin, eval_topBSub_eq_eval_killVarBT, eval_topASub_eq_eval_pderiv, eval_killVarBT,
            eval_evalZeroVar, hu0]
        have hBA : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topBSub Q) +
            x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) = 0 := by
          rw [← hext, ← hprof_sp, splitProfX_eq_weightFin5, ← eval_layerPoly, layerPoly_eq_allDegDecomp hMA]
          have hm5 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) ∘ midToFin5 = midTriple x := by
            funext i; fin_cases i <;> rfl
          simp only [map_add, map_mul, eval_rename, eval_X, hm5]
          have h0 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 0 = x 0 := rfl
          have h4 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 4 = x4Val Q x := rfl
          rw [h0, h4]
          have hdisc : eval (midTriple x) (allDegAlpha Q) * eval (midTriple x) (allDegDelta Q) -
              eval (midTriple x) (allDegBeta Q) * eval (midTriple x) (allDegGamma Q) = 0 := by
            have := congrArg (MvPolynomial.eval (midTriple x)) hΔ; simpa [allDegDisc] using this
          unfold x4Val; field_simp [hxα]; linear_combination hdisc
        have hpd_ext : eval (splitProfX Q x) (pderiv v Q) =
            eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv u (topBSub Q)) +
              x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv u (topASub Q)) := by
          rw [hprof_sp]
          have hQ1 := eval_update_linear (hMA u.1) (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x)) 1
          have hQ0 := eval_update_linear (hMA u.1) (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x)) 0
          have hupd (s : K) : update (extTop4 (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (x4Val Q x)) u.1 s =
              extTop4 (update (wLowNonTop (x 0) (x 1) (x 2) (x 3)) u s) (x4Val Q x) := by
            funext w; unfold extTop4
            by_cases hw : w = top4V
            · subst hw; rw [update_of_ne u.2.symm]; simp
            · by_cases hwv : w = u.1
              · subst hwv
                rw [update_self, dite_eq_right (fun h ↦ u.2 h), update_self]
              · have hne : (⟨w, hw⟩ : NonTop4) ≠ u := fun h' ↦ hwv (congrArg Subtype.val h')
                simp [hw, hwv, hne]
          rw [hupd 1, hext] at hQ1; rw [hupd 0, hext] at hQ0
          have hB1 := eval_update_linear (degreeOf_topBSub_le_one hMA u) (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 1
          have hB0 := eval_update_linear (degreeOf_topBSub_le_one hMA u) (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0
          have hA1 := eval_update_linear (degreeOf_topASub_le_one hMA u) (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 1
          have hA0 := eval_update_linear (degreeOf_topASub_le_one hMA u) (wLowNonTop (x 0) (x 1) (x 2) (x 3)) 0
          rw [hB1, hA1] at hQ1; rw [hB0, hA0] at hQ0
          linear_combination -(hQ1 - hQ0)
        have hmul : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) * eval (splitProfX Q x) (pderiv v Q) = 0 := by
          rw [hpd_ext]; unfold wronskianSub at hWu; rw [map_sub, map_mul, map_mul] at hWu
          linear_combination -hWu + eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv u (topASub Q)) * hBA
        exact (mul_eq_zero.mp hmul).resolve_left hxA
      rw [Finset.sum_eq_zero hpd_w2, mul_zero] at hsum
      rw [eval_rename, hmid]
      exact (mul_eq_zero.mp hsum.symm).resolve_left hxA4
    exact MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (hW1_4.trans (map_zero _).symm)
  -- Extract univariate `S_f, P_f` from `wronskian0 Q = 0` and `wronskian1 Q = 0`!
  have hS1_P1 : (1 : Fin 3) ∉ S₃.vars ∧ (1 : Fin 3) ∉ P₃.vars := by
    have hmul : d * d * (S₃ * pderiv 1 P₃ - P₃ * pderiv 1 S₃) = 0 := by
      have hW := hW1; unfold wronskian1 at hW
      rw [hα_eq, hβ_eq, map_neg, Derivation.leibniz, Derivation.leibniz] at hW
      simp only [smul_eq_mul] at hW; linear_combination -hW
    exact notMem_vars_pair_of_wronskian_zero 1 hS3_ne hcop3
      ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd_ne hd_ne))
  obtain ⟨S_f, hSf_eq⟩ := eq_liftVar2_of_notMem_vars hS0 hS1_P1.1
  obtain ⟨P_f, hPf_eq⟩ := eq_liftVar2_of_notMem_vars hP0 hS1_P1.2
  have hSf_ne : S_f ≠ 0 := liftVar2_ne_zero_iff.mp (hSf_eq ▸ hS3_ne)
  rw [hSf_eq] at hα_eq; rw [hPf_eq] at hβ_eq
  -- Uncollapse 8 times to get `S_f(z) B(Y; z,z,z,z) + P_f(z) A(Y; z,z,z,z) = 0`!
  have heqLag := eqLag_uncollapse_8 hMA hα hΔ hSf_ne hα_eq hβ_eq hW_eqLag
  -- Step D: Compare `hUniv` and `heqLag` ⇒ `P_κ(x₁, x₂, f(x₂)) S_f(κ₀) - S_κ(x₁, x₂, f(x₂)) P_f(κ₀) = 0`,
  -- then `rat_root_kill` in `x₀` ⇒ `0 ∉ vars`, then `rat_root_kill` in `x₁` ⇒ `1 ∉ vars` ⇒ **Theorem 1C**!
  have hW2_ne : wronskian2 Q ≠ 0 := wronskian2_ne_zero_of_singW3Supp_1_pk hMA hα hΔ hSupp
  have hSf_Pf_indep (c₁ c₂ : K) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
      Polynomial.C c₁ * S_f - Polynomial.C c₂ * P_f ≠ 0 := by
    intro h0
    by_cases hc2 : c₂ = 0
    · have hc1 : c₁ ≠ 0 := hc.resolve_right (not_not.mpr hc2)
      rw [hc2, map_zero, zero_mul, sub_zero] at h0
      exact hSf_ne ((mul_eq_zero.mp h0).resolve_left (Polynomial.C_ne_zero.mpr hc1))
    · have hP_eq : P_f = Polynomial.C (c₁ / c₂) * S_f := by
        have h1 : Polynomial.C c₂ * P_f = Polynomial.C c₁ * S_f := (sub_eq_zero.mp h0).symm
        calc P_f = Polynomial.C (c₂⁻¹) * (Polynomial.C c₂ * P_f) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc2, map_one, one_mul]
          _ = Polynomial.C (c₂⁻¹) * (Polynomial.C c₁ * S_f) := by rw [h1]
          _ = Polynomial.C (c₁ / c₂) * S_f := by
              rw [← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm c₂⁻¹ c₁]
      apply hW2_ne; unfold wronskian2
      have hPf_lift : liftVar2 P_f = C (c₁ / c₂) * liftVar2 S_f := by
        rw [hP_eq, liftVar2, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]; rfl
      rw [hα_eq, hβ_eq, hPf_lift, map_neg, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
        pderiv_C]
      simp only [smul_eq_mul]; ring
  -- Clear `P_κ(x₁, x₂, f(x₂)) * S_f(κ₀) - S_κ(x₁, x₂, f(x₂)) * P_f(κ₀)` in `MvPolynomial (Fin 3) K`!
  let clF (F : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
    ∑ m ∈ F.support, C (F.coeff m) * X 1 ^ m 0 * X 2 ^ m 1 *
      liftVar2 P_f ^ m 2 * liftVar2 S_f ^ (F.degreeOf 2 - m 2)
  have hclF_ev (F : MvPolynomial (Fin 3) K) (x : Fin 3 → K) (hSx : S_f.eval (x 2) ≠ 0) :
      eval x (clF F) = S_f.eval (x 2) ^ F.degreeOf 2 *
        eval ![x 1, x 2, P_f.eval (x 2) / S_f.eval (x 2)] F := by
    dsimp only [clF]
    rw [map_sum]; conv_rhs => arg 2; rw [F.as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle : m 2 ≤ F.degreeOf 2 := MvPolynomial.le_degreeOf_of_mem_support 2 hm
    rw [map_mul, map_mul, map_mul, map_mul, eval_C, map_pow, map_pow, map_pow, map_pow,
      eval_X, eval_X, eval_liftVar2, eval_liftVar2, eval_monomial]
    have hmprod : (m.prod fun i e ↦ (![x 1, x 2, P_f.eval (x 2) / S_f.eval (x 2)] : Fin 3 → K) i ^ e) =
        x 1 ^ m 0 * x 2 ^ m 1 * (P_f.eval (x 2) / S_f.eval (x 2)) ^ m 2 := by
      rw [Finsupp.prod]
      have hsub := Finset.prod_subset (Finset.subset_univ m.support)
        (f := fun i : Fin 3 ↦ (![x 1, x 2, P_f.eval (x 2) / S_f.eval (x 2)] : Fin 3 → K) i ^ m i)
        fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
      rw [hsub, Fin.prod_univ_three]; rfl
    rw [hmprod, div_pow]
    have hpow : S_f.eval (x 2) ^ F.degreeOf 2 = S_f.eval (x 2) ^ (F.degreeOf 2 - m 2) * S_f.eval (x 2) ^ m 2 := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]; field_simp [pow_ne_zero (m 2) hSx]
  let E_comm : MvPolynomial (Fin 3) K :=
    clF P_κ * liftVar2 S_f ^ S_κ.degreeOf 2 * clearRatPoly S_f P_κ S_κ * S_κ ^ P_f.natDegree -
    clF S_κ * liftVar2 S_f ^ P_κ.degreeOf 2 * clearRatPoly P_f P_κ S_κ * S_κ ^ S_f.natDegree
  have hE_comm_ev (x : Fin 3 → K) (hSx : S_f.eval (x 2) ≠ 0) (hSkx : eval x S_κ ≠ 0) :
      eval x E_comm = S_f.eval (x 2) ^ (S_κ.degreeOf 2 + P_κ.degreeOf 2) *
        eval x S_κ ^ (S_f.natDegree + P_f.natDegree) *
        (eval ![x 1, x 2, P_f.eval (x 2) / S_f.eval (x 2)] P_κ * S_f.eval (eval x P_κ / eval x S_κ) -
          eval ![x 1, x 2, P_f.eval (x 2) / S_f.eval (x 2)] S_κ * P_f.eval (eval x P_κ / eval x S_κ)) := by
    dsimp only [E_comm]
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_pow, map_pow, eval_liftVar2, hclF_ev P_κ x hSx, hclF_ev S_κ x hSx,
      eval_clearRatPoly S_f P_κ S_κ x hSkx, eval_clearRatPoly P_f P_κ S_κ x hSkx, pow_add, pow_add]
    ring
  -- Pick a fixed base `(y₀, y₁, y₂)` where `P_A(z) := A_layer(y₀, y₁, y₂, z) ≠ 0`!
  have hA_wLow : rename wLowCollapse (topASub Q) ≠ 0 := wLowA_ne_of_allDegAlpha_ne hMA hα
  obtain ⟨yA, hyA⟩ := CubeType.exists_eval_ne_zero_iff.mpr hA_wLow
  let P_A : Polynomial K := polyInVar 3 yA (rename wLowCollapse (topASub Q))
  have hPA_ne : P_A ≠ 0 := fun h0 ↦ hyA <| by
    have := congrArg (fun f : Polynomial K ↦ f.eval (yA 3)) h0
    rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this
  have hPA_ev (z : K) : P_A.eval z = eval (wLowNonTop (yA 0) (yA 1) (yA 2) z) (topASub Q) := by
    rw [eval_polyInVar]
    have hu : update yA 3 z = ![yA 0, yA 1, yA 2, z] := by funext i; fin_cases i <;> rfl
    rw [hu, eval_rename_wLowCollapse]
  -- `clearRatPoly P_A P_κ S_κ ≠ 0` (since `κ` is nonconstant, `rat_root_kill` kills it if `= 0`!)
  have hclPA_ne : clearRatPoly P_A P_κ S_κ ≠ 0 := by
    intro h0
    obtain ⟨j₀, hj₀⟩ := hnonconst
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hSk_ne hj₀)
    rw [map_mul] at hx
    let p := polyInVar j₀ x P_κ; let q := polyInVar j₀ x S_κ
    have hq_ne : q ≠ 0 := fun hq0 ↦ left_ne_zero_of_mul hx <| by
      have := congrArg (fun f : Polynomial K ↦ f.eval (x j₀)) hq0
      rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this
    have hwr0 := rat_root_kill hPA_ne hq_ne fun t hqt ↦ by
      have hSt : eval (update x j₀ t) S_κ ≠ 0 := by rwa [← eval_polyInVar j₀ x S_κ t]
      have hev := congrArg (MvPolynomial.eval (update x j₀ t)) h0
      rw [map_zero, eval_clearRatPoly P_A P_κ S_κ (update x j₀ t) hSt] at hev
      have hz := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hSt)
      rwa [← eval_polyInVar j₀ x P_κ t, ← eval_polyInVar j₀ x S_κ t] at hz
    have hev := congrArg (fun f : Polynomial K ↦ f.eval (x j₀)) hwr0
    simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, q,
      ← polyInVar_pderiv_eq_derivative_pk, eval_polyInVar, update_eq_self] at hev
    apply right_ne_zero_of_mul hx; rw [map_sub, map_mul, map_mul]; linear_combination hev
  -- Prove `E_comm = 0` on `liftVar2 S_f * S_κ * clearRatPoly P_A P_κ S_κ ≠ 0`!
  have hE_comm0 : E_comm = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero (mul_ne_zero (liftVar2_ne_zero_iff.mpr hSf_ne) hSk_ne) hclPA_ne) fun x hx ↦ ?_
    rw [map_mul, map_mul, eval_liftVar2] at hx
    have hSx : S_f.eval (x 2) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hSkx : eval x S_κ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hPAx : P_A.eval (eval x P_κ / eval x S_κ) ≠ 0 := by
      have h1 := right_ne_zero_of_mul hx
      rw [eval_clearRatPoly P_A P_κ S_κ x hSkx] at h1
      exact right_ne_zero_of_mul h1
    have hx_eq : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
    have hU := hUniv (x 0) (x 1) (x 2) (wLowNonTop (yA 0) (yA 1) (yA 2) 0)
      (by rwa [hSf_eq, eval_liftVar2]) (by rwa [← hx_eq])
    dsimp only at hU
    have hx2_ev : (![0, x 1, x 2] : Fin 3 → K) 2 = x 2 := rfl
    rw [hSf_eq, hPf_eq, eval_liftVar2, eval_liftVar2, hx2_ev, ← hx_eq] at hU
    set κ₀ := eval x P_κ / eval x S_κ
    have hprof_wLow : (fun u : NonTop4 ↦ if Cube.weight u.1 ≤ 2 then wLowNonTop (yA 0) (yA 1) (yA 2) 0 u else κ₀) =
        wLowNonTop (yA 0) (yA 1) (yA 2) κ₀ := by
      funext u; unfold wLowNonTop wLowCollapse
      have hlt : Cube.weight u.1 < 4 := (show ∀ w : NonTop4, Cube.weight w.1 < 4 by decide) u
      by_cases h0 : Cube.weight u.1 = 0
      · simp [h0]
      · by_cases h1 : Cube.weight u.1 = 1
        · simp [h1]
        · by_cases h2 : Cube.weight u.1 = 2
          · simp [h2]
          · have h3 : Cube.weight u.1 = 3 := by omega
            simp [h3]
    have hL := heqLag (wLowNonTop (yA 0) (yA 1) (yA 2) 0) κ₀
    rw [hprof_wLow] at hU hL
    have hA_ne : eval (wLowNonTop (yA 0) (yA 1) (yA 2) κ₀) (topASub Q) ≠ 0 := by rwa [← hPA_ev]
    have hmul : eval (wLowNonTop (yA 0) (yA 1) (yA 2) κ₀) (topASub Q) *
        (eval ![x 1, x 2, P_f.eval (x 2) / S_f.eval (x 2)] P_κ * S_f.eval κ₀ -
          eval ![x 1, x 2, P_f.eval (x 2) / S_f.eval (x 2)] S_κ * P_f.eval κ₀) = 0 := by
      linear_combination S_f.eval κ₀ * hU - eval ![x 1, x 2, P_f.eval (x 2) / S_f.eval (x 2)] S_κ * hL
    have h0 := (mul_eq_zero.mp hmul).resolve_left hA_ne
    rw [hE_comm_ev x hSx hSkx, h0, mul_zero]
  -- Also note `clF S_κ ≠ 0 ∨ clF P_κ ≠ 0` (by `exists_eval_ne_zero_on_rat_graph` on `S_f, P_f`!)
  have hcl_SP_ne : clF S_κ ≠ 0 ∨ clF P_κ ≠ 0 := by
    let S3_01 : MvPolynomial (Fin 3) K := rename (![2, 0, 1] : Fin 3 → Fin 3) (liftVar2 S_f)
    let P3_01 : MvPolynomial (Fin 3) K := rename (![2, 0, 1] : Fin 3 → Fin 3) (liftVar2 P_f)
    have hS3_01_ne : S3_01 ≠ 0 := fun h0 ↦
      (liftVar2_ne_zero_iff.mpr hSf_ne) (MvPolynomial.rename_injective _ (by decide) (h0.trans (map_zero _).symm))
    have hS3_01_2 : (2 : Fin 3) ∉ S3_01.vars := fun h2 ↦ by
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h2)
      fin_cases i
      · exact hS0 (by rwa [hSf_eq])
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)
    have hP3_01_2 : (2 : Fin 3) ∉ P3_01.vars := fun h2 ↦ by
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h2)
      fin_cases i
      · exact hP0 (by rwa [hPf_eq])
      · exact absurd heq (by decide)
      · exact absurd heq (by decide)
    obtain ⟨a₀, b₀, hS01_ne, hSP_ne⟩ :=
      exists_eval_ne_zero_on_rat_graph hS3_01_ne hS3_01_2 hP3_01_2 hcop_k
    have hS_b0 : S_f.eval b₀ ≠ 0 := by
      rw [eval_rename] at hS01_ne
      have hc : (![a₀, b₀, 0] : Fin 3 → K) ∘ (![2, 0, 1] : Fin 3 → Fin 3) = ![0, a₀, b₀] := by
        funext i; fin_cases i <;> rfl
      rwa [hc, eval_liftVar2] at hS01_ne
    have hP_b0 : eval ![a₀, b₀, 0] P3_01 = P_f.eval b₀ := by
      rw [eval_rename]
      have hc : (![a₀, b₀, 0] : Fin 3 → K) ∘ (![2, 0, 1] : Fin 3 → Fin 3) = ![0, a₀, b₀] := by
        funext i; fin_cases i <;> rfl
      rw [hc, eval_liftVar2]; rfl
    have hS_b0_eq : eval ![a₀, b₀, 0] S3_01 = S_f.eval b₀ := by
      rw [eval_rename]
      have hc : (![a₀, b₀, 0] : Fin 3 → K) ∘ (![2, 0, 1] : Fin 3 → Fin 3) = ![0, a₀, b₀] := by
        funext i; fin_cases i <;> rfl
      rw [hc, eval_liftVar2]; rfl
    rw [hP_b0, hS_b0_eq] at hSP_ne
    rcases hSP_ne with h1 | h2
    · left; intro h0
      have hev := congrArg (MvPolynomial.eval ![0, a₀, b₀]) h0
      rw [map_zero, hclF_ev S_κ ![0, a₀, b₀] hS_b0] at hev
      exact mul_ne_zero (pow_ne_zero _ hS_b0) h1 hev
    · right; intro h0
      have hev := congrArg (MvPolynomial.eval ![0, a₀, b₀]) h0
      rw [map_zero, hclF_ev P_κ ![0, a₀, b₀] hS_b0] at hev
      exact mul_ne_zero (pow_ne_zero _ hS_b0) h2 hev
  classical
  let H_f : MvPolynomial (Fin 3) K := if clF S_κ ≠ 0 then clF S_κ else clF P_κ
  have hHf_ne : H_f ≠ 0 := by dsimp only [H_f]; split_ifs with h; exact h; exact hcl_SP_ne.resolve_left h
  -- Step D1: `rat_root_kill` in `x₀` (`0 : Fin 3`) ⇒ `0 ∉ S_κ.vars ∧ 0 ∉ P_κ.vars`!
  have hvars0 : (0 : Fin 3) ∉ S_κ.vars ∧ (0 : Fin 3) ∉ P_κ.vars := by
    refine notMem_vars_pair_of_wronskian_zero 0 hSk_ne hcop_k ?_
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero (mul_ne_zero (liftVar2_ne_zero_iff.mpr hSf_ne) hSk_ne) hHf_ne) fun x hx ↦ ?_
    rw [map_mul, map_mul, eval_liftVar2] at hx
    have hSx : S_f.eval (x 2) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hSkx : eval x S_κ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hHfx : eval x H_f ≠ 0 := right_ne_zero_of_mul hx
    have hSPx : eval ![x 1, x 2, P_f.eval (x 2) / S_f.eval (x 2)] P_κ ≠ 0 ∨
        eval ![x 1, x 2, P_f.eval (x 2) / S_f.eval (x 2)] S_κ ≠ 0 := by
      dsimp only [H_f] at hHfx
      split_ifs at hHfx with hcs
      · right; rw [hclF_ev S_κ x hSx] at hHfx; exact right_ne_zero_of_mul hHfx
      · left; rw [hclF_ev P_κ x hSx] at hHfx; exact right_ne_zero_of_mul hHfx
    let R_x : Polynomial K :=
      Polynomial.C (eval ![x 1, x 2, P_f.eval (x 2) / S_f.eval (x 2)] P_κ) * S_f -
      Polynomial.C (eval ![x 1, x 2, P_f.eval (x 2) / S_f.eval (x 2)] S_κ) * P_f
    have hRx_ne : R_x ≠ 0 := hSf_Pf_indep _ _ hSPx
    let p := polyInVar 0 x P_κ; let q := polyInVar 0 x S_κ
    have hq_ne : q ≠ 0 := fun hq0 ↦ hSkx <| by
      have := congrArg (fun f : Polynomial K ↦ f.eval (x 0)) hq0
      rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this
    have hwr0 := rat_root_kill hRx_ne hq_ne fun t hqt ↦ by
      have hSt : eval (update x 0 t) S_κ ≠ 0 := by rwa [← eval_polyInVar 0 x S_κ t]
      have h1 : update x 0 t 1 = x 1 := update_of_ne (by decide) t x
      have h2 : update x 0 t 2 = x 2 := update_of_ne (by decide) t x
      have hev := congrArg (MvPolynomial.eval (update x 0 t)) hE_comm0
      rw [map_zero, hE_comm_ev (update x 0 t) (by rwa [h2]) hSt, h1, h2] at hev
      have h0 := (mul_eq_zero.mp hev).resolve_left (mul_ne_zero (pow_ne_zero _ hSx) (pow_ne_zero _ hSt))
      rw [← eval_polyInVar 0 x P_κ t, ← eval_polyInVar 0 x S_κ t] at h0
      simpa [R_x, p, q] using h0
    have hev := congrArg (fun f : Polynomial K ↦ f.eval (x 0)) hwr0
    simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, q,
      ← polyInVar_pderiv_eq_derivative_pk, eval_polyInVar, update_eq_self] at hev
    rw [map_sub, map_mul, map_mul]; linear_combination hev
  -- Step D2: Now `S_κ(x₁, x₂, f(x₂)) = S_κ(0, x₂, f(x₂))` is INDEPENDENT of `x₁` (`1 : Fin 3`)!
  -- Apply `rat_root_kill` in `x₁` (`1 : Fin 3`) ⇒ `1 ∉ S_κ.vars ∧ 1 ∉ P_κ.vars`!
  have hSk_indep0 (a b c : K) : eval ![a, b, c] S_κ = eval ![0, b, c] S_κ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hvars0.1
      · rfl
      · rfl
  have hPk_indep0 (a b c : K) : eval ![a, b, c] P_κ = eval ![0, b, c] P_κ :=
    eval_congr_vars fun i hi ↦ by
      fin_cases i
      · exact absurd hi hvars0.2
      · rfl
      · rfl
  have hvars1 : (1 : Fin 3) ∉ S_κ.vars ∧ (1 : Fin 3) ∉ P_κ.vars := by
    refine notMem_vars_pair_of_wronskian_zero 1 hSk_ne hcop_k ?_
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero (mul_ne_zero (liftVar2_ne_zero_iff.mpr hSf_ne) hSk_ne) hHf_ne) fun x hx ↦ ?_
    rw [map_mul, map_mul, eval_liftVar2] at hx
    have hSx : S_f.eval (x 2) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hSkx : eval x S_κ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hHfx : eval x H_f ≠ 0 := right_ne_zero_of_mul hx
    have hSPx : eval ![0, x 2, P_f.eval (x 2) / S_f.eval (x 2)] P_κ ≠ 0 ∨
        eval ![0, x 2, P_f.eval (x 2) / S_f.eval (x 2)] S_κ ≠ 0 := by
      dsimp only [H_f] at hHfx
      split_ifs at hHfx with hcs
      · right; rw [hclF_ev S_κ x hSx, hSk_indep0] at hHfx
        exact right_ne_zero_of_mul hHfx
      · left; rw [hclF_ev P_κ x hSx, hPk_indep0] at hHfx
        exact right_ne_zero_of_mul hHfx
    let R_x : Polynomial K :=
      Polynomial.C (eval ![0, x 2, P_f.eval (x 2) / S_f.eval (x 2)] P_κ) * S_f -
      Polynomial.C (eval ![0, x 2, P_f.eval (x 2) / S_f.eval (x 2)] S_κ) * P_f
    have hRx_ne : R_x ≠ 0 := hSf_Pf_indep _ _ hSPx
    let p := polyInVar 1 x P_κ; let q := polyInVar 1 x S_κ
    have hq_ne : q ≠ 0 := fun hq0 ↦ hSkx <| by
      have := congrArg (fun f : Polynomial K ↦ f.eval (x 1)) hq0
      rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this
    have hwr0 := rat_root_kill hRx_ne hq_ne fun t hqt ↦ by
      have hSt : eval (update x 1 t) S_κ ≠ 0 := by rwa [← eval_polyInVar 1 x S_κ t]
      have h2 : update x 1 t 2 = x 2 := update_of_ne (by decide) t x
      have hev := congrArg (MvPolynomial.eval (update x 1 t)) hE_comm0
      rw [map_zero, hE_comm_ev (update x 1 t) (by rwa [h2]) hSt, h2, hPk_indep0, hSk_indep0] at hev
      have h0 := (mul_eq_zero.mp hev).resolve_left (mul_ne_zero (pow_ne_zero _ hSx) (pow_ne_zero _ hSt))
      rw [← eval_polyInVar 1 x P_κ t, ← eval_polyInVar 1 x S_κ t] at h0
      simpa [R_x, p, q] using h0
    have hev := congrArg (fun f : Polynomial K ↦ f.eval (x 1)) hwr0
    simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, q,
      ← polyInVar_pderiv_eq_derivative_pk, eval_polyInVar, update_eq_self] at hev
    rw [map_sub, map_mul, map_mul]; linear_combination hev
  -- Step D3: `S_κ = liftVar2 S_k` and `P_κ = liftVar2 P_k` ⇒ hand to **Theorem 1C**!
  obtain ⟨S_k, hSk_lift⟩ := eq_liftVar2_of_notMem_vars hvars0.1 hvars1.1
  obtain ⟨P_k, hPk_lift⟩ := eq_liftVar2_of_notMem_vars hvars0.2 hvars1.2
  have hSk_poly_ne : S_k ≠ 0 := liftVar2_ne_zero_iff.mp (hSk_lift ▸ hSk_ne)
  rw [hSk_lift, hPk_lift] at hG0
  exact false_of_core_ratKwG0 hC hα hΔ hSupp hH_ne hSf_ne hSk_poly_ne hd_ne hα_eq hβ_eq heqLag hG0

/-- **Master Theorem 1 (`AllDegCandidate` form, `[CharZero K]`):**
On `Sing {1}` (`AllDegCandidate Q`, `allDegAlpha Q ≠ 0`, `allDegDisc Q = 0`, `wronskian0 Q = 0`,
`SingW3SuppEq Q {1}`) with `¬ InactiveLagHessZero Q`, NO `(S_κ, P_κ) : MvPolynomial (Fin 3) K × _`
(polar `A|_{𝒢₀} ≡ 0`, constant scalar `κ = k ∈ K`, or arbitrary nonconstant rational `κ(b, s, w)`)
can satisfy `ConstG0 Q S_κ P_κ`! -/
theorem false_of_constG0_allDeg [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hSupp : SingW3SuppEq Q {1})
    (hH_ne : ¬ InactiveLagHessZero Q)
    {S_κ P_κ : MvPolynomial (Fin 3) K} (hG0 : ConstG0 Q S_κ P_κ) :
    False := by
  have hMA := hC.multiAffine
  obtain ⟨d, S₃, P₃, _, hS3_ne, hα_eq, hβ_eq, _, hS0, hP0⟩ :=
    exists_coprime_SP_of_wronskian0_pk hα hW0
  by_cases hSk0 : S_κ = 0
  · -- Polar case (`S_κ = 0`, so `P_κ ≠ 0`): divide out `P_κ` to get `PolarG0 Q` → Theorem 1A!
    have hPk_ne : P_κ ≠ 0 := hG0.1.resolve_left (not_not.mpr hSk0)
    have hG0' : ConstG0 Q (P_κ * 0) (P_κ * 1) := by simpa [hSk0] using hG0
    have hPol : PolarG0 Q :=
      constG0_of_mul_factor hMA hα hS3_ne hPk_ne (Or.inr one_ne_zero) hα_eq hβ_eq hS0 hP0 hG0'
    exact false_of_polarG0 hC hα hΔ hW0 hSupp hH_ne hPol
  · -- Non-polar case (`S_κ ≠ 0`): factor out `gcd(S_κ, P_κ)`!
    obtain ⟨g, S', P', hg_ne, hS'_ne, hSk_eq, hPk_eq, hcop⟩ := exists_coprime_factor S_κ P_κ hSk0
    have hG0' : ConstG0 Q S' P' :=
      constG0_of_mul_factor hMA hα hS3_ne hg_ne (Or.inl hS'_ne) hα_eq hβ_eq hS0 hP0
        (by rwa [← hSk_eq, ← hPk_eq])
    by_cases hnonconst : ∃ j : Fin 3, S' * pderiv j P' - P' * pderiv j S' ≠ 0
    · exact false_of_nonconst_coprime_constG0 hC hα hΔ hW0 hSupp hH_ne hS'_ne
        (fun r hrP hrS ↦ hcop r hrS hrP) hnonconst hG0'
    · -- All 3 Wronskians vanish ⇒ `S', P'` are constants ⇒ Theorem 1B!
      push Not at hnonconst
      have h0 := notMem_vars_pair_of_wronskian_zero 0 hS'_ne (fun r hrP hrS ↦ hcop r hrS hrP) (hnonconst 0)
      have h1 := notMem_vars_pair_of_wronskian_zero 1 hS'_ne (fun r hrP hrS ↦ hcop r hrS hrP) (hnonconst 1)
      have h2 := notMem_vars_pair_of_wronskian_zero 2 hS'_ne (fun r hrP hrS ↦ hcop r hrS hrP) (hnonconst 2)
      have hS'_C := eq_C_of_vars_empty h0.1 h1.1 h2.1
      have hP'_C := eq_C_of_vars_empty h0.2 h1.2 h2.2
      have hs0_ne : eval 0 S' ≠ 0 := fun h ↦ hS'_ne (by rw [hS'_C, h, map_zero])
      rw [hS'_C, hP'_C] at hG0'
      exact false_of_const_SP_G0 hC hα hΔ hW0 hSupp hH_ne (Or.inl hs0_ne) hG0'

/-- **Master Theorem 1 (`SingData` form — UNCONDITIONAL across all four `Dom = ∅` strata):**
For ANY `SingData Q` over `[CharZero K] [IsAlgClosed K]` on `O1SingCell1` (`SingW3SuppEq Q {1}`),
NO `(S_κ, P_κ)` can satisfy `ConstG0 Q S_κ P_κ`!
(Combines `false_of_constG0_allDeg` for `H ≢ 0` with `World2S2ZSing1HZero.false_of_sing1_hZero` for `H ≡ 0`.) -/
theorem false_of_constG0_singData [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (hS : SingData Q) (hSupp : SingW3SuppEq Q {1})
    {S_κ P_κ : MvPolynomial (Fin 3) K} (hG0 : ConstG0 Q S_κ P_κ) :
    False := by
  by_cases hH : InactiveLagHessZero Q
  · exact false_of_sing1_hZero hS hSupp hH
  · exact false_of_constG0_allDeg (allDegCandidate_of_isBHCCPoly hS.hQ).1
      hS.hα hS.hΔ hS.hW0 hSupp hH hG0

/-- **Stratum `core` (`Sing1DomEmptyCore`):** `ConstG0` is unconditionally impossible. -/
theorem false_of_sing1_core_constG0 [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (hS : Sing1DomEmptyCore Q)
    {S_κ P_κ : MvPolynomial (Fin 3) K} (hG0 : ConstG0 Q S_κ P_κ) :
    False :=
  false_of_constG0_singData h hS.1 hG0

/-- **Stratum `w02` (`Sing1DomEmptyW02`):** `ConstG0` is unconditionally impossible. -/
theorem false_of_sing1_w02_constG0 [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (hS : Sing1DomEmptyW02 Q)
    {S_κ P_κ : MvPolynomial (Fin 3) K} (hG0 : ConstG0 Q S_κ P_κ) :
    False :=
  false_of_constG0_singData h hS.1 hG0

/-- **Stratum `w01` (`Sing1DomEmptyW01`):** `ConstG0` is unconditionally impossible. -/
theorem false_of_sing1_w01_constG0 [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (hS : Sing1DomEmptyW01 Q)
    {S_κ P_κ : MvPolynomial (Fin 3) K} (hG0 : ConstG0 Q S_κ P_κ) :
    False :=
  false_of_constG0_singData h hS.1 hG0

/-- **Stratum `cancel` (`Sing1DomEmptyCancel`):** `ConstG0` is unconditionally impossible. -/
theorem false_of_sing1_cancel_constG0 [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (hS : Sing1DomEmptyCancel Q)
    {S_κ P_κ : MvPolynomial (Fin 3) K} (hG0 : ConstG0 Q S_κ P_κ) :
    False :=
  false_of_constG0_singData h hS.1 hG0

/-- **All four `Dom = ∅` strata combined:** `ConstG0` (including polar `A|_{𝒢₀} ≡ 0`, constant
scalar `κ = k ∈ K`, and arbitrary nonconstant rational `κ(b, s, w)`) is unconditionally impossible
on `core ∪ w02 ∪ w01 ∪ cancel`. -/
theorem false_of_sing1_domEmpty_constG0 [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q)
    (hDom0 : Sing1DomEmptyCore Q ∨ Sing1DomEmptyW02 Q ∨ Sing1DomEmptyW01 Q ∨ Sing1DomEmptyCancel Q)
    {S_κ P_κ : MvPolynomial (Fin 3) K} (hG0 : ConstG0 Q S_κ P_κ) :
    False := by
  rcases hDom0 with hCore | hW02 | hW01 | hCan
  · exact false_of_sing1_core_constG0 h hCore hG0
  · exact false_of_sing1_w02_constG0 h hW02 hG0
  · exact false_of_sing1_w01_constG0 h hW01 hG0
  · exact false_of_sing1_cancel_constG0 h hCan hG0

end Theorem1And1C

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
