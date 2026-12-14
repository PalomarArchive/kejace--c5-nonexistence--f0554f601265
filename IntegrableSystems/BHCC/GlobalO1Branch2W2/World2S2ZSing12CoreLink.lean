/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreFinal
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreHyperplane

/-!
# Unconditional `Sing {1,2}` Core Elimination Theorem

This module closes the remaining `LINK(12) ∨ LINK(23)` cases on the `Sing {1,2}` core and combines
them with `false_of_sing12_core_not_links12_23` (`World2S2ZSing12CoreFinal`) to obtain the
**100% unconditional `Sing {1,2}` Core Elimination Theorem** (`false_of_sing12_core`):

* When `LINK(12)` fires (`e 0 = e 1 = e 2 = 1`, `e 3 = e 4 = μ`):
  - If `μ ≠ 0`: every pencil leading form `P` is supported on `W012 ∩ W234 = {7, 12, 13}`.
    Degrees `2, 3` vanish identically for all `ρ ≠ 0, μ ≠ 0`, and degree `1` is at most the single
    line `⟨-ρ X 7 + X 12 + ρ X 13⟩`, contradicting coprimality of the pencil `⟨A, B⟩`.
  - If `μ = 0`: every pencil leading form `P` is supported on `W012` and satisfies `P ∘ J_3 = 0`,
    so `L3 ρ ∣ P`, forcing `P = L3 ρ * Q` with `Q.vars ⊆ {7, 12, 13}`. Comparing `x₁₈` in
    `P(J₀ x) = P(J₂ x)` kills `Q = 0`, hence `P = 0`.
* When `LINK(23)` fires (`e 3 = e 4 = e 2 = 1`, `e 0 = e 1 = λ`): symmetric analysis on `{7, 12, 13}`
  (for `λ ≠ 0`) and `P = L1 ρ * Q` comparing `x₂₂` in `P(J₃ x) = P(J₂ x)` (for `λ = 0`).
* When neither fires: `false_of_sing12_core_not_links12_23` closes the double-VAN case.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core

open MvPolynomial Matrix IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open UnitLinks

variable {K : Type*} [Field K]

/-! ### Section 1: Multiaffine Forms on `W012 ∩ W234 = {7, 12, 13}` -/

/-- The 3-coordinate intersection `W012 ∩ W234 = {w03, l1, l2}`. -/
def Wint : Finset (Fin 15) := {7, 12, 13}

/-- The unique surviving degree-1 core line when `e = (1, 1, 1, 1, 1)`. -/
def coreLine (rho : K) : MvPolynomial (Fin 15) K :=
  -(C rho * X 7) + X 12 + C rho * X 13

private theorem mem_Wint_of_mem_W012_W234 {v : Fin 15} (h1 : v ∈ W012) (h2 : v ∈ W234) :
    v ∈ Wint := by
  fin_cases v <;> simp_all [W012, W234, Wint]

private theorem monomial_decomp_Wint {P : MvPolynomial (Fin 15) K} {r : ℕ}
    (hP : MA Wint r P) {m : Fin 15 →₀ ℕ} (hm : m ∈ P.support) :
    m = m 7 • Finsupp.single 7 1 + m 12 • Finsupp.single 12 1 + m 13 • Finsupp.single 13 1 ∧
      m 7 ≤ 1 ∧ m 12 ≤ 1 ∧ m 13 ≤ 1 ∧ m 7 + m 12 + m 13 = r := by
  have hle (v : Fin 15) : m v ≤ 1 := (monomial_le_degreeOf v hm).trans (hP.2.1 v)
  have hzero (v : Fin 15) (hv : v ∉ Wint) : m v = 0 := by
    by_contra hnz
    have hmem : v ∈ P.vars := (mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hnz⟩
    exact hv (hP.2.2 hmem)
  have heq : m = m 7 • Finsupp.single 7 1 + m 12 • Finsupp.single 12 1 +
      m 13 • Finsupp.single 13 1 := by
    ext v
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hv : v ∈ Wint
    · simp only [Wint, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp
    · have h7 : (7 : Fin 15) ≠ v := fun h ↦ hv (h ▸ by decide)
      have h12 : (12 : Fin 15) ≠ v := fun h ↦ hv (h ▸ by decide)
      have h13 : (13 : Fin 15) ≠ v := fun h ↦ hv (h ▸ by decide)
      simp [hzero v hv, h7, h12, h13]
  have hdeg : m.degree = r := by
    rw [Finsupp.degree_apply]
    exact (hP.1.degree_eq_sum_deg_support hm).symm
  have hsum : m 7 + m 12 + m 13 = r := by
    rw [← hdeg, Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
    have h15 : ∑ i : Fin 15, m i = m 7 + m 12 + m 13 := by
      have hsub : ∀ i : Fin 15, i ∉ Wint → m i = 0 := hzero
      rw [← Finset.sum_subset (Finset.subset_univ Wint) (fun i _ hi ↦ hsub i hi)]
      simp [Wint, add_assoc]
    exact h15.symm
  exact ⟨heq, hle 7, hle 12, hle 13, hsum⟩

private theorem ma_Wint_deg_le_three {P : MvPolynomial (Fin 15) K} {r : ℕ}
    (hP : MA Wint r P) (hne : P ≠ 0) : r ≤ 3 := by
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨-, h7, h12, h13, hsum⟩ := monomial_decomp_Wint hP hm
  omega

private theorem monomial_single_one (i : Fin 15) (a : K) :
    monomial (Finsupp.single i 1) a = C a * X i := by
  rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]

private theorem monomial_pair_one (i j : Fin 15) (a : K) :
    monomial (Finsupp.single i 1 + Finsupp.single j 1) a = C a * X i * X j := by
  rw [← monomial_single_one, ← one_mul (X j), ← C_1, ← monomial_single_one,
    MvPolynomial.monomial_mul_monomial, mul_one]

private theorem monomial_triple_one (i j k : Fin 15) (a : K) :
    monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) a =
      C a * X i * X j * X k := by
  rw [← monomial_pair_one, ← one_mul (X k), ← C_1, ← monomial_single_one,
    MvPolynomial.monomial_mul_monomial, mul_one]

private theorem ma_Wint_deg1 {P : MvPolynomial (Fin 15) K} (hP : MA Wint 1 P) :
    ∃ a b c : K, P = C a * X 7 + C b * X 12 + C c * X 13 := by
  let s7 : Fin 15 →₀ ℕ := Finsupp.single 7 1
  let s12 : Fin 15 →₀ ℕ := Finsupp.single 12 1
  let s13 : Fin 15 →₀ ℕ := Finsupp.single 13 1
  refine ⟨P.coeff s7, P.coeff s12, P.coeff s13, ?_⟩
  have hsub : P.support ⊆ {s7, s12, s13} := by
    intro m hm
    obtain ⟨heq, h7, h12, h13, hsum⟩ := monomial_decomp_Wint hP hm
    have hcases : (m 7 = 1 ∧ m 12 = 0 ∧ m 13 = 0) ∨ (m 7 = 0 ∧ m 12 = 1 ∧ m 13 = 0) ∨
        (m 7 = 0 ∧ m 12 = 0 ∧ m 13 = 1) := by omega
    rcases hcases with ⟨e7, e12, e13⟩ | ⟨e7, e12, e13⟩ | ⟨e7, e12, e13⟩
    · rw [heq, e7, e12, e13]; simp [s7]
    · rw [heq, e7, e12, e13]; simp [s12]
    · rw [heq, e7, e12, e13]; simp [s13]
  have hd712 : s7 ≠ s12 := fun h ↦ by
    have := congrArg (fun f : Fin 15 →₀ ℕ ↦ f 7) h; simp [s7, s12] at this
  have hd713 : s7 ≠ s13 := fun h ↦ by
    have := congrArg (fun f : Fin 15 →₀ ℕ ↦ f 7) h; simp [s7, s13] at this
  have hd1213 : s12 ≠ s13 := fun h ↦ by
    have := congrArg (fun f : Fin 15 →₀ ℕ ↦ f 12) h; simp [s12, s13] at this
  conv_lhs => rw [P.as_sum, Finset.sum_subset hsub (fun m _ hm ↦ by
    rw [notMem_support_iff.mp hm, monomial_zero])]
  rw [Finset.sum_insert (show s7 ∉ ({s12, s13} : Finset _) by simp [hd712, hd713]),
    Finset.sum_pair hd1213]
  simp only [s7, s12, s13, monomial_single_one]
  ring

private theorem ma_Wint_deg2 {P : MvPolynomial (Fin 15) K} (hP : MA Wint 2 P) :
    ∃ a b c : K, P = C a * X 7 * X 12 + C b * X 7 * X 13 + C c * X 12 * X 13 := by
  let s712 : Fin 15 →₀ ℕ := Finsupp.single 7 1 + Finsupp.single 12 1
  let s713 : Fin 15 →₀ ℕ := Finsupp.single 7 1 + Finsupp.single 13 1
  let s1213 : Fin 15 →₀ ℕ := Finsupp.single 12 1 + Finsupp.single 13 1
  refine ⟨P.coeff s712, P.coeff s713, P.coeff s1213, ?_⟩
  have hsub : P.support ⊆ {s712, s713, s1213} := by
    intro m hm
    obtain ⟨heq, h7, h12, h13, hsum⟩ := monomial_decomp_Wint hP hm
    have hcases : (m 7 = 1 ∧ m 12 = 1 ∧ m 13 = 0) ∨ (m 7 = 1 ∧ m 12 = 0 ∧ m 13 = 1) ∨
        (m 7 = 0 ∧ m 12 = 1 ∧ m 13 = 1) := by omega
    rcases hcases with ⟨e7, e12, e13⟩ | ⟨e7, e12, e13⟩ | ⟨e7, e12, e13⟩
    · rw [heq, e7, e12, e13]; simp [s712]
    · rw [heq, e7, e12, e13]; simp [s713]
    · rw [heq, e7, e12, e13]; simp [s1213]
  have hd1 : s712 ≠ s713 := fun h ↦ by
    have := congrArg (fun f : Fin 15 →₀ ℕ ↦ f 12) h; simp [s712, s713] at this
  have hd2 : s712 ≠ s1213 := fun h ↦ by
    have := congrArg (fun f : Fin 15 →₀ ℕ ↦ f 7) h; simp [s712, s1213] at this
  have hd3 : s713 ≠ s1213 := fun h ↦ by
    have := congrArg (fun f : Fin 15 →₀ ℕ ↦ f 7) h; simp [s713, s1213] at this
  conv_lhs => rw [P.as_sum, Finset.sum_subset hsub (fun m _ hm ↦ by
    rw [notMem_support_iff.mp hm, monomial_zero])]
  rw [Finset.sum_insert (show s712 ∉ ({s713, s1213} : Finset _) by simp [hd1, hd2]),
    Finset.sum_pair hd3]
  simp only [s712, s713, s1213, monomial_pair_one]
  ring

private theorem ma_Wint_deg3 {P : MvPolynomial (Fin 15) K} (hP : MA Wint 3 P) :
    ∃ a : K, P = C a * X 7 * X 12 * X 13 := by
  let s : Fin 15 →₀ ℕ := Finsupp.single 7 1 + Finsupp.single 12 1 + Finsupp.single 13 1
  refine ⟨P.coeff s, ?_⟩
  have hsub : P.support ⊆ {s} := by
    intro m hm
    obtain ⟨heq, h7, h12, h13, hsum⟩ := monomial_decomp_Wint hP hm
    have e7 : m 7 = 1 := by omega
    have e12 : m 12 = 1 := by omega
    have e13 : m 13 = 1 := by omega
    rw [heq, e7, e12, e13]; simp [s]
  conv_lhs => rw [P.as_sum, Finset.sum_subset hsub (fun m _ hm ↦ by
    rw [notMem_support_iff.mp hm, monomial_zero]), Finset.sum_singleton]
  simp only [s, monomial_triple_one]

/-! ### Section 2: Subcase A (`e 0 = e 1 = λ ≠ 0` and `e 3 = e 4 = μ ≠ 0`) -/

/-- Helper input vector with only coordinates `x₁₇, x₁₉, x₂₀` nonzero. -/
private def vec3 (u17 u19 u20 : K) : Fin 25 → K :=
  fun i ↦ if i = 17 then u17 else if i = 19 then u19 else if i = 20 then u20 else 0

private theorem J0_vec3_7 (rho u17 u19 u20 : K) : (J rho 0 *ᵥ vec3 u17 u19 u20) 7 = u17 := by
  rw [act_0]; simp [vec3]
private theorem J0_vec3_12 (rho u17 u19 u20 : K) :
    (J rho 0 *ᵥ vec3 u17 u19 u20) 12 = rho * u17 + u20 := by
  rw [act_0]; simp [vec3]
private theorem J0_vec3_13 (rho u17 u19 u20 : K) :
    (J rho 0 *ᵥ vec3 u17 u19 u20) 13 = rho * u17 + u19 := by
  rw [act_0]; simp [vec3]

private theorem J2_vec3_7 (rho u17 u19 u20 : K) : (J rho 2 *ᵥ vec3 u17 u19 u20) 7 = u19 := by
  rw [act_2]; simp [vec3]
private theorem J2_vec3_12 (rho u17 u19 u20 : K) :
    (J rho 2 *ᵥ vec3 u17 u19 u20) 12 = rho * u19 + u20 := by
  rw [act_2]; simp [vec3]
private theorem J2_vec3_13 (rho u17 u19 u20 : K) :
    (J rho 2 *ᵥ vec3 u17 u19 u20) 13 = rho * u17 + u19 := by
  rw [act_2]; simp [vec3]

private theorem J3_vec3_7 (rho u17 u19 u20 : K) : (J rho 3 *ᵥ vec3 u17 u19 u20) 7 = u20 := by
  rw [act_3]; simp [vec3]
private theorem J3_vec3_12 (rho u17 u19 u20 : K) :
    (J rho 3 *ᵥ vec3 u17 u19 u20) 12 = rho * u19 + u20 := by
  rw [act_3]; simp [vec3]
private theorem J3_vec3_13 (rho u17 u19 u20 : K) :
    (J rho 3 *ᵥ vec3 u17 u19 u20) 13 = rho * u17 + u20 := by
  rw [act_3]; simp [vec3]

/-- In Subcase A with `LINK(12)` (`e 0 = e 1 = 1`, `e 3 = e 4 = μ ≠ 0`), every nonzero multiaffine
homogeneous form on `Wint` has degree `1` and lies in `⟨coreLine rho⟩`. -/
theorem ma_Wint_link12_eq_line {rho mu : K} (hr : rho ≠ 0)
    {P : MvPolynomial (Fin 15) K} {r : ℕ} (hpos : 1 ≤ r) (hP : MA Wint r P) (hne : P ≠ 0)
    (h0 : ∀ x, eval (J rho 0 *ᵥ x) P = eval (J rho 2 *ᵥ x) P)
    (h3 : ∀ x, eval (J rho 3 *ᵥ x) P = mu * eval (J rho 2 *ᵥ x) P) :
    r = 1 ∧ ∃ b : K, P = C b * coreLine rho := by
  have hle := ma_Wint_deg_le_three hP hne
  interval_cases r
  · -- `r = 1`
    obtain ⟨a, b, c, rfl⟩ := ma_Wint_deg1 hP
    have e0 := h0 (vec3 1 0 0)
    simp only [map_add, map_mul, eval_C, eval_X, J0_vec3_7, J0_vec3_12, J0_vec3_13,
      J2_vec3_7, J2_vec3_12, J2_vec3_13] at e0
    have ha : a = -(rho * b) := by linear_combination e0
    have e3_17 := h3 (vec3 1 0 0)
    have e3_19 := h3 (vec3 0 1 0)
    have e3_20 := h3 (vec3 0 0 1)
    simp only [map_add, map_mul, eval_C, eval_X, J3_vec3_7, J3_vec3_12, J3_vec3_13,
      J2_vec3_7, J2_vec3_12, J2_vec3_13, ha] at e3_17 e3_19 e3_20
    by_cases hmu : mu = 1
    · subst hmu
      have hc : c = rho * b := by linear_combination -e3_19
      refine ⟨rfl, b, ?_⟩
      rw [ha, hc, coreLine]
      simp only [map_neg, map_mul]
      ring
    · have hmu1 : 1 - mu ≠ 0 := sub_ne_zero.mpr (Ne.symm hmu)
      have hc0 : c = 0 := by
        have hmul : (1 - mu) * rho * c = 0 := by linear_combination e3_17
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hmu1 hr)
      have hb0 : b = 0 := by
        rw [hc0] at e3_19
        have hmul : rho * b = 0 := by linear_combination e3_19
        exact (mul_eq_zero.mp hmul).resolve_left hr
      rw [hb0] at ha
      exfalso
      apply hne
      rw [ha, hb0, hc0]
      simp
  · -- `r = 2`: vanishes identically for all `rho ≠ 0` and all `mu`
    exfalso
    obtain ⟨a, b, c, rfl⟩ := ma_Wint_deg2 hP
    have e0_1 := h0 (vec3 1 0 1)
    have e0_2 := h0 (vec3 1 0 0)
    have e0_3 := h0 (vec3 0 1 0)
    simp only [map_add, map_mul, eval_C, eval_X, J0_vec3_7, J0_vec3_12, J0_vec3_13,
      J2_vec3_7, J2_vec3_12, J2_vec3_13] at e0_1 e0_2 e0_3
    have ha : a = 0 := by linear_combination (e0_1 - e0_2)
    have hb : b = -(rho * c) := by
      have hmul : rho * (b + rho * c) = 0 := by linear_combination e0_2 - rho * ha
      have hsum : b + rho * c = 0 := (mul_eq_zero.mp hmul).resolve_left hr
      linear_combination hsum
    have e3_11 := h3 (vec3 1 1 0)
    have e3_10 := h3 (vec3 1 0 0)
    have e3_01 := h3 (vec3 0 1 0)
    simp only [map_add, map_mul, eval_C, eval_X, J3_vec3_7, J3_vec3_12, J3_vec3_13,
      J2_vec3_7, J2_vec3_12, J2_vec3_13, ha, hb] at e3_11 e3_10 e3_01
    have hc : c = 0 := by
      have hmul : rho ^ 2 * c = 0 := by linear_combination e3_11 - e3_10 - e3_01
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hr)
    apply hne
    rw [ha, hb, hc]
    simp
  · -- `r = 3`: vanishes identically for all `rho ≠ 0`
    exfalso
    obtain ⟨a, rfl⟩ := ma_Wint_deg3 hP
    have e0 := h0 (vec3 1 0 (1 - rho))
    simp only [map_mul, eval_C, eval_X, J0_vec3_7, J0_vec3_12, J0_vec3_13,
      J2_vec3_7, J2_vec3_12, J2_vec3_13] at e0
    have ha : a = 0 := by
      have hmul : rho * a = 0 := by linear_combination e0
      exact (mul_eq_zero.mp hmul).resolve_left hr
    apply hne
    rw [ha]; simp

/-- In Subcase A with `LINK(23)` (`e 3 = e 4 = 1`, `e 0 = e 1 = λ ≠ 0`), every nonzero multiaffine
homogeneous form on `Wint` has degree `1` and lies in `⟨coreLine rho⟩`. -/
theorem ma_Wint_link23_eq_line {rho lam : K} (hr : rho ≠ 0)
    {P : MvPolynomial (Fin 15) K} {r : ℕ} (hpos : 1 ≤ r) (hP : MA Wint r P) (hne : P ≠ 0)
    (h3 : ∀ x, eval (J rho 3 *ᵥ x) P = eval (J rho 2 *ᵥ x) P)
    (h0 : ∀ x, eval (J rho 0 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    r = 1 ∧ ∃ b : K, P = C b * coreLine rho := by
  have hle := ma_Wint_deg_le_three hP hne
  interval_cases r
  · -- `r = 1`
    obtain ⟨a, b, c, rfl⟩ := ma_Wint_deg1 hP
    have e3 := h3 (vec3 0 0 1)
    simp only [map_add, map_mul, eval_C, eval_X, J3_vec3_7, J3_vec3_12, J3_vec3_13,
      J2_vec3_7, J2_vec3_12, J2_vec3_13] at e3
    have ha : a = -c := by linear_combination e3
    have e0_17 := h0 (vec3 1 0 0)
    have e0_19 := h0 (vec3 0 1 0)
    have e0_20 := h0 (vec3 0 0 1)
    simp only [map_add, map_mul, eval_C, eval_X, J0_vec3_7, J0_vec3_12, J0_vec3_13,
      J2_vec3_7, J2_vec3_12, J2_vec3_13, ha] at e0_17 e0_19 e0_20
    by_cases hlam : lam = 1
    · subst hlam
      have hc : c = rho * b := by linear_combination e0_19
      refine ⟨rfl, b, ?_⟩
      rw [ha, hc, coreLine]
      simp only [map_neg, map_mul]
      ring
    · have hlam1 : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
      have hb0 : b = 0 := by
        have hmul : (1 - lam) * b = 0 := by linear_combination e0_20
        exact (mul_eq_zero.mp hmul).resolve_left hlam1
      have hc0 : c = 0 := by
        rw [hb0] at e0_19
        linear_combination e0_19
      rw [hc0] at ha
      exfalso
      apply hne
      rw [ha, hb0, hc0]
      simp
  · -- `r = 2`: vanishes identically
    exfalso
    obtain ⟨a, b, c, rfl⟩ := ma_Wint_deg2 hP
    have e3_0 := h3 (vec3 0 0 1)
    have e3_1 := h3 (vec3 1 0 1)
    simp only [map_add, map_mul, eval_C, eval_X, J3_vec3_7, J3_vec3_12, J3_vec3_13,
      J2_vec3_7, J2_vec3_12, J2_vec3_13] at e3_0 e3_1
    have hsum : a + b + c = 0 := by linear_combination e3_0
    have hb : b = 0 := by
      have hmul : rho * b = 0 := by linear_combination e3_1 - e3_0
      exact (mul_eq_zero.mp hmul).resolve_left hr
    have ha : a = -c := by linear_combination hsum - hb
    have e0 := h0 (vec3 0 1 1)
    simp only [map_add, map_mul, eval_C, eval_X, J0_vec3_7, J0_vec3_12, J0_vec3_13,
      J2_vec3_7, J2_vec3_12, J2_vec3_13, ha, hb] at e0
    have hc : c = 0 := by linear_combination e0
    apply hne
    rw [ha, hb, hc]
    simp
  · -- `r = 3`: vanishes identically
    exfalso
    obtain ⟨a, rfl⟩ := ma_Wint_deg3 hP
    have e3 := h3 (vec3 0 0 1)
    simp only [map_mul, eval_C, eval_X, J3_vec3_7, J3_vec3_12, J3_vec3_13,
      J2_vec3_7, J2_vec3_12, J2_vec3_13] at e3
    have ha : a = 0 := by linear_combination e3
    apply hne
    rw [ha]; simp

/-! ### Section 3: Subcase B (`e 0 = e 1 = 1, e 3 = e 4 = 0` and Mirror) -/

private theorem var_of_coeff_one {P : MvPolynomial (Fin 15) K} {v : Fin 15}
    (hc : P.coeff (Finsupp.single v 1) ≠ 0) : v ∈ P.vars :=
  (mem_vars_iff_mem_support v).mpr ⟨Finsupp.single v 1, mem_support_iff.mpr hc, by simp⟩

private theorem eval_eq_of_vars_subset {P : MvPolynomial (Fin 15) K} {S : Finset (Fin 15)}
    (hS : P.vars ⊆ S) {x y : Fin 15 → K} (hxy : ∀ v ∈ S, x v = y v) : eval x P = eval y P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  refine Finsupp.prod_congr fun v hv ↦ ?_
  have hmem : v ∈ P.vars := (mem_vars_iff_mem_support v).mpr ⟨m, hm, hv⟩
  rw [hxy v (hS hmem)]

/-- In Subcase B with `LINK(12)` and `e 3 = 0`: `P.vars ⊆ W012`, multiaffine, `P ∘ J_0 = P ∘ J_2`,
and `P ∘ J_3 = 0` force `P = 0`. -/
theorem ma_W012_van23_zero [Infinite K] {rho : K} (hr : rho ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hma : ∀ v, P.degreeOf v ≤ 1) (hvars : P.vars ⊆ W012)
    (h0 : ∀ x, eval (J rho 0 *ᵥ x) P = eval (J rho 2 *ᵥ x) P)
    (h3 : ∀ x, eval (J rho 3 *ᵥ x) P = 0) : P = 0 := by
  by_contra hne
  have hp3 : RegCascade.pull (J rho 3) P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [RegCascade.eval_pull (M := (J rho 3 : Fin 15 → Fin 25 → K)) x P, map_zero]
    exact h3 x
  obtain ⟨Q, hQ⟩ := L3_dvd_of_pull_zero hr hp3
  have hnQ : Q ≠ 0 := fun hz ↦ hne (by rw [hQ, hz, mul_zero])
  have hQvars : Q.vars ⊆ Wint := by
    intro v hv
    have hnotL3 : v ∉ (L3 rho).vars := by
      intro hvL
      rw [mem_vars_iff_degreeOf_ne_zero] at hv hvL
      have hd := hma v
      rw [hQ, degreeOf_mul_eq (L3_ne_zero rho) hnQ] at hd
      omega
    have hmemP : v ∈ P.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
      rw [hQ, degreeOf_mul_eq (L3_ne_zero rho) hnQ]
      omega
    have hvW := hvars hmemP
    have h5 : (5 : Fin 15) ∈ (L3 rho).vars := var_of_coeff_one (by simpa [L3] using neg_ne_zero.mpr hr)
    have h6 : (6 : Fin 15) ∈ (L3 rho).vars := var_of_coeff_one (by simp [L3])
    have h14 : (14 : Fin 15) ∈ (L3 rho).vars := var_of_coeff_one (by simp [L3])
    fin_cases v <;> simp_all [W012, Wint]
  apply hnQ
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  let x : Fin 25 → K := fun i ↦
    if i = 17 then y 7
    else if i = 18 then 1
    else if i = 19 then y 13 - rho * y 7
    else if i = 20 then y 12 - rho * y 7
    else 0
  have he := h0 x
  rw [hQ, map_mul, map_mul] at he
  have hL3_0 : eval (J rho 0 *ᵥ x) (L3 rho) = 1 := by
    rw [act_0]; simp [L3, x]
  have hL3_2 : eval (J rho 2 *ᵥ x) (L3 rho) = 0 := by
    rw [act_2]; simp [L3, x]
  rw [hL3_0, hL3_2, one_mul, zero_mul] at he
  have hQeq : eval (J rho 0 *ᵥ x) Q = eval y Q := by
    refine eval_eq_of_vars_subset hQvars fun v hv ↦ ?_
    simp only [Wint, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> rw [act_0] <;> simp [x]
  rw [← hQeq, he]

/-- In Subcase B with `LINK(23)` and `e 1 = 0`: `P.vars ⊆ W234`, multiaffine, `P ∘ J_3 = P ∘ J_2`,
and `P ∘ J_1 = 0` force `P = 0`. -/
theorem ma_W234_van12_zero [Infinite K] {rho : K} (hr : rho ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hma : ∀ v, P.degreeOf v ≤ 1) (hvars : P.vars ⊆ W234)
    (h3 : ∀ x, eval (J rho 3 *ᵥ x) P = eval (J rho 2 *ᵥ x) P)
    (h1 : ∀ x, eval (J rho 1 *ᵥ x) P = 0) : P = 0 := by
  by_contra hne
  have hp1 : RegCascade.pull (J rho 1) P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [RegCascade.eval_pull (M := (J rho 1 : Fin 15 → Fin 25 → K)) x P, map_zero]
    exact h1 x
  obtain ⟨Q, hQ⟩ := L1_dvd_of_pull_zero hr hp1
  have hnQ : Q ≠ 0 := fun hz ↦ hne (by rw [hQ, hz, mul_zero])
  have hQvars : Q.vars ⊆ Wint := by
    intro v hv
    have hnotL1 : v ∉ (L1 rho).vars := by
      intro hvL
      rw [mem_vars_iff_degreeOf_ne_zero] at hv hvL
      have hd := hma v
      rw [hQ, degreeOf_mul_eq (L1_ne_zero rho) hnQ] at hd
      omega
    have hmemP : v ∈ P.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
      rw [hQ, degreeOf_mul_eq (L1_ne_zero rho) hnQ]
      omega
    have hvW := hvars hmemP
    have h9 : (9 : Fin 15) ∈ (L1 rho).vars := var_of_coeff_one (by simpa [L1] using neg_ne_zero.mpr hr)
    have h10 : (10 : Fin 15) ∈ (L1 rho).vars := var_of_coeff_one (by simp [L1])
    have h11 : (11 : Fin 15) ∈ (L1 rho).vars := var_of_coeff_one (by simp [L1])
    fin_cases v <;> simp_all [W234, Wint]
  apply hnQ
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  let x : Fin 25 → K := fun i ↦
    if i = 17 then (y 13 - y 7) / rho
    else if i = 19 then (y 12 - y 7) / rho
    else if i = 20 then y 7
    else if i = 22 then 1
    else 0
  have he := h3 x
  rw [hQ, map_mul, map_mul] at he
  have hL1_3 : eval (J rho 3 *ᵥ x) (L1 rho) = rho := by
    rw [act_3]; simp [L1, x]
  have hL1_2 : eval (J rho 2 *ᵥ x) (L1 rho) = 0 := by
    rw [act_2]; simp [L1, x]
  rw [hL1_3, hL1_2, zero_mul] at he
  have hQz : eval (J rho 3 *ᵥ x) Q = 0 := (mul_eq_zero.mp he).resolve_left hr
  have hQeq : eval (J rho 3 *ᵥ x) Q = eval y Q := by
    refine eval_eq_of_vars_subset hQvars fun v hv ↦ ?_
    simp only [Wint, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> rw [act_3] <;> simp [x, mul_div_cancel₀ _ hr]
  rw [← hQeq, hQz]

/-! ### Section 4: Coprime-Pencil Elimination under `e 0 = 1 ∨ e 3 = 1` -/

private theorem leading_ma_of_AB {A B : MvPolynomial (Fin 15) K}
    (hA : ∀ v, A.degreeOf v ≤ 1) (hB : ∀ v, B.degreeOf v ≤ 1)
    (s t : K) (n : ℕ) : ∀ v, (homogeneousComponent n (C s * A + C t * B)).degreeOf v ≤ 1 := by
  classical
  intro v
  have hdeg : (homogeneousComponent n (C s * A + C t * B)).degreeOf v ≤
      (C s * A + C t * B).degreeOf v := by
    apply degreeOf_le_iff.mpr
    intro e he
    rw [support_homogeneousComponent] at he
    exact monomial_le_degreeOf v (Finset.mem_filter.mp he).1
  exact hdeg.trans ((degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_C_mul_le A v s).trans (hA v))
    ((degreeOf_C_mul_le B v t).trans (hB v))))

private theorem leading_order_pos_of_eval0 {P : MvPolynomial (Fin 15) K} {n : ℕ}
    (h0 : eval (0 : Fin 15 → K) P = 0) (hL : homogeneousComponent n P ≠ 0) : 1 ≤ n := by
  have hcoeff : P.coeff 0 = 0 := by simpa only [eval_zero, constantCoeff_eq] using h0
  by_contra hn
  have hn0 : n = 0 := by omega
  subst n
  exact hL (by simp [homogeneousComponent_zero, hcoeff])

/-- On the normalized core, no coprime multiaffine pencil vanishing at the origin can satisfy
`e 0 = e 1`, `e 3 = e 4`, and `e 0 = 1 ∨ e 3 = 1`. -/
theorem false_of_core_link12_or_23 [Infinite K] {rho : K} (hr : rho ≠ 0)
    {A B : MvPolynomial (Fin 15) K} (hcop : IsRelPrime A B)
    (hA0 : eval (0 : Fin 15 → K) A = 0) (hB0 : eval (0 : Fin 15 → K) B = 0)
    (hAma : ∀ v, A.degreeOf v ≤ 1) (hBma : ∀ v, B.degreeOf v ≤ 1)
    (e : Fin 5 → K) (h01 : e 0 = e 1) (h34 : e 3 = e 4)
    (hlink : e 0 = 1 ∨ e 3 = 1)
    (ht : ∀ (s t : K) (n : ℕ), (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n →
      ∀ d x, eval (J rho d *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
        e d * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B))) :
    False := by
  have hzero (s t : K) : eval (0 : Fin 15 → K) (C s * A + C t * B) = 0 := by
    simp only [map_add, map_mul, eval_C, hA0, hB0, mul_zero, add_zero]
  have hnA := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hnB := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  have hline_contra
      (hline : ∀ (s t : K) (n : ℕ), (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n →
        homogeneousComponent n (C s * A + C t * B) ≠ 0 →
        n = 1 ∧ ∃ c : K, homogeneousComponent n (C s * A + C t * B) = C c * coreLine rho) :
      False := by
    obtain ⟨rA, hmA, hLA, -⟩ := RegCascade.exists_order hnA
    obtain ⟨rB, hmB, hLB, -⟩ := RegCascade.exists_order hnB
    obtain ⟨hrA, cA, hcA⟩ := hline 1 0 rA (by simpa using hmA) (by simpa using hLA)
    obtain ⟨hrB, cB, hcB⟩ := hline 0 1 rB (by simpa using hmB) (by simpa using hLB)
    subst rA; subst rB
    simp only [map_one, one_mul, map_zero, zero_mul, add_zero, zero_add] at hcA hcB
    have hcA_ne : cA ≠ 0 := fun hz ↦ hLA (by rw [hcA, hz, map_zero, zero_mul])
    let c : K := cB / cA
    have hcop' : IsRelPrime A (B - C c * A) := by simpa using hcop
    have hnP : B - C c * A ≠ 0 := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop'.symm hA0
    obtain ⟨n, hm, hn, -⟩ := RegCascade.exists_order hnP
    have hid : C (-c) * A + C 1 * B = B - C c * A := by rw [map_neg, map_one]; ring
    obtain ⟨hn1, -⟩ := hline (-c) 1 n (by rwa [hid]) (by rwa [hid])
    subst n
    apply hn
    rw [map_sub, homogeneousComponent_C_mul, hcA, hcB, ← mul_assoc, ← map_mul]
    have hcc : c * cA = cB := div_mul_cancel₀ cB hcA_ne
    rw [hcc, sub_self]
  rcases hlink with he0 | he3
  · -- `e 0 = e 1 = 1`
    have he1 : e 1 = 1 := h01.symm.trans he0
    by_cases hmu : e 3 = 0
    · obtain ⟨rA, hmA, hLA, -⟩ := RegCascade.exists_order hnA
      have hmA' : C 1 * A + C 0 * B ∈ idealOfVars (Fin 15) K ^ rA := by simpa using hmA
      have h0A (x : Fin 25 → K) : eval (J rho 0 *ᵥ x) (homogeneousComponent rA A) =
          1 * eval (J rho 2 *ᵥ x) (homogeneousComponent rA A) := by
        simpa [he0] using ht 1 0 rA hmA' 0 x
      have h1A (x : Fin 25 → K) : eval (J rho 1 *ᵥ x) (homogeneousComponent rA A) =
          1 * eval (J rho 2 *ᵥ x) (homogeneousComponent rA A) := by
        simpa [he1] using ht 1 0 rA hmA' 1 x
      have h3A (x : Fin 25 → K) : eval (J rho 3 *ᵥ x) (homogeneousComponent rA A) = 0 := by
        simpa [hmu] using ht 1 0 rA hmA' 3 x
      have hvars : (homogeneousComponent rA A).vars ⊆ W012 :=
        eigen_support012 hr one_ne_zero h0A h1A
      have hmaA : ∀ v, (homogeneousComponent rA A).degreeOf v ≤ 1 := by
        simpa using leading_ma_of_AB hAma hBma 1 0 rA
      exact hLA (ma_W012_van23_zero hr hmaA hvars (fun x ↦ by simpa using h0A x) h3A)
    · apply hline_contra
      intro s t n hm hne
      have h0 : ∀ x, eval (J rho 0 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
          1 * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) :=
        fun x ↦ by simpa [he0] using ht s t n hm 0 x
      have h1 : ∀ x, eval (J rho 1 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
          1 * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) :=
        fun x ↦ by simpa [he1] using ht s t n hm 1 x
      have h3 : ∀ x, eval (J rho 3 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
          e 3 * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) :=
        fun x ↦ ht s t n hm 3 x
      have h4 : ∀ x, eval (J rho 4 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
          e 3 * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) :=
        fun x ↦ by simpa [h34] using ht s t n hm 4 x
      have hW012 := eigen_support012 hr one_ne_zero h0 h1
      have hW234 := eigen_support234 hr hmu h3 h4
      have hMA : MA Wint n (homogeneousComponent n (C s * A + C t * B)) :=
        ⟨homogeneousComponent_isHomogeneous _ _, leading_ma_of_AB hAma hBma s t n,
          fun v hv ↦ mem_Wint_of_mem_W012_W234 (hW012 hv) (hW234 hv)⟩
      exact ma_Wint_link12_eq_line hr (leading_order_pos_of_eval0 (hzero s t) hne) hMA hne
        (fun x ↦ by simpa using h0 x) h3
  · -- `e 3 = e 4 = 1`
    have he4 : e 4 = 1 := h34.symm.trans he3
    by_cases hlam : e 0 = 0
    · have he1 : e 1 = 0 := h01.symm.trans hlam
      obtain ⟨rA, hmA, hLA, -⟩ := RegCascade.exists_order hnA
      have hmA' : C 1 * A + C 0 * B ∈ idealOfVars (Fin 15) K ^ rA := by simpa using hmA
      have h3A (x : Fin 25 → K) : eval (J rho 3 *ᵥ x) (homogeneousComponent rA A) =
          1 * eval (J rho 2 *ᵥ x) (homogeneousComponent rA A) := by
        simpa [he3] using ht 1 0 rA hmA' 3 x
      have h4A (x : Fin 25 → K) : eval (J rho 4 *ᵥ x) (homogeneousComponent rA A) =
          1 * eval (J rho 2 *ᵥ x) (homogeneousComponent rA A) := by
        simpa [he4] using ht 1 0 rA hmA' 4 x
      have h1A (x : Fin 25 → K) : eval (J rho 1 *ᵥ x) (homogeneousComponent rA A) = 0 := by
        simpa [he1] using ht 1 0 rA hmA' 1 x
      have hvars : (homogeneousComponent rA A).vars ⊆ W234 :=
        eigen_support234 hr one_ne_zero h3A h4A
      have hmaA : ∀ v, (homogeneousComponent rA A).degreeOf v ≤ 1 := by
        simpa using leading_ma_of_AB hAma hBma 1 0 rA
      exact hLA (ma_W234_van12_zero hr hmaA hvars (fun x ↦ by simpa using h3A x) h1A)
    · apply hline_contra
      intro s t n hm hne
      have h0 : ∀ x, eval (J rho 0 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
          e 0 * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) :=
        fun x ↦ ht s t n hm 0 x
      have h1 : ∀ x, eval (J rho 1 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
          e 0 * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) :=
        fun x ↦ by simpa [h01] using ht s t n hm 1 x
      have h3 : ∀ x, eval (J rho 3 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
          1 * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) :=
        fun x ↦ by simpa [he3] using ht s t n hm 3 x
      have h4 : ∀ x, eval (J rho 4 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
          1 * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) :=
        fun x ↦ by simpa [he4] using ht s t n hm 4 x
      have hW012 := eigen_support012 hr hlam h0 h1
      have hW234 := eigen_support234 hr one_ne_zero h3 h4
      have hMA : MA Wint n (homogeneousComponent n (C s * A + C t * B)) :=
        ⟨homogeneousComponent_isHomogeneous _ _, leading_ma_of_AB hAma hBma s t n,
          fun v hv ↦ mem_Wint_of_mem_W012_W234 (hW012 hv) (hW234 hv)⟩
      exact ma_Wint_link23_eq_line hr (leading_order_pos_of_eval0 (hzero s t) hne) hMA hne
        (fun x ↦ by simpa using h3 x) h0

/-! ### Section 5: The Unconditional `Sing {1,2}` Core Elimination Theorem -/

private def s12OpenPoly' (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  rename Fin.succ (allDegAlpha Q) * allDegA Q *
    clearedGradX Q (lagW3 1) * clearedGradX Q (lagW3 2)

private theorem allDegA_ne_zero_of_alpha_ne_zero' {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegA Q ≠ 0 := by
  intro h0
  have h1 : pderiv (0 : Fin 4) (allDegA Q) = rename Fin.succ (allDegAlpha Q) := by
    unfold allDegA
    rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_same, mul_one]
    have hr (F : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ F) = 0 := by
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq, add_zero]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, pderiv_mul, pderiv_X, ih, mul_zero, add_zero,
          Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Fin 4) K) (Fin.succ_ne_zero i), zero_mul]
    rw [hr, hr]; ring
  rw [h0, map_zero] at h1
  exact hα (rename_injective _ (Fin.succ_injective 3) (by rw [← h1, map_zero]))

private theorem exists_nondeg_s12 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (hT : SingW3SuppEq Q {1, 2}) :
    ∃ x : Fin 4 → K, NondegOnW3 Q {1, 2} x ∧
      normG Q x 0 = 0 ∧ normG Q x 3 = 0 ∧ normG Q x 1 ≠ 0 ∧ normG Q x 2 ≠ 0 := by
  have hα : allDegAlpha Q ≠ 0 := h.hα
  have hrα : rename Fin.succ (allDegAlpha Q) ≠ 0 := fun hz ↦
    hα (rename_injective _ (Fin.succ_injective 3) (by rw [hz, map_zero]))
  have hA : allDegA Q ≠ 0 := allDegA_ne_zero_of_alpha_ne_zero' hα
  have hg1 : clearedGradX Q (lagW3 1) ≠ 0 := (hT 1).mpr (by decide)
  have hg2 : clearedGradX Q (lagW3 2) ≠ 0 := (hT 2).mpr (by decide)
  have hne : s12OpenPoly' Q ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hrα hA) hg1) hg2
  have hex : ∃ x : Fin 4 → K, eval x (s12OpenPoly' Q) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    apply MvPolynomial.funext
    intro x; rw [map_zero]; exact hall x
  obtain ⟨x, hx⟩ := hex
  simp only [s12OpenPoly', map_mul, eval_rename] at hx
  have h1 := left_ne_zero_of_mul hx
  have hg2_cl : eval x (clearedGradX Q (lagW3 2)) ≠ 0 := right_ne_zero_of_mul hx
  have h2 := left_ne_zero_of_mul h1
  have hg1_cl : eval x (clearedGradX Q (lagW3 1)) ≠ 0 := right_ne_zero_of_mul h1
  have hmid : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  rw [hmid] at h2
  have hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0 := left_ne_zero_of_mul h2
  have hAx : eval x (allDegA Q) ≠ 0 := right_ne_zero_of_mul h2
  have hnd : NondegOnW3 Q {1, 2} x := by
    refine ⟨hαx, hAx, fun q hq ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hg1_cl
    · exact hg2_cl
  have hgz (q : Fin 4) (hq : clearedGradX Q (lagW3 q) = 0) : normG Q x q = 0 := by
    have hev := eval_clearedGradX Q (lagW3 q) x hαx
    rw [hq, map_zero] at hev
    have hp0 : eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 :=
      (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hαx)
    simp [normG, hp0]
  have hgn (q : Fin 4) (hq : eval x (clearedGradX Q (lagW3 q)) ≠ 0) : normG Q x q ≠ 0 := by
    rw [eval_clearedGradX Q (lagW3 q) x hαx] at hq
    have hp := right_ne_zero_of_mul hq
    intro hz
    simp only [normG, div_eq_zero_iff] at hz
    exact hp (neg_eq_zero.mp (hz.resolve_right hAx))
  have hg0_cl : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne0; exact (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))) ((hT 0).mp hne0)
  have hg3_cl : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne3; exact (by decide : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))) ((hT 3).mp hne3)
  exact ⟨x, hnd, hgz 0 hg0_cl, hgz 3 hg3_cl, hgn 1 hg1_cl, hgn 2 hg2_cl⟩

/-- **Unconditional `Sing {1,2}` Core Elimination Theorem**: no BHCC polynomial in `Sing {1,2}`
can lie on the core (`normC = 0`, `normA = 0`) at all nondegenerate points, regardless of whether
`LINK(12)` or `LINK(23)` fires and for all ratios `ρ = g₂ / g₁ ≠ 0`. -/
theorem false_of_sing12_core [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hcore : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      (∀ p : Fin 4, normC Q x p = 0) ∧ (∀ r : Fin 6, normA Q x r = 0)) :
    False := by
  by_cases h12_or_23 :
      (∃ d : Fin 5, deltaMap 1 (hatA Q d) ≠ 0 ∨ deltaMap 1 (hatB Q d) ≠ 0) ∨
      (∃ d : Fin 5, deltaMap 2 (hatA Q d) ≠ 0 ∨ deltaMap 2 (hatB Q d) ≠ 0)
  · -- At least one of `LINK(12)` or `LINK(23)` fires: closed by eigen-support + coreLine / hyperplane!
    obtain ⟨x, hnd, hg0, hg3, hg1, hg2⟩ := exists_nondeg_s12 h hT
    obtain ⟨hc, ha⟩ := hcore x hnd
    have hα : eval (midTriple x) (allDegAlpha Q) ≠ 0 := hnd.1
    have hA : eval x (allDegA Q) ≠ 0 := hnd.2.1
    have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
    set g1 := normG Q x 1
    set g2 := normG Q x 2
    set ρ := g2 / g1
    have hρ : ρ ≠ 0 := div_ne_zero hg2 hg1
    obtain ⟨data⟩ := anchor_two_data_of_singData h hα hA hg1 hg2
    obtain ⟨hlink01, hlink34⟩ := anchor_two_links data
    obtain ⟨hcop_raw, hA0_raw, hB0_raw, hAma_raw, hBma_raw, hF0, hF1, -⟩ := sing_reg_setup h hα hA
    set An := coreNorm g1 (centerA Q x)
    set Bn := coreNorm g1 (centerB Q x)
    have hcop : IsRelPrime An Bn := isRelPrime_coreNorm hg1 hcop_raw
    have hA0 : eval (0 : Fin 15 → K) An = 0 := eval_zero_coreNorm g1 hA0_raw
    have hB0 : eval (0 : Fin 15 → K) Bn = 0 := eval_zero_coreNorm g1 hB0_raw
    have hAma : ∀ r, An.degreeOf r ≤ 1 := fun r ↦ (degreeOf_coreNorm_le g1 _ r).trans (hAma_raw _)
    have hBma : ∀ r, Bn.degreeOf r ≤ 1 := fun r ↦ (degreeOf_coreNorm_le g1 _ r).trans (hBma_raw _)
    let e : Fin 5 → K := fun d ↦ eval (baseInit x) (data.G d) / eval (baseInit x) (data.G 2)
    have he01 : e 0 = e 1 := by simp only [e, hlink01]
    have he34 : e 3 = e 4 := by simp only [e, hlink34]
    have hlink : e 0 = 1 ∨ e 3 = 1 := by
      rcases h12_or_23 with h12 | h23
      · left
        have h12_eq : eval (baseInit x) (data.G 1) = eval (baseInit x) (data.G 2) :=
          gamma_link data.factorA data.factorB x 1 h12
        simp only [e, hlink01, h12_eq, div_self data.anchor_unit]
      · right
        have h23_eq : eval (baseInit x) (data.G 2) = eval (baseInit x) (data.G 3) :=
          gamma_link data.factorA data.factorB x 2 h23
        simp only [e, ← h23_eq, div_self data.anchor_unit]
    have htrans (s t : K) (n : ℕ) (hm : C s * An + C t * Bn ∈ idealOfVars (Fin 15) K ^ n)
        (d : Fin 5) (u : Fin 25 → K) :
        eval (J ρ d *ᵥ u) (homogeneousComponent n (C s * An + C t * Bn)) =
          e d * eval (J ρ 2 *ᵥ u) (homogeneousComponent n (C s * An + C t * Bn)) := by
      have hcomb : C s * An + C t * Bn = coreNorm g1 (C s * centerA Q x + C t * centerB Q x) := by
        simp [An, Bn, map_add, map_mul, coreNorm]
      rw [hcomb] at hm ⊢
      have hm_raw : C s * centerA Q x + C t * centerB Q x ∈ idealOfVars (Fin 15) K ^ n :=
        (mem_idealOfVars_pow_coreNorm_iff hg1).mp hm
      have htr := pencil_transfer_at_two data hF0 hF1 s t hm_raw d
      have hev := congrArg (eval (embedV5 (Fin.cons 0 u))) htr
      simp only [map_mul, eval_C] at hev
      rw [homogeneousComponent_coreNorm,
        core_regM_intertwine hMA h.hΔ hα hA hc ha hg0 hg3 hg1 d u,
        core_regM_intertwine hMA h.hΔ hα hA hc ha hg0 hg3 hg1 2 u]
      exact hev
    exact false_of_core_link12_or_23 hρ hcop hA0 hB0 hAma hBma e he01 he34 hlink htrans
  · -- Neither `LINK(12)` nor `LINK(23)` fires: closed by `false_of_sing12_core_doubleVAN`!
    push Not at h12_or_23
    exact false_of_sing12_core_doubleVAN h hT hcore h12_or_23.1 h12_or_23.2

#print axioms false_of_core_link12_or_23
#print axioms false_of_sing12_core

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
