/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CorePivot0
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CorePivot3
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreRank36
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreLinear

/-!
# Multiaffine degree bounds and the quadratic dimension bound

`MA` explicitly includes multiaffinity. The high-degree statements and degree-six
restriction kill apply to arbitrary polynomials in this space. The finite-degree
matrix theorems are separately exported by the imported coefficient modules;
no unproved identification of those matrices with an arbitrary polynomial space
is asserted here.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open Matrix MvPolynomial
variable {K : Type*} [Field K]

/-- The multiaffine homogeneous space supported on `W`, as a predicate. -/
def MA (W : Finset (Fin 15)) (r : ℕ) (P : MvPolynomial (Fin 15) K) : Prop :=
  P.IsHomogeneous r ∧ (∀ v, P.degreeOf v ≤ 1) ∧ P.vars ⊆ W

/-- A multiaffine homogeneous polynomial cannot exceed its number of allowed variables. -/
theorem ma_degree_le {W : Finset (Fin 15)} {r : ℕ} {P : MvPolynomial (Fin 15) K}
    (h : MA W r P) (hn : P ≠ 0) : r ≤ W.card := by
  classical
  obtain ⟨d, hd⟩ := (support_nonempty.mpr hn)
  have hc : P.coeff d ≠ 0 := mem_support_iff.mp hd
  have hdeg : d.degree = r := by
    rw [Finsupp.degree_eq_weight_one]
    exact h.1 hc
  have hle (v : Fin 15) : d v ≤ if v ∈ W then 1 else 0 := by
    by_cases hv : v ∈ W
    · simp only [hv, ite_true]
      exact (le_degreeOf_of_mem_support v hd).trans (h.2.1 v)
    · simp only [hv, ite_false]
      suffices d v = 0 by omega
      by_contra hnz
      have hm : v ∈ P.vars := (mem_vars_iff_mem_support v).mpr
        ⟨d, hd, Finsupp.mem_support_iff.mpr hnz⟩
      exact hv (h.2.2 hm)
  rw [← hdeg, Finsupp.degree_eq_sum]
  calc
    _ ≤ ∑ v : Fin 15, if v ∈ W then 1 else 0 := Finset.sum_le_sum fun v _ ↦ hle v
    _ = W.card := by simp

/-- There are no squarefree monomials in these six slots above degree six. -/
theorem ma_high_zero {W : Finset (Fin 15)} (hW : W.card = 6) {r : ℕ}
    (hr : 7 ≤ r) {P : MvPolynomial (Fin 15) K} (h : MA W r P) : P = 0 := by
  by_contra hn
  have hh := ma_degree_le h hn
  omega

/-- A coefficient-system kernel, for turning an injective coordinate into a dimension bound. -/
def coefficientSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) : Submodule K (Fin n → K) where
  carrier := {a | LinKernel A a}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro a b ha hb i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha i, hb i, add_zero]
  smul_mem' := by
    intro c a ha i
    simpa [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm] using
      congrArg (c * ·) (ha i)

/-- A single coordinate injective on a kernel bounds its dimension by one. -/
theorem coefficientSpace_finrank_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (j : Fin n) (hzero : ∀ a, LinKernel A a → a j = 0 → a = 0) :
    Module.finrank K (coefficientSpace A) ≤ 1 := by
  let f : coefficientSpace A →ₗ[K] K :=
    { toFun := fun a ↦ a.val j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hh := hzero (a.val-b.val) ((coefficientSpace A).sub_mem a.property b.property)
      (sub_eq_zero.mpr hab)
    exact sub_eq_zero.mp hh
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- The left quadratic eigen coefficient space has dimension at most one, uniformly. -/
theorem quadratic_left_dimension [CharZero K] {rho lam : K}
    (hr : rho ≠ 0) (hl : lam ≠ 0) :
    Module.finrank K (coefficientSpace (eigen0_2 rho lam)) ≤ 1 :=
  coefficientSpace_finrank_le_one _ 6 (fun a h hz ↦ eigen0_2_zero_of_free_zero hr hl a h hz)

/-- The right quadratic eigen coefficient space has dimension at most one, uniformly. -/
theorem quadratic_right_dimension [CharZero K] {rho lam : K}
    (hr : rho ≠ 0) (hl : lam ≠ 0) :
    Module.finrank K (coefficientSpace (eigen3_2 rho lam)) ≤ 1 :=
  coefficientSpace_finrank_le_one _ 6 (fun a h hz ↦ eigen3_2_zero_of_free_zero hr hl a h hz)

def fullExponent012 : Fin 15 →₀ ℕ := Finsupp.single 7 1 + Finsupp.single 6 1 + Finsupp.single 5 1 + Finsupp.single 12 1 + Finsupp.single 13 1 + Finsupp.single 14 1

/-- At maximal squarefree degree the only possible monomial uses all six variables. -/
theorem ma_six_monomial012 {P : MvPolynomial (Fin 15) K} (h : MA W012 6 P) :
    P = monomial fullExponent012 (P.coeff fullExponent012) := by
  classical
  have hdmon (d : Fin 15 →₀ ℕ) (hc : P.coeff d ≠ 0) : d = fullExponent012 := by
    have hs : d ∈ P.support := mem_support_iff.mpr hc
    have hdeg : d.degree = 6 := by
      rw [Finsupp.degree_eq_weight_one]
      exact h.1 hc
    have hle (i : Fin 15) : d i ≤ 1 :=
      (le_degreeOf_of_mem_support i hs).trans (h.2.1 i)
    have hout (i : Fin 15) (hi : i ∉ W012) : d i = 0 := by
      by_contra hn
      exact hi (h.2.2 ((mem_vars_iff_mem_support i).mpr
        ⟨d, hs, Finsupp.mem_support_iff.mpr hn⟩))
    have z0 := hout 0 (by decide)
    have z1 := hout 1 (by decide)
    have z2 := hout 2 (by decide)
    have z3 := hout 3 (by decide)
    have z4 := hout 4 (by decide)
    have b5 := hle 5
    have b6 := hle 6
    have b7 := hle 7
    have z8 := hout 8 (by decide)
    have z9 := hout 9 (by decide)
    have z10 := hout 10 (by decide)
    have z11 := hout 11 (by decide)
    have b12 := hle 12
    have b13 := hle 13
    have b14 := hle 14
    have hsum : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 + d 7 + d 8 + d 9 + d 10 + d 11 + d 12 + d 13 + d 14 = 6 := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc] using hdeg
    have e7 : d 7 = 1 := by omega
    have e6 : d 6 = 1 := by omega
    have e5 : d 5 = 1 := by omega
    have e12 : d 12 = 1 := by omega
    have e13 : d 13 = 1 := by omega
    have e14 : d 14 = 1 := by omega
    ext i
    fin_cases i <;> simp [fullExponent012, z0, z1, z2, z3, z4, e5, e6, e7, z8, z9, z10, z11, e12, e13, e14]
  ext d
  by_cases he : d = fullExponent012
  · subst d; simp
  · have hc : P.coeff d = 0 := by
      by_contra hn
      exact he (hdmon d hn)
    simp [coeff_monomial, hc, Ne.symm he]

/-- Any coordinate identification is injective on the degree-six one-monomial space. -/
theorem ma_six_restriction_zero012 {P : MvPolynomial (Fin 15) K}
    (h : MA W012 6 P) (f : Fin 15 → Fin 15) (hz : rename f P = 0) : P = 0 := by
  have hp := ma_six_monomial012 h
  rw [hp, rename_monomial] at hz
  have hc : P.coeff fullExponent012 = 0 := by simpa using hz
  rw [hp, hc]
  simp

def fullExponent234 : Fin 15 →₀ ℕ := Finsupp.single 10 1 + Finsupp.single 9 1 + Finsupp.single 7 1 + Finsupp.single 11 1 + Finsupp.single 12 1 + Finsupp.single 13 1

/-- At maximal squarefree degree the only possible monomial uses all six variables. -/
theorem ma_six_monomial234 {P : MvPolynomial (Fin 15) K} (h : MA W234 6 P) :
    P = monomial fullExponent234 (P.coeff fullExponent234) := by
  classical
  have hdmon (d : Fin 15 →₀ ℕ) (hc : P.coeff d ≠ 0) : d = fullExponent234 := by
    have hs : d ∈ P.support := mem_support_iff.mpr hc
    have hdeg : d.degree = 6 := by
      rw [Finsupp.degree_eq_weight_one]
      exact h.1 hc
    have hle (i : Fin 15) : d i ≤ 1 :=
      (le_degreeOf_of_mem_support i hs).trans (h.2.1 i)
    have hout (i : Fin 15) (hi : i ∉ W234) : d i = 0 := by
      by_contra hn
      exact hi (h.2.2 ((mem_vars_iff_mem_support i).mpr
        ⟨d, hs, Finsupp.mem_support_iff.mpr hn⟩))
    have z0 := hout 0 (by decide)
    have z1 := hout 1 (by decide)
    have z2 := hout 2 (by decide)
    have z3 := hout 3 (by decide)
    have z4 := hout 4 (by decide)
    have z5 := hout 5 (by decide)
    have z6 := hout 6 (by decide)
    have b7 := hle 7
    have z8 := hout 8 (by decide)
    have b9 := hle 9
    have b10 := hle 10
    have b11 := hle 11
    have b12 := hle 12
    have b13 := hle 13
    have z14 := hout 14 (by decide)
    have hsum : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 + d 7 + d 8 + d 9 + d 10 + d 11 + d 12 + d 13 + d 14 = 6 := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc] using hdeg
    have e10 : d 10 = 1 := by omega
    have e9 : d 9 = 1 := by omega
    have e7 : d 7 = 1 := by omega
    have e11 : d 11 = 1 := by omega
    have e12 : d 12 = 1 := by omega
    have e13 : d 13 = 1 := by omega
    ext i
    fin_cases i <;> simp [fullExponent234, z0, z1, z2, z3, z4, z5, z6, e7, z8, e9, e10, e11, e12, e13, z14]
  ext d
  by_cases he : d = fullExponent234
  · subst d; simp
  · have hc : P.coeff d = 0 := by
      by_contra hn
      exact he (hdmon d hn)
    simp [coeff_monomial, hc, Ne.symm he]

/-- Any coordinate identification is injective on the degree-six one-monomial space. -/
theorem ma_six_restriction_zero234 {P : MvPolynomial (Fin 15) K}
    (h : MA W234 6 P) (f : Fin 15 → Fin 15) (hz : rename f P = 0) : P = 0 := by
  have hp := ma_six_monomial234 h
  rw [hp, rename_monomial] at hz
  have hc : P.coeff fullExponent234 = 0 := by simpa using hz
  rw [hp, hc]
  simp


#print axioms ma_degree_le
#print axioms ma_high_zero
#print axioms quadratic_left_dimension
#print axioms quadratic_right_dimension
#print axioms ma_six_restriction_zero012
#print axioms ma_six_restriction_zero234
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
