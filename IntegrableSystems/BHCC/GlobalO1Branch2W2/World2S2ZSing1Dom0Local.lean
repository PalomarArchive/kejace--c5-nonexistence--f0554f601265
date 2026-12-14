/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0LocalHess
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0CaseBW02
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0CaseBCore

/-!
# Complete Local Dichotomy for `O1SingCell1` (`Dom = ∅`, `core` & `w02`)

Assembles all Phase-3 components (`World2S2ZSing1Dom0Minors`, `Reg`, `CaseBW02`, `CaseBCore`,
`Bridge`, `LocalGauge`, `LocalHess`, and `W01Cancel`) to prove the unconditional pointwise
dichotomy on a nonempty principal open:

```lean
theorem dom0_local_dichotomy [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hS : Sing1DomEmptyCore Q ∨ Sing1DomEmptyW02 Q) :
    ∃ Ω : MvPolynomial (Fin 4) K, Ω ≠ 0 ∧
      ∀ x : Fin 4 → K, eval x Ω ≠ 0 → NondegOnW3 Q {1} x →
        Sing1Dom0Bridge.ProportionalAt Q x ∨ Sing1Dom0Bridge.LagHessZeroAt Q x
```
-/

@[expose] public section

set_option maxHeartbeats 800000
set_option maxRecDepth 2500

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1Dom0Local

open MvPolynomial Matrix _root_.IntegrableSystems.Cube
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
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1W01Cancel
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1Dom0Bridge
open IntegrableSystems.BHCC.RegCascade

variable {K : Type*} [Field K]

/-! ## Section 0. Basic Multiaffine & Power-Series Helpers -/

section BasicHelpers

private theorem sum_homogeneousComponent_fin7_multiaffine_loc {F : MvPolynomial (Fin 7) K}
    (hMA : IsMultiaffine F) :
    F = ∑ k ∈ Finset.range 8, F.homogeneousComponent k := by
  ext m
  rw [MvPolynomial.coeff_sum]
  have hdeg_le : m ∈ F.support → m.degree < 8 := fun hm ↦ by
    have hle : ∑ i ∈ m.support, m i ≤ ∑ _i ∈ m.support, 1 :=
      Finset.sum_le_sum fun i _ ↦ MvPolynomial.degreeOf_le_iff.mp (hMA i) m hm
    have hcard : m.support.card ≤ 7 := by simpa using Finset.card_le_univ m.support
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
    rw [Finsupp.degree_apply]; omega
  by_cases hm : m ∈ F.support
  · rw [Finset.sum_eq_single m.degree]
    · rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl]
    · intro k _ hk; rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_right (Ne.symm hk)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (hdeg_le hm)) hnot
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs
    · exact MvPolynomial.notMem_support_iff.mp hm
    · rfl

private theorem isMultiaffine_homogeneousComponent_loc {F : MvPolynomial (Fin 7) K}
    (hMA : IsMultiaffine F) (k : ℕ) : IsMultiaffine (F.homogeneousComponent k) := fun i ↦ by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hnz := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_homogeneousComponent] at hnz
  split_ifs at hnz with hdeg
  · exact MvPolynomial.degreeOf_le_iff.mp (hMA i) m (MvPolynomial.mem_support_iff.mpr hnz)
  · exact absurd rfl hnz

private theorem coeff_zero_of_eval_zero_loc {F : MvPolynomial (Fin 7) K}
    (hF0 : eval (0 : Fin 7 → K) F = 0) : F.coeff 0 = 0 := by
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]; exact hF0

private theorem homogeneousComponent_zero_of_eval_zero_loc {F : MvPolynomial (Fin 7) K}
    (hF0 : eval (0 : Fin 7 → K) F = 0) : F.homogeneousComponent 0 = 0 := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hm
  · have hm0 : m = 0 := by
      ext j
      simp only [Finsupp.zero_apply]
      have hle : m j ≤ ∑ i ∈ m.support, m i := by
        by_cases hj : j ∈ m.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
        · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
      rw [Finsupp.degree_apply] at hm; omega
    subst hm0
    exact coeff_zero_of_eval_zero_loc hF0
  · rfl

private theorem constantCoeff_aeval_ser_eq {Ψ : Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ i, PowerSeries.constantCoeff (Ψ i) = 0) (R : MvPolynomial (Fin 7) K) :
    PowerSeries.constantCoeff (MvPolynomial.aeval Ψ R) = C (eval (0 : Fin 7 → K) R) := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply K (D0Ring K) (Ser (Fin 11) K),
      PowerSeries.algebraMap_eq, MvPolynomial.algebraMap_eq, PowerSeries.constantCoeff_C, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, aeval_X, h0 i, mul_zero, map_mul, eval_X, Pi.zero_apply,
      mul_zero, map_zero]

private theorem coeff_pow_eq_zero_of_lt {s : Ser (Fin 11) K} (hs : PowerSeries.constantCoeff s = 0) :
    ∀ k m : ℕ, m < k → PowerSeries.coeff m (s ^ k) = 0 := by
  intro k; induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (s ^ k) * PowerSeries.coeff b s)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjm : j = m
    · subst hjm; rw [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hs, mul_zero]
    · rw [ih j (by omega), zero_mul]

private theorem coeff_hom_lt_aeval_ser_loc {F : Fin 7 → Ser (Fin 11) K}
    (hF0 : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    {P : MvPolynomial (Fin 7) K} {d m : ℕ} (hP : P.IsHomogeneous d) (hm : m < d) :
    PowerSeries.coeff m (MvPolynomial.aeval F P) = 0 := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hdeg := hP (MvPolynomial.mem_support_iff.mp hs)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  rw [MvPolynomial.monomial_eq, map_mul (MvPolynomial.aeval F), aeval_C,
    IsScalarTower.algebraMap_apply K (D0Ring K) (Ser (Fin 11) K),
    PowerSeries.algebraMap_eq, MvPolynomial.algebraMap_eq, PowerSeries.coeff_C_mul]
  have hprodF : MvPolynomial.aeval F (s.prod fun i e ↦ (X i : MvPolynomial (Fin 7) K) ^ e) =
      ∏ i : Fin 7, F i ^ s i := by
    dsimp only [Finsupp.prod]
    rw [map_prod, ← Finset.prod_subset (Finset.subset_univ s.support)]
    · refine Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, aeval_X]
    · intro i _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
  rw [hprodF]
  have hvan : ∀ (u : Finset (Fin 7)) (k : ℕ), k < ∑ i ∈ u, s i →
      PowerSeries.coeff k (∏ i ∈ u, F i ^ s i) = 0 := by
    intro u; induction u using Finset.induction_on with
    | empty => intro k hk; simp at hk
    | @insert a t hat ih =>
      intro k hk; rw [Finset.sum_insert hat] at hk
      rw [Finset.prod_insert hat, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p q ↦ PowerSeries.coeff p (F a ^ s a) * PowerSeries.coeff q (∏ i ∈ t, F i ^ s i))]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hple : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      by_cases hp1 : p < s a
      · rw [coeff_pow_eq_zero_of_lt (hF0 a) (s a) p hp1, zero_mul]
      · rw [ih (k - p) (by omega), mul_zero]
  rw [hvan Finset.univ m (by omega), mul_zero]

end BasicHelpers

/-! ## Section 1. Global Aliveness / Deadness, Coprime Variable Elimination, and 7×7 Rank-Defect Minors -/

section GlobalDeadAndMinors

private theorem s1Collapse4_fam0Free (k : Fin 7) : s1Collapse4 (fam0Free k) = fam0Free k := by
  fin_cases k <;> decide

private theorem s1Collapse4_not_fam0Free :
    ∀ u : NonTop4, u.1 0 = false → (s1Collapse4 u).1 0 = false := by decide

private theorem weight_s1Collapse4 :
    ∀ u : NonTop4, Cube.weight (s1Collapse4 u).1 = Cube.weight u.1 := by decide

private theorem upperPoint_s1Collapse4 {Q : MvPolynomial (Vertex 4) K} (x : Fin 4 → K)
    (u : NonTop4) :
    upperPoint Q x (s1Collapse4 u).1 = upperPoint Q x u.1 := by
  unfold upperPoint layU topProfile
  simp only [weight_s1Collapse4 u]

omit [Field K] in
private theorem wLowNonTop_s1Collapse4 (x : Fin 4 → K) (u : NonTop4) :
    wLowNonTop (x 0) (x 1) (x 2) (x 3) (s1Collapse4 u) = wLowNonTop (x 0) (x 1) (x 2) (x 3) u := by
  unfold wLowNonTop wLowCollapse
  congr 1; exact Fin.ext (weight_s1Collapse4 u)

/-- Global deadness on `Fam₀` (`rename s1Collapse4 (wronskianSub Q (fam0Free k)) = 0`)
implies `d0Wronskian7 Q x k = 0` at every `x`. -/
theorem d0Wronskian7_eq_zero_of_global_dead [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (k : Fin 7) (hdead : rename s1Collapse4 (wronskianSub Q (fam0Free k)) = 0)
    (x : Fin 4 → K) : d0Wronskian7 Q x k = 0 := by
  refine MvPolynomial.funext fun v ↦ ?_
  rw [map_zero]
  let g : NonTop4 → K := fun u ↦ eval v (lowFam0Map x u)
  have hgs : g ∘ s1Collapse4 = g := by
    funext u
    dsimp only [Function.comp_apply, g, lowFam0Map]
    cases hu : fam0FreeIdx u with
    | some j =>
      have hj := (fam0FreeIdx_eq_some_iff u j).mp hu
      subst hj
      rw [s1Collapse4_fam0Free, fam0FreeIdx_fam0Free]
    | none =>
      have hf : u.1 0 = false := (fam0FreeIdx_eq_none_iff u).mp hu
      have hsf : fam0FreeIdx (s1Collapse4 u) = none :=
        (fam0FreeIdx_eq_none_iff _).mpr (s1Collapse4_not_fam0Free u hf)
      rw [hsf, eval_C, eval_C, wLowNonTop_s1Collapse4 x u]
  have hev : eval v (d0Wronskian7 Q x k) = eval g (wronskianSub Q (fam0Free k)) := by
    simp only [d0Wronskian7, wronskianSub, lowA7, lowB7, map_neg, pderiv_aeval_lowFam0Map,
      map_sub, map_mul, Sing1W01Cancel.eval_aeval_eq]
    change eval g (topASub Q) * -eval g (pderiv (fam0Free k) (topBSub Q)) -
      -eval g (topBSub Q) * eval g (pderiv (fam0Free k) (topASub Q)) =
      eval g (pderiv (fam0Free k) (topASub Q)) * eval g (topBSub Q) -
        eval g (topASub Q) * eval g (pderiv (fam0Free k) (topBSub Q))
    ring
  rw [hev]
  have hz := congrArg (eval g) hdead
  rw [eval_rename, hgs, map_zero] at hz
  exact hz

/-- Partial derivative commutes with `aeval (upFam0Map Q x)` at every free coordinate `i : Fin 7`. -/
theorem pderiv_aeval_upFam0Map (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (i : Fin 7) (P : MvPolynomial NonTop4 K) :
    pderiv i (aeval (upFam0Map Q x) P) = aeval (upFam0Map Q x) (pderiv (fam0Free i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add]
    by_cases hu : u = fam0Free i
    · subst hu
      simp [upFam0Map, fam0FreeIdx_fam0Free, pderiv_X]
    · have hpd0 : pderiv i (upFam0Map Q x u) = 0 := by
        dsimp only [upFam0Map]
        cases hidx : fam0FreeIdx u with
        | none => simp
        | some j =>
          have hj := (fam0FreeIdx_eq_some_iff u j).mp hidx
          have hji : j ≠ i := fun h ↦ hu (h ▸ hj.symm)
          simp [pderiv_X, Pi.single_eq_of_ne hji]
      simp [hpd0, Pi.single_eq_of_ne hu]

/-- Global deadness on `Fam₀` ALSO kills the upper Wronskian `upA7_k * upB7 - upA7 * upB7_k = 0`! -/
theorem upWronskian7_eq_zero_of_global_dead [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (k : Fin 7) (hdead : rename s1Collapse4 (wronskianSub Q (fam0Free k)) = 0)
    (x : Fin 4 → K) :
    pderiv k (upA7 Q x) * upB7 Q x - upA7 Q x * pderiv k (upB7 Q x) = 0 := by
  refine MvPolynomial.funext fun v ↦ ?_
  rw [map_zero]
  let g : NonTop4 → K := fun u ↦ eval v (upFam0Map Q x u)
  have hgs : g ∘ s1Collapse4 = g := by
    funext u
    dsimp only [Function.comp_apply, g, upFam0Map]
    cases hu : fam0FreeIdx u with
    | some j =>
      have hj := (fam0FreeIdx_eq_some_iff u j).mp hu
      subst hj
      rw [s1Collapse4_fam0Free, fam0FreeIdx_fam0Free]
    | none =>
      have hf : u.1 0 = false := (fam0FreeIdx_eq_none_iff u).mp hu
      have hsf : fam0FreeIdx (s1Collapse4 u) = none :=
        (fam0FreeIdx_eq_none_iff _).mpr (s1Collapse4_not_fam0Free u hf)
      rw [hsf, eval_C, eval_C, upperPoint_s1Collapse4 x u]
  have hev : eval v (pderiv k (upA7 Q x) * upB7 Q x - upA7 Q x * pderiv k (upB7 Q x)) =
      eval g (wronskianSub Q (fam0Free k)) := by
    simp only [wronskianSub, upA7, upB7, pderiv_aeval_upFam0Map, map_sub, map_mul,
      Sing1W01Cancel.eval_aeval_eq]
    rfl
  rw [hev]
  have hz := congrArg (eval g) hdead
  rw [eval_rename, hgs, map_zero] at hz
  exact hz

/-- A globally dead slot `k` on `Fam₀` disappears from BOTH coprime reduced factors `(A, B)`. -/
theorem notMem_vars_of_global_dead [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (k : Fin 7) (hdead : rename s1Collapse4 (wronskianSub Q (fam0Free k)) = 0)
    {x : Fin 4 → K} {d A B : MvPolynomial (Fin 7) K}
    (hd : d ≠ 0) (hAd : upA7 Q x = d * A) (hBd : upB7 Q x = d * B) (hcop : IsRelPrime A B) :
    k ∉ A.vars ∧ k ∉ B.vars := by
  have hW := upWronskian7_eq_zero_of_global_dead k hdead x
  rw [hAd, hBd, Derivation.leibniz, Derivation.leibniz] at hW
  simp only [smul_eq_mul] at hW
  have hmul : d * d * (pderiv k A * B - A * pderiv k B) = 0 := by linear_combination hW
  have hcross : pderiv k A * B = A * pderiv k B :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd hd))
  have hAdvd : A ∣ pderiv k A := hcop.dvd_of_dvd_mul_right ⟨pderiv k B, hcross⟩
  have hBdvd : B ∣ pderiv k B := hcop.symm.dvd_of_dvd_mul_right ⟨pderiv k A, by linear_combination -hcross⟩
  have hpdA : pderiv k A = 0 := pderiv_eq_zero_of_dvd hAdvd
  have hpdB : pderiv k B = 0 := pderiv_eq_zero_of_dvd hBdvd
  exact ⟨fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm (degreeOf_eq_zero_of_pderiv_eq_zero hpdA),
         fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm (degreeOf_eq_zero_of_pderiv_eq_zero hpdB)⟩

/-- Any variable consumed by the common factor `d` disappears from BOTH reduced multiaffine factors. -/
theorem notMem_vars_of_mem_vars_factor {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} {d A B : MvPolynomial (Fin 7) K}
    (hd : d ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAd : upA7 Q x = d * A) (hBd : upB7 Q x = d * B) {k : Fin 7} (hk : k ∈ d.vars) :
    k ∉ A.vars ∧ k ∉ B.vars :=
  ⟨notMem_vars_of_multiaffine_mul_mem_vars k hd hA (hAd ▸ degreeOf_upA7_le_one hMA x k) hk,
   notMem_vars_of_multiaffine_mul_mem_vars k hd hB (hBd ▸ degreeOf_upB7_le_one hMA x k) hk⟩

theorem d0RatDeriv_ne_zero_of_wronskian_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    {k : Fin 7} (hW : d0Wronskian7 Q x k ≠ 0) (m : Fin 4) :
    d0RatDeriv Q x m k ≠ 0 := by
  unfold d0RatDeriv
  refine div_ne_zero ?_ (pow_ne_zero 2 ?_)
  · intro hz
    have h0 := IsFractionRing.injective (D0Ring K) (D0Frac K) (by simpa using hz)
    exact hW (rename_injective (lowVarIdx m) (lowVarIdx_injective m) (by simpa using h0))
  · intro hz
    exact rename_lowA7_ne_zero hMA hA m (IsFractionRing.injective (D0Ring K) (D0Frac K) (by simpa using hz))

theorem d0RatDeriv_eq_zero_of_wronskian_eq_zero {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} {k : Fin 7} (hW : d0Wronskian7 Q x k = 0) (m : Fin 4) :
    d0RatDeriv Q x m k = 0 := by
  simp [d0RatDeriv, hW]

theorem d0Wronskian7_ne_zero_of_normal_ne_zero {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} {k : Fin 7}
    (hν : rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) k ≠ 0) :
    d0Wronskian7 Q x k ≠ 0 := by
  intro hz
  apply hν
  unfold rationalNormal
  have he := congrArg (eval (uLow x)) hz
  rw [map_zero] at he
  unfold d0Wronskian7 at he
  simp only [map_sub, map_mul, map_neg] at he ⊢
  rw [show eval (uLow x) (lowA7 Q x) * -eval (uLow x) (pderiv k (lowB7 Q x)) -
    -eval (uLow x) (lowB7 Q x) * eval (uLow x) (pderiv k (lowA7 Q x)) = 0 from by
      linear_combination he, zero_div]

/-- Nonzero 7×7 rational Jacobian minor on face `c` forces `aeval (d0UpCoord Q x c) d ≠ 0`. -/
theorem d0_face_nondead_of_rat_minor [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (c : Fin 4) (cols : Fin 7 → Fin 11)
    (hdet : ((genericJac (d0RatDeriv Q x) c).submatrix id cols).det ≠ 0)
    {d : MvPolynomial (Fin 7) K} (hd : d ≠ 0) :
    aeval (d0UpCoord Q x c) d ≠ 0 := by
  intro hdead
  have hM : Matrix.of (fun r s ↦ fracDeriv (cols s) (d0UpCoord Q x c r)) =
      (genericJac (d0RatDeriv Q x) c).submatrix id cols := by
    ext r s; exact fracDeriv_d0UpCoord_eq_genericJac hMA hA c r (cols s)
  exact hd (algIndep_of_jacobian_det_ne_zero (d0UpCoord Q x c) cols (by rw [hM]; exact hdet) d hdead)

private theorem det_unit_row_loc {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (r c : Fin (n + 1)) (hrc : M r c = 1) (hzero : ∀ j : Fin (n + 1), j ≠ c → M r j = 0) :
    M.det = (-1 : K) ^ (r.val + c.val) * (M.submatrix r.succAbove c.succAbove).det := by
  rw [Matrix.det_succ_row M r, Finset.sum_eq_single c]
  · rw [hrc, mul_one]
  · intro j _ hjc; rw [hzero j hjc, mul_zero, zero_mul]
  · intro hc; exact absurd (Finset.mem_univ c) hc

private theorem det_fin7_block_id4_loc (M : Matrix (Fin 7) (Fin 7) K)
    (h0 : ∀ j : Fin 7, M 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j : Fin 7, M 1 j = if j = 1 then 1 else 0)
    (h2 : ∀ j : Fin 7, M 2 j = if j = 2 then 1 else 0)
    (h3 : ∀ j : Fin 7, M 3 j = if j = 3 then 1 else 0) :
    M.det =
      M 4 4 * M 5 5 * M 6 6 - M 4 4 * M 5 6 * M 6 5 -
      M 4 5 * M 5 4 * M 6 6 + M 4 5 * M 5 6 * M 6 4 +
      M 4 6 * M 5 4 * M 6 5 - M 4 6 * M 5 5 * M 6 4 := by
  rw [det_unit_row_loc M 0 0 (by simp [h0]) (fun j hj ↦ by simp [h0, hj])]
  rw [det_unit_row_loc _ 0 0 (by simp only [Matrix.submatrix_apply, Fin.succAbove_zero]; exact h1 1)
    (fun j hj ↦ by
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      change M 1 (Fin.succ j) = 0
      rw [h1]; exact ite_eq_right fun hc ↦ hj (Fin.succ_injective _ hc))]
  rw [det_unit_row_loc _ 0 0 (by simp only [Matrix.submatrix_apply, Fin.succAbove_zero]; exact h2 2)
    (fun j hj ↦ by
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      change M 2 (Fin.succ (Fin.succ j)) = 0
      rw [h2]; exact ite_eq_right fun hc ↦ hj (Fin.succ_injective _ (Fin.succ_injective _ hc)))]
  rw [det_unit_row_loc _ 0 0 (by simp only [Matrix.submatrix_apply, Fin.succAbove_zero]; exact h3 3)
    (fun j hj ↦ by
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      change M 3 (Fin.succ (Fin.succ (Fin.succ j))) = 0
      rw [h3]; exact ite_eq_right fun hc ↦
        hj (Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ hc))))]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
  change M 4 4 * M 5 5 * M 6 6 - M 4 4 * M 5 6 * M 6 5 - M 4 5 * M 5 4 * M 6 6 +
    M 4 5 * M 5 6 * M 6 4 + M 4 6 * M 5 4 * M 6 5 - M 4 6 * M 5 5 * M 6 4 = _
  ring

theorem df4c_7x7_minor0 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 3).submatrix id ![4, 7, 9, 10, 0, 1, 2]).det =
      d 0 0 * d 1 1 * d 2 2 + d 0 1 * d 1 0 * d 2 1 - d 0 1 * d 1 1 * d 2 0 := by
  rw [det_fin7_block_id4_loc]
  · dsimp [Matrix.submatrix, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring
  all_goals intro j; fin_cases j <;> rfl

theorem df4c_7x7_minor1 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 3).submatrix id ![4, 7, 9, 10, 0, 1, 3]).det =
      -d 0 0 * d 1 2 * d 2 1 + d 0 2 * d 1 0 * d 2 1 - d 0 2 * d 1 1 * d 2 0 := by
  rw [det_fin7_block_id4_loc]
  · dsimp [Matrix.submatrix, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring
  all_goals intro j; fin_cases j <;> rfl

end GlobalDeadAndMinors

/-! ## Section 2. `stratumJac 0 q` Closure, Projection, and Pencil Exclusions -/

section P0ClosureAndProj

theorem stratumJac_p0_face1_surjective (q : K) :
    Function.Surjective (RegCascade.act (stratumJac 0 q 0)) := by
  unfold stratumJac; exact genericJac_face1_surjective one_ne_zero

/-- General right-inverse vanishing lemma for `stratumJac 0 q c` on any subset `S ⊆ Fin 7`. -/
theorem eq_zero_of_aeval_p0_eq_zero_of_injOn (q : K) {c : Fin 4} {S : Finset (Fin 7)}
    {P : MvPolynomial (Fin 7) K} (hvars : ∀ i : Fin 7, i ∈ P.vars → i ∈ S)
    (invMap : Fin 11 → MvPolynomial (Fin 7) K)
    (hinv : ∀ i ∈ S, MvPolynomial.aeval invMap (jacLin (stratumJac 0 q c) i) = X i)
    (hzero : MvPolynomial.aeval (jacLin (stratumJac 0 q c)) P = 0) : P = 0 := by
  have hcomp := congrArg (MvPolynomial.aeval invMap) hzero
  rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at hcomp
  have hsame : MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval invMap (jacLin (stratumJac 0 q c) i)) P =
      MvPolynomial.aeval (X : Fin 7 → MvPolynomial (Fin 7) K) P :=
    Sing1W01Cancel.aeval_congr_vars fun i hi ↦ hinv i (hvars i hi)
  rw [hsame, aeval_X_left_apply] at hcomp
  exact hcomp

theorem jacLin_p0_eval (q : K) (c : Fin 4) (i : Fin 7) (invMap : Fin 11 → MvPolynomial (Fin 7) K) :
    MvPolynomial.aeval invMap (jacLin (stratumJac 0 q c) i) =
      ∑ j : Fin 11, C (stratumJac 0 q c i j) * invMap j := by
  unfold jacLin; simp [map_sum, map_mul, MvPolynomial.algebraMap_eq]

theorem eq_zero_of_p0_face4_zero_on_46 (q : K) {P : MvPolynomial (Fin 7) K}
    (hvars : ∀ i : Fin 7, i ∈ P.vars → i = 4 ∨ i = 6)
    (hzero : MvPolynomial.aeval (jacLin (stratumJac 0 q 3)) P = 0) : P = 0 :=
  eq_zero_of_aeval_p0_eq_zero_of_injOn q (S := {4, 6})
    (fun i hi ↦ by rcases hvars i hi with rfl | rfl <;> simp)
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, X 6, X 4]
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [jacLin_p0_eval, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      rcases hi with rfl | rfl <;>
        (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; simp))
    hzero

theorem eq_zero_of_p0_face4_zero_on_036 (q : K) {P : MvPolynomial (Fin 7) K}
    (hvars : ∀ i : Fin 7, i ∈ P.vars → i = 0 ∨ i = 3 ∨ i = 6)
    (hzero : MvPolynomial.aeval (jacLin (stratumJac 0 q 3)) P = 0) : P = 0 :=
  eq_zero_of_aeval_p0_eq_zero_of_injOn q (S := {0, 3, 6})
    (fun i hi ↦ by rcases hvars i hi with rfl | rfl | rfl <;> simp)
    ![0, 0, 0, 0, X 0, 0, 0, 0, 0, X 6, X 3]
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [jacLin_p0_eval, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      rcases hi with rfl | rfl | rfl <;>
        (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; simp))
    hzero

theorem eq_zero_of_p0_face4_zero_on_014 (q : K) {P : MvPolynomial (Fin 7) K}
    (hvars : ∀ i : Fin 7, i ∈ P.vars → i = 0 ∨ i = 1 ∨ i = 4)
    (hzero : MvPolynomial.aeval (jacLin (stratumJac 0 q 3)) P = 0) : P = 0 :=
  eq_zero_of_aeval_p0_eq_zero_of_injOn q (S := {0, 1, 4})
    (fun i hi ↦ by rcases hvars i hi with rfl | rfl | rfl <;> simp)
    ![0, 0, 0, 0, X 0, 0, 0, X 1, 0, 0, X 4]
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [jacLin_p0_eval, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      rcases hi with rfl | rfl | rfl <;>
        (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; simp))
    hzero

theorem eq_zero_of_p0_face3_zero_on_03 (q : K) {P : MvPolynomial (Fin 7) K}
    (hvars : ∀ i : Fin 7, i ∈ P.vars → i = 0 ∨ i = 3)
    (hzero : MvPolynomial.aeval (jacLin (stratumJac 0 q 2)) P = 0) : P = 0 :=
  eq_zero_of_aeval_p0_eq_zero_of_injOn q (S := {0, 3})
    (fun i hi ↦ by rcases hvars i hi with rfl | rfl <;> simp)
    ![0, 0, 0, X 0, 0, 0, 0, 0, 0, 0, X 3]
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [jacLin_p0_eval, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      rcases hi with rfl | rfl <;>
        (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; simp))
    hzero

theorem eq_zero_of_p0_face3_zero_on_0123 (q : K) {P : MvPolynomial (Fin 7) K}
    (hvars : ∀ i : Fin 7, i ∈ P.vars → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3)
    (hzero : MvPolynomial.aeval (jacLin (stratumJac 0 q 2)) P = 0) : P = 0 :=
  eq_zero_of_aeval_p0_eq_zero_of_injOn q (S := {0, 1, 2, 3})
    (fun i hi ↦ by rcases hvars i hi with rfl | rfl | rfl | rfl <;> simp)
    ![0, 0, 0, X 0, 0, 0, X 1, 0, X 2, 0, X 3]
    (fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [jacLin_p0_eval, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      rcases hi with rfl | rfl | rfl | rfl <;>
        (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; simp))
    hzero

private theorem pull_eq_aeval_jacLin {M : Matrix (Fin 7) (Fin 11) K} (P : MvPolynomial (Fin 7) K) :
    RegCascade.pull M P = MvPolynomial.aeval (jacLin M) P := rfl

private theorem notMem_vars_of_single_mem_invSubmoduleCZ [CharZero K]
    {P : MvPolynomial (Fin 7) K} {i : Fin 7}
    (hmem : Pi.single i (1 : K) ∈ invSubmoduleCZ P) : i ∉ P.vars := by
  classical
  intro hi
  have hpd0 : pderiv i P = 0 := by
    refine MvPolynomial.funext fun v ↦ ?_
    rw [map_zero]
    have hpoly : MvPolynomial.aeval (fun j : Fin 7 ↦
        if j = i then Polynomial.C (v j) + Polynomial.X else Polynomial.C (v j)) P =
        Polynomial.C (eval v P) := by
      have hroot : ∀ t : K, Polynomial.eval t
          (MvPolynomial.aeval (fun j : Fin 7 ↦
            if j = i then Polynomial.C (v j) + Polynomial.X else Polynomial.C (v j)) P -
            Polynomial.C (eval v P)) = 0 := fun t ↦ by
        have haux (R : MvPolynomial (Fin 7) K) :
            Polynomial.eval t (MvPolynomial.aeval (fun j : Fin 7 ↦
              if j = i then Polynomial.C (v j) + Polynomial.X else Polynomial.C (v j)) R) =
              eval (v + t • Pi.single i (1 : K)) R := by
          induction R using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
          | mul_X p j ih =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, ih]
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
        rw [Polynomial.eval_sub, Polynomial.eval_C, haux P,
          (invSubmoduleCZ P).smul_mem t hmem v, sub_self]
      have hsub0 : MvPolynomial.aeval (fun j : Fin 7 ↦
          if j = i then Polynomial.C (v j) + Polynomial.X else Polynomial.C (v j)) P -
          Polynomial.C (eval v P) = 0 := by
        by_contra hne
        have hfin : ((MvPolynomial.aeval (fun j : Fin 7 ↦
            if j = i then Polynomial.C (v j) + Polynomial.X else Polynomial.C (v j)) P -
            Polynomial.C (eval v P)).roots.toFinset : Set K).Finite := Finset.finite_toSet _
        have hinf : Set.Infinite (Set.range (Nat.cast : ℕ → K)) :=
          Set.infinite_range_of_injective Nat.cast_injective
        obtain ⟨_, ⟨n, rfl⟩, hnot⟩ := (hinf.sdiff hfin).nonempty
        apply hnot
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        exact hroot (n : K)
      exact sub_eq_zero.mp hsub0
    have hderiv (R : MvPolynomial (Fin 7) K) :
        Polynomial.eval 0 (Polynomial.derivative
          (MvPolynomial.aeval (fun j : Fin 7 ↦
            if j = i then Polynomial.C (v j) + Polynomial.X else Polynomial.C (v j)) R)) =
          eval v (pderiv i R) := by
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
      | mul_X p j ih =>
        have hev0 (S : MvPolynomial (Fin 7) K) :
            Polynomial.eval 0 (MvPolynomial.aeval (fun j : Fin 7 ↦
              if j = i then Polynomial.C (v j) + Polynomial.X else Polynomial.C (v j)) S) = eval v S := by
          induction S using MvPolynomial.induction_on with
          | C a => simp
          | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
          | mul_X a k ihk =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ihk]
            by_cases hki : k = i <;> simp [hki]
        rw [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_mul, ih, hev0, Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul,
          map_add, map_mul, map_mul, eval_X]
        by_cases hji : j = i
        · subst hji; simp [Pi.single_eq_same]; ring
        · simp [hji]; ring
    have hd := congrArg (fun f ↦ Polynomial.eval 0 (Polynomial.derivative f)) hpoly
    rw [hderiv P, Polynomial.derivative_C, Polynomial.eval_zero] at hd
    exact hd
  exact mem_vars_iff_degreeOf_ne_zero.mp hi (degreeOf_eq_zero_of_pderiv_eq_zero hpd0)

/-- Usable Face 2 with ANY nonzero scalar `lam`: forces `P.vars ⊆ {1, 4, 5, 6}` AND exact equality
`aeval (jacLin (stratumJac 0 q 1)) P = aeval (jacLin (stratumJac 0 q 0)) P`! -/
theorem vars_subset_and_eq_of_p0_face2_smul [CharZero K] (q : K) {lam : K} (hlam : lam ≠ 0)
    {P : MvPolynomial (Fin 7) K}
    (heq : MvPolynomial.aeval (jacLin (stratumJac 0 q 1)) P =
      C lam * MvPolynomial.aeval (jacLin (stratumJac 0 q 0)) P) :
    ((0 : Fin 7) ∉ P.vars ∧ (2 : Fin 7) ∉ P.vars ∧ (3 : Fin 7) ∉ P.vars) ∧
    MvPolynomial.aeval (jacLin (stratumJac 0 q 1)) P =
      MvPolynomial.aeval (jacLin (stratumJac 0 q 0)) P := by
  have hclos := invSubmoduleCZ_closed_of_pull_smul (M₂ := stratumJac 0 q 1) (P := P)
    hlam (stratumJac_p0_face1_surjective q)
    (by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, pull_eq_aeval_jacLin, pull_eq_aeval_jacLin]; exact heq)
  obtain ⟨he0, he2, he3⟩ := closure_p0_face2 q (invSubmoduleCZ P) hclos
  have h0 : (0 : Fin 7) ∉ P.vars := notMem_vars_of_single_mem_invSubmoduleCZ he0
  have h2 : (2 : Fin 7) ∉ P.vars := notMem_vars_of_single_mem_invSubmoduleCZ he2
  have h3 : (3 : Fin 7) ∉ P.vars := notMem_vars_of_single_mem_invSubmoduleCZ he3
  refine ⟨⟨h0, h2, h3⟩, ?_⟩
  refine Sing1W01Cancel.aeval_congr_vars fun i hi ↦ ?_
  fin_cases i
  · exact absurd hi h0
  · unfold jacLin; refine Finset.sum_congr rfl fun j _ ↦ ?_
    fin_cases j <;> rfl
  · exact absurd hi h2
  · exact absurd hi h3
  · unfold jacLin; refine Finset.sum_congr rfl fun j _ ↦ ?_
    fin_cases j <;> rfl
  · unfold jacLin; refine Finset.sum_congr rfl fun j _ ↦ ?_
    fin_cases j <;> rfl
  · unfold jacLin; refine Finset.sum_congr rfl fun j _ ↦ ?_
    fin_cases j <;> rfl

/-- Usable Face 3 with ANY nonzero scalar `lam`: forces `P.vars ⊆ {4, 6}`! -/
theorem vars_subset_of_p0_face3_smul [CharZero K] (q : K) {lam : K} (hlam : lam ≠ 0)
    {P : MvPolynomial (Fin 7) K}
    (heq : MvPolynomial.aeval (jacLin (stratumJac 0 q 2)) P =
      C lam * MvPolynomial.aeval (jacLin (stratumJac 0 q 0)) P) :
    ∀ i : Fin 7, i ∈ P.vars → i = 4 ∨ i = 6 := by
  have hclos := invSubmoduleCZ_closed_of_pull_smul (M₂ := stratumJac 0 q 2) (P := P)
    hlam (stratumJac_p0_face1_surjective q)
    (by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, pull_eq_aeval_jacLin, pull_eq_aeval_jacLin]; exact heq)
  obtain ⟨he0, he1, he2, he3, he5⟩ := closure_p0_face3 q (invSubmoduleCZ P) hclos
  intro i hi
  fin_cases i
  · exact absurd hi (notMem_vars_of_single_mem_invSubmoduleCZ he0)
  · exact absurd hi (notMem_vars_of_single_mem_invSubmoduleCZ he1)
  · exact absurd hi (notMem_vars_of_single_mem_invSubmoduleCZ he2)
  · exact absurd hi (notMem_vars_of_single_mem_invSubmoduleCZ he3)
  · exact Or.inl rfl
  · exact absurd hi (notMem_vars_of_single_mem_invSubmoduleCZ he5)
  · exact Or.inr rfl

/-- Usable Face 4 with ANY nonzero scalar `lam`: forces `P.vars ⊆ {4}`! -/
theorem vars_subset_of_p0_face4_smul [CharZero K] (q : K) {lam : K} (hlam : lam ≠ 0)
    {P : MvPolynomial (Fin 7) K}
    (heq : MvPolynomial.aeval (jacLin (stratumJac 0 q 3)) P =
      C lam * MvPolynomial.aeval (jacLin (stratumJac 0 q 0)) P) :
    ∀ i : Fin 7, i ∈ P.vars → i = 4 := by
  have hclos := invSubmoduleCZ_closed_of_pull_smul (M₂ := stratumJac 0 q 3) (P := P)
    hlam (stratumJac_p0_face1_surjective q)
    (by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, pull_eq_aeval_jacLin, pull_eq_aeval_jacLin]; exact heq)
  have hhyp := closure_p0_face4 q (invSubmoduleCZ P) hclos
  intro i hi
  by_contra hne
  exact notMem_vars_of_single_mem_invSubmoduleCZ (hhyp (Pi.single i 1) (by simp [Pi.single_eq_of_ne (Ne.symm hne)])) hi

/-- A nonzero homogeneous multiaffine polynomial of degree `r ≥ 1` with `vars ⊆ {4}` MUST have
`r = 1` and `P = C c * X 4` with `c ≠ 0`! -/
theorem leading_form_in_X4_eq {P : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P) (hHom : P.IsHomogeneous r) (hr : 1 ≤ r) (hPne : P ≠ 0)
    (hvars : ∀ i : Fin 7, i ∈ P.vars → i = 4) :
    r = 1 ∧ ∃ c : K, c ≠ 0 ∧ P = C c * X 4 := by
  have hr1 : r = 1 := by
    by_contra hne
    have hgt : (({4} : Finset (Fin 7)).card) < r := by simp; omega
    exact hPne (eq_zero_of_isMultiaffine_isHomogeneous_gt_card hMA hHom
      (fun i hi ↦ by simp [hvars i hi]) hgt)
  subst hr1
  refine ⟨rfl, P.coeff (Finsupp.single 4 1), ?_, ?_⟩
  · intro hc0
    apply hPne
    ext m
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hm
    have hsupp : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hm
    have hdeg := hHom hm
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hzero_ne4 : ∀ j : Fin 7, j ≠ 4 → m j = 0 := fun j hj ↦ by
      by_contra hmj
      exact hj (hvars j ((mem_vars_iff_mem_support j).mpr ⟨m, hsupp, Finsupp.mem_support_iff.mpr hmj⟩))
    have hm4 : m 4 = 1 := by
      rw [Finset.sum_eq_single 4 (fun j _ hj ↦ hzero_ne4 j hj) (fun h ↦ absurd (Finset.mem_univ 4) h)] at hdeg
      exact hdeg
    have hmeq : m = Finsupp.single 4 1 := by
      ext j; by_cases hj : j = 4
      · subst hj; simp [hm4]
      · rw [hzero_ne4 j hj, Finsupp.single_eq_of_ne hj]
    rw [hmeq] at hm; exact hm hc0
  · ext m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with hm
    · subst hm; rw [mul_one]
    · rw [mul_zero]
      by_contra hnz
      have hsupp : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hnz
      have hdeg := hHom hnz
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
      have hzero_ne4 : ∀ j : Fin 7, j ≠ 4 → m j = 0 := fun j hj ↦ by
        by_contra hmj
        exact hj (hvars j ((mem_vars_iff_mem_support j).mpr ⟨m, hsupp, Finsupp.mem_support_iff.mpr hmj⟩))
      have hm4 : m 4 = 1 := by
        rw [Finset.sum_eq_single 4 (fun j _ hj ↦ hzero_ne4 j hj) (fun h ↦ absurd (Finset.mem_univ 4) h)] at hdeg
        exact hdeg
      apply hm
      ext j; by_cases hj : j = 4
      · subst hj; simp [hm4]
      · rw [Finsupp.single_eq_of_ne hj, hzero_ne4 j hj]

/-- A nonzero homogeneous multiaffine polynomial with `vars = ∅` and `r ≥ 1` is impossible. -/
theorem eq_zero_of_hom_empty_vars {P : MvPolynomial (Fin 7) K} {r : ℕ}
    (hMA : IsMultiaffine P) (hHom : P.IsHomogeneous r) (hr : 1 ≤ r)
    (hvars : ∀ i : Fin 7, i ∉ P.vars) : P = 0 :=
  eq_zero_of_isMultiaffine_isHomogeneous_gt_card (S := ∅) hMA hHom
    (fun i hi ↦ False.elim (hvars i hi)) (by simp; omega)

/-- Minimal nonzero homogeneous degree of any nonzero multiaffine polynomial vanishing at `0`. -/
theorem exists_min_deg_multiaffine {F : MvPolynomial (Fin 7) K}
    (hMA : IsMultiaffine F) (hF0 : eval (0 : Fin 7 → K) F = 0) (hFne : F ≠ 0) :
    ∃ r : ℕ, 1 ≤ r ∧ (∀ k < r, F.homogeneousComponent k = 0) ∧ F.homogeneousComponent r ≠ 0 := by
  classical
  have hcomp0 : F.homogeneousComponent 0 = 0 := homogeneousComponent_zero_of_eval_zero_loc hF0
  have hex : ∃ k : ℕ, F.homogeneousComponent k ≠ 0 := by
    by_contra hall; push Not at hall
    apply hFne
    rw [sum_homogeneousComponent_fin7_multiaffine_loc hMA]
    exact Finset.sum_eq_zero fun k _ ↦ hall k
  let r := Nat.find hex
  have hr_ne : F.homogeneousComponent r ≠ 0 := Nat.find_spec hex
  have hr_min : ∀ k < r, F.homogeneousComponent k = 0 := fun k hk ↦ by
    by_contra hne; exact Nat.find_min hex hk hne
  have hr_pos : 1 ≤ r := by
    by_contra hlt; have hr0 : r = 0 := by omega
    rw [hr0] at hr_ne; exact hr_ne hcomp0
  exact ⟨r, hr_pos, hr_min, hr_ne⟩

/-- **2D Coprime Multiaffine Pencil Exclusion from `vars ⊆ {4}`:**
No two `K`-linearly independent multiaffine polynomials vanishing at `0` can have EVERY nonzero
linear combination's minimal leading form lie in `span(X 4)`. -/
theorem false_of_pencil_leading_in_X4 {A B : MvPolynomial (Fin 7) K}
    (hMA_A : IsMultiaffine A) (hMA_B : IsMultiaffine B)
    (hA0 : eval (0 : Fin 7 → K) A = 0) (hB0 : eval (0 : Fin 7 → K) B = 0)
    (hIndep : ∀ a b : K, (a ≠ 0 ∨ b ≠ 0) → C a * A + C b * B ≠ 0)
    (hinX4 : ∀ (a b : K) (r : ℕ), (a ≠ 0 ∨ b ≠ 0) → 1 ≤ r →
      (∀ k < r, (C a * A + C b * B).homogeneousComponent k = 0) →
      (C a * A + C b * B).homogeneousComponent r ≠ 0 →
      ∀ i : Fin 7, i ∈ ((C a * A + C b * B).homogeneousComponent r).vars → i = 4) : False := by
  have hAne : A ≠ 0 := by simpa using hIndep 1 0 (Or.inl one_ne_zero)
  have hBne : B ≠ 0 := by simpa using hIndep 0 1 (Or.inr one_ne_zero)
  obtain ⟨rA, hrA_pos, hrA_min, hrA_ne⟩ := exists_min_deg_multiaffine hMA_A hA0 hAne
  obtain ⟨rB, hrB_pos, hrB_min, hrB_ne⟩ := exists_min_deg_multiaffine hMA_B hB0 hBne
  have hA_eq : C (1 : K) * A + C (0 : K) * B = A := by simp
  have hB_eq : C (0 : K) * A + C (1 : K) * B = B := by simp
  have hA_vars : ∀ i : Fin 7, i ∈ (A.homogeneousComponent rA).vars → i = 4 := by
    rw [← hA_eq] at hrA_min hrA_ne ⊢
    exact hinX4 1 0 rA (Or.inl one_ne_zero) hrA_pos hrA_min hrA_ne
  have hB_vars : ∀ i : Fin 7, i ∈ (B.homogeneousComponent rB).vars → i = 4 := by
    rw [← hB_eq] at hrB_min hrB_ne ⊢
    exact hinX4 0 1 rB (Or.inr one_ne_zero) hrB_pos hrB_min hrB_ne
  obtain ⟨hrA1, cA, hcA_ne, hA1⟩ := leading_form_in_X4_eq
    (isMultiaffine_homogeneousComponent_loc hMA_A rA) (MvPolynomial.homogeneousComponent_isHomogeneous rA A)
    hrA_pos hrA_ne hA_vars
  obtain ⟨hrB1, cB, hcB_ne, hB1⟩ := leading_form_in_X4_eq
    (isMultiaffine_homogeneousComponent_loc hMA_B rB) (MvPolynomial.homogeneousComponent_isHomogeneous rB B)
    hrB_pos hrB_ne hB_vars
  subst hrA1; subst hrB1
  let D : MvPolynomial (Fin 7) K := C cB * A + C (-cA) * B
  have hD_ne : D ≠ 0 := hIndep cB (-cA) (Or.inl hcB_ne)
  have hMA_D : IsMultiaffine D := fun i ↦ by
    refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hMA_A i)
    · exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hMA_B i)
  have hD0 : eval (0 : Fin 7 → K) D = 0 := by
    simp only [D, map_add, map_mul, eval_C, hA0, hB0]; ring
  have hD_comp (k : ℕ) : D.homogeneousComponent k =
      C cB * A.homogeneousComponent k + C (-cA) * B.homogeneousComponent k := by
    ext m
    simp only [D, MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvPolynomial.coeff_C_mul]
    split_ifs <;> simp
  have hD1 : D.homogeneousComponent 1 = 0 := by rw [hD_comp 1, hA1, hB1, map_neg]; ring
  obtain ⟨rD, hrD_pos, hrD_min, hrD_ne⟩ := exists_min_deg_multiaffine hMA_D hD0 hD_ne
  have hD_vars : ∀ i : Fin 7, i ∈ (D.homogeneousComponent rD).vars → i = 4 :=
    hinX4 cB (-cA) rD (Or.inl hcB_ne) hrD_pos hrD_min hrD_ne
  obtain ⟨hrD1, _, _, _⟩ := leading_form_in_X4_eq
    (isMultiaffine_homogeneousComponent_loc hMA_D rD) (MvPolynomial.homogeneousComponent_isHomogeneous rD D)
    hrD_pos hrD_ne hD_vars
  rw [hrD1] at hrD_ne
  exact hrD_ne hD1

end P0ClosureAndProj

/-! ## Section 3. Power-Series Truncation & Order `r` / `r + 1` Extraction -/

section SeriesExtraction

theorem coeff_lt_aeval_multiaffine {Ψ : Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ i, PowerSeries.constantCoeff (Ψ i) = 0)
    {F : MvPolynomial (Fin 7) K} (hMA : IsMultiaffine F) {r m : ℕ}
    (hmin : ∀ k < r, F.homogeneousComponent k = 0) (hm : m < r) :
    PowerSeries.coeff m (MvPolynomial.aeval Ψ F) = 0 := by
  rw [sum_homogeneousComponent_fin7_multiaffine_loc hMA, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkr : k < r
  · rw [hmin k hkr, map_zero, map_zero]
  · exact coeff_hom_lt_aeval_ser_loc h0 (MvPolynomial.homogeneousComponent_isHomogeneous k F) (by omega)

theorem coeff_r_aeval_multiaffine {Ψ : Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ i, PowerSeries.constantCoeff (Ψ i) = 0)
    {F : MvPolynomial (Fin 7) K} (hMA : IsMultiaffine F) {r : ℕ}
    (hmin : ∀ k < r, F.homogeneousComponent k = 0) :
    PowerSeries.coeff r (MvPolynomial.aeval Ψ F) =
      MvPolynomial.aeval (fun i ↦ PowerSeries.coeff 1 (Ψ i)) (F.homogeneousComponent r) := by
  by_cases hr8 : r < 8
  · conv_lhs => rw [sum_homogeneousComponent_fin7_multiaffine_loc hMA, map_sum, map_sum]
    rw [Finset.sum_eq_single r]
    · exact coeff_hom_aeval_ser h0 (MvPolynomial.homogeneousComponent_isHomogeneous r F)
    · intro k _ hkr
      by_cases hlt : k < r
      · rw [hmin k hlt, map_zero, map_zero]
      · exact coeff_hom_lt_aeval_ser_loc h0 (MvPolynomial.homogeneousComponent_isHomogeneous k F) (by omega)
    · intro hnot; exact absurd (Finset.mem_range.mpr hr8) hnot
  · have hFr0 : F.homogeneousComponent r = 0 := by
      ext m; rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hdeg
      · by_contra hnz
        have hle : ∑ i ∈ m.support, m i ≤ ∑ _i ∈ m.support, 1 :=
          Finset.sum_le_sum fun i _ ↦ MvPolynomial.degreeOf_le_iff.mp (hMA i) m (MvPolynomial.mem_support_iff.mpr hnz)
        have hcard : m.support.card ≤ 7 := by simpa using Finset.card_le_univ m.support
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
        rw [Finsupp.degree_apply] at hdeg; omega
      · rfl
    rw [hFr0, map_zero, sum_homogeneousComponent_fin7_multiaffine_loc hMA, map_sum, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk8 : k < 8 := Finset.mem_range.mp hk
    rw [hmin k (by omega), map_zero, map_zero]

theorem coeff_r_succ_aeval_multiaffine {Ψ : Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ i, PowerSeries.constantCoeff (Ψ i) = 0)
    {F : MvPolynomial (Fin 7) K} (hMA : IsMultiaffine F) {r : ℕ}
    (hmin : ∀ k < r, F.homogeneousComponent k = 0) :
    PowerSeries.coeff (r + 1) (MvPolynomial.aeval Ψ F) =
      MvPolynomial.aeval (fun i ↦ PowerSeries.coeff 1 (Ψ i)) (F.homogeneousComponent (r + 1)) +
      ∑ i : Fin 7, MvPolynomial.aeval (fun j ↦ PowerSeries.coeff 1 (Ψ j))
          (pderiv i (F.homogeneousComponent r)) * PowerSeries.coeff 2 (Ψ i) := by
  have hgt7 (k : ℕ) (hk : 8 ≤ k) : F.homogeneousComponent k = 0 := by
    ext m; rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hdeg
    · by_contra hnz
      have hle : ∑ i ∈ m.support, m i ≤ ∑ _i ∈ m.support, 1 :=
        Finset.sum_le_sum fun i _ ↦ MvPolynomial.degreeOf_le_iff.mp (hMA i) m (MvPolynomial.mem_support_iff.mpr hnz)
      have hcard : m.support.card ≤ 7 := by simpa using Finset.card_le_univ m.support
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
      rw [Finsupp.degree_apply] at hdeg; omega
    · rfl
  have hF_split : F = F.homogeneousComponent r + F.homogeneousComponent (r + 1) +
      ∑ k ∈ (Finset.range 8).filter (fun k ↦ r + 2 ≤ k), F.homogeneousComponent k := by
    conv_lhs => rw [sum_homogeneousComponent_fin7_multiaffine_loc hMA]
    have hpt : ∀ k ∈ Finset.range 8, F.homogeneousComponent k =
        (if k = r then F.homogeneousComponent r else 0) +
        (if k = r + 1 then F.homogeneousComponent (r + 1) else 0) +
        (if r + 2 ≤ k then F.homogeneousComponent k else 0) := fun k _ ↦ by
      by_cases hlt : k < r
      · rw [hmin k hlt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
      · by_cases h0' : k = r
        · subst h0'; simp
        · by_cases h1' : k = r + 1
          · subst h1'; simp
          · have hge : r + 2 ≤ k := by omega
            simp [h0', h1', hge]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_filter]
    have hsum_ite (n : ℕ) : (∑ k ∈ Finset.range 8, if k = n then F.homogeneousComponent n else 0) =
        F.homogeneousComponent n := by
      by_cases hn : n < 8
      · simp [hn]
      · rw [hgt7 n (by omega), Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl]
    rw [hsum_ite r, hsum_ite (r + 1)]
  conv_lhs => rw [hF_split, map_add, map_add, map_add, map_add, map_sum, map_sum]
  have htail : ∑ k ∈ (Finset.range 8).filter (fun k ↦ r + 2 ≤ k),
      PowerSeries.coeff (r + 1) (MvPolynomial.aeval Ψ (F.homogeneousComponent k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk2 : r + 2 ≤ k := (Finset.mem_filter.mp hk).2
    exact coeff_hom_lt_aeval_ser_loc h0 (MvPolynomial.homogeneousComponent_isHomogeneous k F) (by omega)
  rw [htail, add_zero, coeff_hom_succ_aeval_ser h0 (MvPolynomial.homogeneousComponent_isHomogeneous r F),
    coeff_hom_aeval_ser h0 (MvPolynomial.homogeneousComponent_isHomogeneous (r + 1) F), add_comm]

/-- A homogeneous degree-1 polynomial in `MvPolynomial (Fin 11) K` equals `linForm11 e`. -/
theorem exists_linForm11_of_isHomogeneous_one {P : MvPolynomial (Fin 11) K} (hP : P.IsHomogeneous 1) :
    ∃ e : Fin 11 → K, P = linForm11 e := by
  refine ⟨fun j ↦ P.coeff (Finsupp.single j 1), ?_⟩
  ext m
  rw [linForm11, MvPolynomial.coeff_sum]
  by_cases hdeg : m.degree = 1
  · have hex : ∃ j : Fin 11, m = Finsupp.single j 1 := by
      have hne : m.support.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        rw [Finsupp.degree_apply, he, Finset.sum_empty] at hdeg; omega
      obtain ⟨j, hj⟩ := hne
      have hmj_pos : 1 ≤ m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hmj_le : m j ≤ 1 := by
        rw [← hdeg, Finsupp.degree_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
      have hmj1 : m j = 1 := by omega
      refine ⟨j, ?_⟩
      ext k; by_cases hkj : k = j
      · subst hkj; simp [hmj1]
      · rw [Finsupp.single_eq_of_ne hkj]
        by_contra hmk
        have hk_mem : k ∈ m.support := Finsupp.mem_support_iff.mpr hmk
        have hsum_ge : m j + m k ≤ ∑ i ∈ m.support, m i := by
          rw [← Finset.add_sum_erase _ _ hj]
          exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hkj, hk_mem⟩)) _
        rw [← Finsupp.degree_apply, hdeg] at hsum_ge; omega
    obtain ⟨j, rfl⟩ := hex
    rw [Finset.sum_eq_single j]
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
    · intro k _ hkj
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_right (fun h ↦ hkj (by
          have := congrArg (fun f : Fin 11 →₀ ℕ ↦ f k) h; simp [hkj] at this)),
        mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · have hPm : P.coeff m = 0 := by
      by_contra hnz
      have hw := hP hnz
      apply hdeg
      simpa only [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Pi.one_apply,
        smul_eq_mul, mul_one] using hw
    rw [hPm]; symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      ite_eq_right (fun h ↦ hdeg (by subst h; simp)), mul_zero]

/-- Order-`r` extraction from `aeval (Ψ c) F = U * aeval (Ψ 0) F` with `constantCoeff U = C lam`. -/
theorem order_r_of_ser_eq {M : Fin 4 → Matrix (Fin 7) (Fin 11) K}
    {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (h1 : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (M c) i)
    {F : MvPolynomial (Fin 7) K} (hMA : IsMultiaffine F) {r : ℕ}
    (hmin : ∀ k < r, F.homogeneousComponent k = 0)
    {c : Fin 4} {U : Ser (Fin 11) K} {lam : K}
    (hU0 : PowerSeries.constantCoeff U = C lam)
    (heq : MvPolynomial.aeval (Ψ c) F = U * MvPolynomial.aeval (Ψ 0) F) :
    MvPolynomial.aeval (jacLin (M c)) (F.homogeneousComponent r) =
      C lam * MvPolynomial.aeval (jacLin (M 0)) (F.homogeneousComponent r) := by
  have hc := congrArg (PowerSeries.coeff r) heq
  rw [coeff_r_aeval_multiaffine (h0 c) hMA hmin, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a U * PowerSeries.coeff b (MvPolynomial.aeval (Ψ 0) F))] at hc
  have hsum_single : (∑ m ∈ Finset.range (r + 1),
      PowerSeries.coeff m U * PowerSeries.coeff (r - m) (MvPolynomial.aeval (Ψ 0) F)) =
      PowerSeries.coeff 0 U * PowerSeries.coeff r (MvPolynomial.aeval (Ψ 0) F) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m hm hm0
      have hmle : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [coeff_lt_aeval_multiaffine (h0 0) hMA hmin (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) hnot
  rw [hsum_single, PowerSeries.coeff_zero_eq_constantCoeff_apply, hU0,
    coeff_r_aeval_multiaffine (h0 0) hMA hmin] at hc
  simpa only [h1] using hc

/-- Order-`(r + 1)` extraction from `aeval (Ψ c) F = U * aeval (Ψ 0) F` when face `c` is unusable
(`constantCoeff U = 0` and `(coeff 1 U).IsHomogeneous 1`). -/
theorem order_r_succ_of_unusable_ser_eq {M : Fin 4 → Matrix (Fin 7) (Fin 11) K}
    {H : Fin 7 → Fin 7 → K} {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (h1 : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (M c) i)
    (h2 : ∀ c i, PowerSeries.coeff 2 (Ψ c i) = upperQuad H c i)
    {F : MvPolynomial (Fin 7) K} (hMA : IsMultiaffine F) {r : ℕ}
    (hmin : ∀ k < r, F.homogeneousComponent k = 0)
    {c : Fin 4} {U : Ser (Fin 11) K}
    (hU0 : PowerSeries.constantCoeff U = 0)
    (hU1 : (PowerSeries.coeff 1 U).IsHomogeneous 1)
    (heq : MvPolynomial.aeval (Ψ c) F = U * MvPolynomial.aeval (Ψ 0) F) :
    ∃ e : Fin 11 → K,
      MvPolynomial.aeval (jacLin (M c)) (F.homogeneousComponent (r + 1)) +
        ∑ k : Fin 3, MvPolynomial.aeval (jacLin (M c))
            (pderiv (Fin.natAdd 4 k) (F.homogeneousComponent r)) *
          lowerQuad H (upSolveFace c k) =
        linForm11 e * MvPolynomial.aeval (jacLin (M 0)) (F.homogeneousComponent r) := by
  obtain ⟨e, he⟩ := exists_linForm11_of_isHomogeneous_one hU1
  refine ⟨e, ?_⟩
  have hc := congrArg (PowerSeries.coeff (r + 1)) heq
  rw [coeff_r_succ_aeval_multiaffine (h0 c) hMA hmin, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a U * PowerSeries.coeff b (MvPolynomial.aeval (Ψ 0) F))] at hc
  have hsum_single : (∑ m ∈ Finset.range (r + 1 + 1),
      PowerSeries.coeff m U * PowerSeries.coeff (r + 1 - m) (MvPolynomial.aeval (Ψ 0) F)) =
      PowerSeries.coeff 1 U * PowerSeries.coeff r (MvPolynomial.aeval (Ψ 0) F) := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro m hm hm1
      have hmle : m ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      by_cases hm0 : m = 0
      · subst hm0; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hU0, zero_mul]
      · rw [coeff_lt_aeval_multiaffine (h0 0) hMA hmin (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hsum_single, he, coeff_r_aeval_multiaffine (h0 0) hMA hmin] at hc
  have hsum3 : (∑ i : Fin 7, MvPolynomial.aeval (fun j ↦ PowerSeries.coeff 1 (Ψ c j))
        (pderiv i (F.homogeneousComponent r)) * PowerSeries.coeff 2 (Ψ c i)) =
      ∑ k : Fin 3, MvPolynomial.aeval (jacLin (M c))
          (pderiv (Fin.natAdd 4 k) (F.homogeneousComponent r)) *
        lowerQuad H (upSolveFace c k) := by
    simp only [h1, h2, Fin.sum_univ_seven, Fin.sum_univ_three, upperQuad, mul_zero, zero_add]
    rfl
  rw [hsum3] at hc
  simpa only [h1] using hc

end SeriesExtraction

/-! ## Section 4. Case (a) Regular / Reciprocal-Polar Truncation & Extraction -/

section CaseADispatch

theorem constantCoeff_aeval_ser_of_eval_zero {Ψ : Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ i, PowerSeries.constantCoeff (Ψ i) = 0)
    {P : MvPolynomial (Fin 7) K} (hP0 : eval (0 : Fin 7 → K) P = 0) :
    PowerSeries.constantCoeff (MvPolynomial.aeval Ψ P) = 0 := by
  rw [constantCoeff_aeval_ser_eq h0 P, hP0, map_zero]

/-- If `A` has `eval 0 A = a0 ≠ 0`, `F` has `eval 0 F = 0`, and `A(Ψ c) = U * A(Ψ 0)`,
`F(Ψ c) = U * F(Ψ 0)`, then the cubic truncation `Q_poly = C a0⁻¹ * F * (1 + N + N^2)`
(with `N = 1 - C a0⁻¹ * A`) agrees between `Ψ c` and `Ψ 0` at every order `m ≤ 3`! -/
theorem caseA_trunc_ser_eq {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    {A F : MvPolynomial (Fin 7) K} (ha0 : eval (0 : Fin 7 → K) A ≠ 0) (hF0 : eval (0 : Fin 7 → K) F = 0)
    {c : Fin 4} {U : Ser (Fin 11) K}
    (hserA : MvPolynomial.aeval (Ψ c) A = U * MvPolynomial.aeval (Ψ 0) A)
    (hserF : MvPolynomial.aeval (Ψ c) F = U * MvPolynomial.aeval (Ψ 0) F) :
    let a0 := eval (0 : Fin 7 → K) A
    let N : MvPolynomial (Fin 7) K := 1 - C a0⁻¹ * A
    let Qp : MvPolynomial (Fin 7) K := C a0⁻¹ * F * (1 + N + N ^ 2)
    ∀ m ≤ 3, PowerSeries.coeff m (MvPolynomial.aeval (Ψ c) Qp) =
      PowerSeries.coeff m (MvPolynomial.aeval (Ψ 0) Qp) := by
  intro a0 N Qp
  have hN0 : eval (0 : Fin 7 → K) N = 0 := by
    simp only [N, map_sub, map_one, map_mul, eval_C]
    rw [inv_mul_cancel₀ ha0, sub_self]
  have hAQp : A * Qp = F * (1 - N ^ 3) := by
    have hA_eq : A = C a0 * (1 - N) := by
      dsimp only [N]
      rw [mul_sub, mul_one, mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0,
        map_one, one_mul]; ring
    calc A * Qp = C a0 * (1 - N) * (C a0⁻¹ * F * (1 + N + N ^ 2)) := by rw [← hA_eq]
      _ = (C a0 * C a0⁻¹) * F * ((1 - N) * (1 + N + N ^ 2)) := by ring
      _ = F * (1 - N ^ 3) := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul]; ring
  have hFN3 (e : Fin 4) (m : ℕ) (hm : m ≤ 3) :
      PowerSeries.coeff m (MvPolynomial.aeval (Ψ e) (F * N ^ 3)) = 0 := by
    rw [map_mul, map_pow, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q ↦ PowerSeries.coeff p (MvPolynomial.aeval (Ψ e) F) *
        PowerSeries.coeff q (MvPolynomial.aeval (Ψ e) N ^ 3))]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hj0 : j = 0
    · subst hj0
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_aeval_ser_of_eval_zero (h0 e) hF0, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt (constantCoeff_aeval_ser_of_eval_zero (h0 e) hN0) 3 (m - j) (by omega), mul_zero]
  set Sc := MvPolynomial.aeval (Ψ c) A
  set S0 := MvPolynomial.aeval (Ψ 0) A
  set Dc := MvPolynomial.aeval (Ψ c) Qp - MvPolynomial.aeval (Ψ 0) Qp
  have hSc0 : PowerSeries.constantCoeff Sc = C a0 := constantCoeff_aeval_ser_eq (h0 c) A
  have hS00 : PowerSeries.constantCoeff S0 = C a0 := constantCoeff_aeval_ser_eq (h0 0) A
  have hprod_eq : (S0 * Sc) * Dc =
      Sc * MvPolynomial.aeval (Ψ 0) (F * N ^ 3) - S0 * MvPolynomial.aeval (Ψ c) (F * N ^ 3) := by
    have h1 : Sc * MvPolynomial.aeval (Ψ c) Qp =
        MvPolynomial.aeval (Ψ c) F - MvPolynomial.aeval (Ψ c) (F * N ^ 3) := by
      have h := congrArg (MvPolynomial.aeval (Ψ c)) hAQp
      rw [map_mul, mul_sub, mul_one, map_sub] at h; exact h
    have h2 : S0 * MvPolynomial.aeval (Ψ 0) Qp =
        MvPolynomial.aeval (Ψ 0) F - MvPolynomial.aeval (Ψ 0) (F * N ^ 3) := by
      have h := congrArg (MvPolynomial.aeval (Ψ 0)) hAQp
      rw [map_mul, mul_sub, mul_one, map_sub] at h; exact h
    have hcross : S0 * MvPolynomial.aeval (Ψ c) F = Sc * MvPolynomial.aeval (Ψ 0) F := by
      rw [hserA, hserF]; ring
    dsimp only [Dc]
    linear_combination S0 * h1 - Sc * h2 + hcross
  have hprod_coeff (m : ℕ) (hm : m ≤ 3) : PowerSeries.coeff m ((S0 * Sc) * Dc) = 0 := by
    rw [hprod_eq, map_sub]
    have hzero_mul (S : Ser (Fin 11) K) (e : Fin 4) :
        PowerSeries.coeff m (S * MvPolynomial.aeval (Ψ e) (F * N ^ 3)) = 0 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p q ↦ PowerSeries.coeff p S * PowerSeries.coeff q (MvPolynomial.aeval (Ψ e) (F * N ^ 3)))]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hFN3 e (m - j) (by omega), mul_zero]
    rw [hzero_mul Sc 0, hzero_mul S0 c, sub_self]
  have hDc0 : ∀ m ≤ 3, PowerSeries.coeff m Dc = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hcm := hprod_coeff m hm
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p q ↦ PowerSeries.coeff p (S0 * Sc) * PowerSeries.coeff q Dc)] at hcm
      rw [Finset.sum_eq_single 0] at hcm
      · rw [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hS00, hSc0,
          ← map_mul] at hcm
        exact (mul_eq_zero.mp hcm).resolve_left (C_ne_zero.mpr (mul_ne_zero ha0 ha0))
      · intro j hj hj0
        have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ih (m - j) (by omega) (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) hnot
  intro m hm
  have := hDc0 m hm
  rw [map_sub] at this
  exact sub_eq_zero.mp this

/-- Extracting `R₂` and `R₃` from `Qp = C a0⁻¹ * F * (1 + N + N^2)` when `F₁ = C c₁ * X 4` (`c₁ ≠ 0`). -/
theorem caseA_extract_R2_R3 {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    {A F : MvPolynomial (Fin 7) K}
    (ha0 : eval (0 : Fin 7 → K) A ≠ 0) (hF0 : eval (0 : Fin 7 → K) F = 0)
    {c1 : K} (hc1 : c1 ≠ 0) (hF1 : F.homogeneousComponent 1 = C c1 * X 4)
    (S_vars : Finset (Fin 7))
    (hvarsA : ∀ i ∈ A.vars, i ∈ S_vars) (hvarsF : ∀ i ∈ F.vars, i ∈ S_vars) :
    let a0 := eval (0 : Fin 7 → K) A
    let N : MvPolynomial (Fin 7) K := 1 - C a0⁻¹ * A
    let Qp : MvPolynomial (Fin 7) K := C a0⁻¹ * F * (1 + N + N ^ 2)
    let P_trunc : MvPolynomial (Fin 7) K := C (a0 / c1) * Qp
    let R₂ := P_trunc.homogeneousComponent 2
    let R₃ := P_trunc.homogeneousComponent 3
    R₂.IsHomogeneous 2 ∧ R₃.IsHomogeneous 3 ∧ R₂.vars ⊆ S_vars ∧
    ∀ c : Fin 4, ∀ m ≤ 3,
      PowerSeries.coeff m (MvPolynomial.aeval (Ψ c) (X 4 + R₂ + R₃)) =
        C (a0 / c1) * PowerSeries.coeff m (MvPolynomial.aeval (Ψ c) Qp) := by
  intro a0 N Qp P_trunc R₂ R₃
  have hQp_vars : ∀ i ∈ Qp.vars, i ∈ S_vars := fun i hi ↦ by
    have hN_vars : ∀ j ∈ N.vars, j ∈ S_vars := fun j hj ↦ by
      have hsub : N.vars ⊆ (1 : MvPolynomial (Fin 7) K).vars ∪ (C a0⁻¹ * A).vars :=
        MvPolynomial.vars_sub_subset _
      rcases Finset.mem_union.mp (hsub hj) with h1 | h2
      · rw [MvPolynomial.vars_one] at h1; exact absurd h1 (Finset.notMem_empty j)
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul (C a0⁻¹) A h2) with hC | hA
        · rw [MvPolynomial.vars_C] at hC; exact absurd hC (Finset.notMem_empty j)
        · exact hvarsA j hA
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul (C a0⁻¹ * F) (1 + N + N ^ 2) hi) with hL | hR
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul (C a0⁻¹) F hL) with hC | hF
      · rw [MvPolynomial.vars_C] at hC; exact absurd hC (Finset.notMem_empty i)
      · exact hvarsF i hF
    · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset (1 + N) (N ^ 2) hR) with h12 | hN2
      · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset 1 N h12) with h1 | hN
        · rw [MvPolynomial.vars_one] at h1; exact absurd h1 (Finset.notMem_empty i)
        · exact hN_vars i hN
      · exact hN_vars i (MvPolynomial.vars_pow N 2 hN2)
  have hR2_sub : R₂.vars ⊆ S_vars := fun i hi ↦ by
    obtain ⟨m, hm_supp, hm_i⟩ := (mem_vars_iff_mem_support i).mp hi
    have hnz := MvPolynomial.mem_support_iff.mp hm_supp
    rw [show R₂ = P_trunc.homogeneousComponent 2 from rfl, MvPolynomial.coeff_homogeneousComponent] at hnz
    split_ifs at hnz with hdeg
    · rw [show P_trunc = C (a0 / c1) * Qp from rfl, MvPolynomial.coeff_C_mul] at hnz
      exact hQp_vars i ((mem_vars_iff_mem_support i).mpr ⟨m, MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz), hm_i⟩)
    · exact absurd rfl hnz
  have hN0 : eval (0 : Fin 7 → K) N = 0 := by
    simp only [N, map_sub, map_one, map_mul, eval_C]; rw [inv_mul_cancel₀ ha0, sub_self]
  have hPt0 : P_trunc.homogeneousComponent 0 = 0 :=
    homogeneousComponent_zero_of_eval_zero_loc (by
      simp only [P_trunc, Qp, map_mul, eval_C, hF0, mul_zero, zero_mul])
  have hPt1 : P_trunc.homogeneousComponent 1 = X 4 := by
    have hsplit : P_trunc = C c1⁻¹ * F + C c1⁻¹ * (F * (N + N ^ 2)) := by
      dsimp only [P_trunc, Qp]
      have hcc : C (a0 / c1) * C a0⁻¹ = (C c1⁻¹ : MvPolynomial (Fin 7) K) := by
        rw [← map_mul]; congr 1
        rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ ha0, one_mul]
      calc C (a0 / c1) * (C a0⁻¹ * F * (1 + N + N ^ 2))
          = (C (a0 / c1) * C a0⁻¹) * F * (1 + (N + N ^ 2)) := by ring
        _ = C c1⁻¹ * F + C c1⁻¹ * (F * (N + N ^ 2)) := by rw [hcc]; ring
    have hFN_comp1 : (F * (N + N ^ 2)).homogeneousComponent 1 = 0 := by
      ext m; rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hdeg
      · rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun pq hpq ↦ ?_
        rcases pq with ⟨p1, p2⟩
        have hadd : p1 + p2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
        have hd_sum : p1.degree + p2.degree = 1 := by
          rw [← hdeg, ← hadd, map_add]
        by_cases h1 : p1.degree = 0
        · have hpq1 : p1 = 0 := by
            ext j; simp only [Finsupp.zero_apply]
            have hle : p1 j ≤ ∑ i ∈ p1.support, p1 i := by
              by_cases hj : j ∈ p1.support
              · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
              · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
            rw [Finsupp.degree_apply] at h1; omega
          subst hpq1
          rw [coeff_zero_of_eval_zero_loc hF0, zero_mul]
        · have h2 : p2.degree = 0 := by omega
          have hpq2 : p2 = 0 := by
            ext j; simp only [Finsupp.zero_apply]
            have hle : p2 j ≤ ∑ i ∈ p2.support, p2 i := by
              by_cases hj : j ∈ p2.support
              · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
              · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
            rw [Finsupp.degree_apply] at h2; omega
          subst hpq2
          rw [coeff_zero_of_eval_zero_loc (by simp only [map_add, map_pow, hN0]; ring), mul_zero]
      · rfl
    have hadd_comp : P_trunc.homogeneousComponent 1 =
        C c1⁻¹ * F.homogeneousComponent 1 + C c1⁻¹ * (F * (N + N ^ 2)).homogeneousComponent 1 := by
      ext m; rw [hsplit]
      simp only [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, MvPolynomial.coeff_C_mul]
      split_ifs <;> simp
    rw [hadd_comp, hF1, hFN_comp1, mul_zero, add_zero, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc1, map_one, one_mul]
  refine ⟨MvPolynomial.homogeneousComponent_isHomogeneous 2 P_trunc,
    MvPolynomial.homogeneousComponent_isHomogeneous 3 P_trunc, hR2_sub, ?_⟩
  intro c m hm
  have hPt_sum : P_trunc = X 4 + R₂ + R₃ +
      ∑ k ∈ (Finset.range (P_trunc.totalDegree + 1)).filter (fun k ↦ 4 ≤ k), P_trunc.homogeneousComponent k := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P_trunc]
    have hsplit : ∀ k ∈ Finset.range (P_trunc.totalDegree + 1),
        P_trunc.homogeneousComponent k =
        (if k = 0 then P_trunc.homogeneousComponent 0 else 0) +
        (if k = 1 then P_trunc.homogeneousComponent 1 else 0) +
        (if k = 2 then R₂ else 0) +
        (if k = 3 then R₃ else 0) +
        (if 4 ≤ k then P_trunc.homogeneousComponent k else 0) := fun k _ ↦ by
      by_cases h0' : k = 0
      · subst h0'; simp
      · by_cases h1' : k = 1
        · subst h1'; simp
        · by_cases h2' : k = 2
          · subst h2'; simp [R₂]
          · by_cases h3' : k = 3
            · subst h3'; simp [R₃]
            · have hge : 4 ≤ k := by omega
              simp [h0', h1', h2', h3', hge]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_filter]
    have hgt_tot (n : ℕ) (hn : P_trunc.totalDegree < n) : P_trunc.homogeneousComponent n = 0 := by
      ext d; rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hd
      · by_contra hnz
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hnz)
        dsimp only [Finsupp.sum] at hle
        rw [Finsupp.degree_apply] at hd; omega
      · rfl
    have hsum_ite (n : ℕ) : (∑ k ∈ Finset.range (P_trunc.totalDegree + 1),
        if k = n then P_trunc.homogeneousComponent n else 0) = P_trunc.homogeneousComponent n := by
      by_cases hn : n < P_trunc.totalDegree + 1
      · simp [hn]
      · rw [hgt_tot n (by omega), Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl]
    rw [hsum_ite 0, hsum_ite 1, hsum_ite 2, hsum_ite 3, hPt0, hPt1, zero_add]
  have hPt_ser : PowerSeries.coeff m (MvPolynomial.aeval (Ψ c) P_trunc) =
      C (a0 / c1) * PowerSeries.coeff m (MvPolynomial.aeval (Ψ c) Qp) := by
    dsimp only [P_trunc]
    rw [map_mul, aeval_C, IsScalarTower.algebraMap_apply K (D0Ring K) (Ser (Fin 11) K),
      PowerSeries.algebraMap_eq, MvPolynomial.algebraMap_eq, PowerSeries.coeff_C_mul]
  rw [← hPt_ser]
  conv_rhs => rw [hPt_sum, map_add, map_add, map_sum, map_sum]
  have htail0 : ∑ k ∈ (Finset.range (P_trunc.totalDegree + 1)).filter (fun k ↦ 4 ≤ k),
      PowerSeries.coeff m (MvPolynomial.aeval (Ψ c) (P_trunc.homogeneousComponent k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk4 : 4 ≤ k := (Finset.mem_filter.mp hk).2
    exact coeff_hom_lt_aeval_ser_loc (h0 c) (MvPolynomial.homogeneousComponent_isHomogeneous k P_trunc) (by omega)
  rw [htail0, add_zero]

end CaseADispatch

/-! ## Section 5. Modular Case (a) and Case (b) Local Engines + Master Dichotomy -/

section MasterDichotomy

/-- **Case (a) Local Engine (`eval 0 P ≠ 0`):** handles ALL non-dead and dead-face configurations
on both `core` (`q = 0`) and `w02` (`q = 1`) via `theorem3_reg_kills_hess`. -/
private theorem local_caseA_kills_hess [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    {q : K} (hq : q = 0 ∨ q = 1)
    {H : Fin 7 → Fin 7 → K} (hSymH : ∀ i j, H i j = H j i)
    (hInactive : ∀ i ∈ ({0, 1, 3, 5, 6} : Finset (Fin 7)), H i i = 0)
    (hH_col_dead : ∀ k : Fin 7, rename s1Collapse4 (wronskianSub Q (fam0Free k)) = 0 → ∀ i : Fin 7, H i k = 0)
    {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (hJac_q : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (stratumJac 0 q c) i)
    (h2 : ∀ c i, PowerSeries.coeff 2 (Ψ c i) = upperQuad H c i)
    (h3_shared : ∀ c d : Fin 4, c ≠ 0 → d ≠ 0 → PowerSeries.coeff 3 (Ψ c 4) = PowerSeries.coeff 3 (Ψ d 4))
    (hW0 : d0Wronskian7 Q x 0 ≠ 0) (hW4 : d0Wronskian7 Q x 4 ≠ 0)
    (hSlot1 : rename s1Collapse4 (wronskianSub Q (fam0Free 1)) = 0 ∨ d0Wronskian7 Q x 1 ≠ 0)
    (hSlot2 : rename s1Collapse4 (wronskianSub Q (fam0Free 2)) = 0 ∨ d0Wronskian7 Q x 2 ≠ 0)
    (hSlot5 : rename s1Collapse4 (wronskianSub Q (fam0Free 5)) = 0 ∨ d0Wronskian7 Q x 5 ≠ 0)
    (hSlot6 : rename s1Collapse4 (wronskianSub Q (fam0Free 6)) = 0 ∨ d0Wronskian7 Q x 6 ≠ 0)
    (h56_dead : ¬ (rename s1Collapse4 (wronskianSub Q (fam0Free 5)) = 0 ∧
                   rename s1Collapse4 (wronskianSub Q (fam0Free 6)) = 0))
    (hq1_w02 : q = 1 → d0Wronskian7 Q x 2 ≠ 0)
    {d P R : MvPolynomial (Fin 7) K} (hd_ne : d ≠ 0)
    (hMA_P : IsMultiaffine P) (hMA_R : IsMultiaffine R)
    (hP0 : eval (0 : Fin 7 → K) P ≠ 0)
    (hIndPR : ∀ c₁ c₂ : K, (c₁ ≠ 0 ∨ c₂ ≠ 0) → C c₁ * P + C c₂ * R ≠ 0)
    (hserPR : ∀ c : Fin 4, aeval (d0UpCoord Q x c) d ≠ 0 →
      ∃ U : Ser (Fin 11) K, MvPolynomial.aeval (Ψ c) P = U * MvPolynomial.aeval (Ψ 0) P ∧
        MvPolynomial.aeval (Ψ c) R = U * MvPolynomial.aeval (Ψ 0) R)
    (hnot_dead : ∀ k : Fin 7, rename s1Collapse4 (wronskianSub Q (fam0Free k)) = 0 → k ∉ P.vars ∧ k ∉ R.vars)
    (hnot_d : ∀ k : Fin 7, k ∈ d.vars → k ∉ P.vars ∧ k ∉ R.vars) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have hd_s0 : ∀ m : Fin 4, d0RatDeriv Q x m 0 ≠ 0 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW0
  have hd_l1 : ∀ m : Fin 4, d0RatDeriv Q x m 4 ≠ 0 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW4
  let p0 : K := eval (0 : Fin 7 → K) P
  let F : MvPolynomial (Fin 7) K := R - C (eval (0 : Fin 7 → K) R / p0) * P
  have hF0 : eval (0 : Fin 7 → K) F = 0 := by
    simp only [F, p0, map_sub, map_mul, eval_C]; field_simp [hP0]; ring
  have hF_ne : F ≠ 0 := by
    intro hz; apply hIndPR (-(eval (0 : Fin 7 → K) R / p0)) 1 (Or.inr one_ne_zero)
    rw [map_neg, map_one, one_mul]; linear_combination hz
  have hMA_F : IsMultiaffine F := fun i ↦ by
    refine (MvPolynomial.degreeOf_sub_le i _ _).trans (max_le (hMA_R i) ?_)
    exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hMA_P i)
  have hF_not_var (k : Fin 7) (hk : k ∉ P.vars ∧ k ∉ R.vars) : k ∉ F.vars := by
    intro hm
    have hsub : F.vars ⊆ R.vars ∪ (C (eval (0 : Fin 7 → K) R / p0) * P).vars :=
      MvPolynomial.vars_sub_subset _
    rcases Finset.mem_union.mp (hsub hm) with hR' | hCP
    · exact hk.2 hR'
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul (C (eval (0 : Fin 7 → K) R / p0)) P hCP) with hC' | hP'
      · rw [MvPolynomial.vars_C] at hC'; exact absurd hC' (Finset.notMem_empty k)
      · exact hk.1 hP'
  have hserF (c : Fin 4) (hnd : aeval (d0UpCoord Q x c) d ≠ 0) :
      ∃ U : Ser (Fin 11) K, MvPolynomial.aeval (Ψ c) P = U * MvPolynomial.aeval (Ψ 0) P ∧
        MvPolynomial.aeval (Ψ c) F = U * MvPolynomial.aeval (Ψ 0) F := by
    obtain ⟨U, hUP, hUR⟩ := hserPR c hnd
    refine ⟨U, hUP, ?_⟩
    simp only [F, map_sub, map_mul, aeval_C, hUP, hUR]; ring
  obtain ⟨rF, hrF_pos, hrF_min, hrF_ne⟩ := exists_min_deg_multiaffine hMA_F hF0 hF_ne
  let Fr := F.homogeneousComponent rF
  have hMA_Fr : IsMultiaffine Fr := isMultiaffine_homogeneousComponent_loc hMA_F rF
  have hHom_Fr : Fr.IsHomogeneous rF := MvPolynomial.homogeneousComponent_isHomogeneous rF F
  have hFr_not_var (k : Fin 7) (hk : k ∉ P.vars ∧ k ∉ R.vars) : k ∉ Fr.vars := by
    intro hm
    obtain ⟨m, hm_s, hm_k⟩ := (mem_vars_iff_mem_support k).mp hm
    have hnz := MvPolynomial.mem_support_iff.mp hm_s
    rw [show Fr = F.homogeneousComponent rF from rfl, MvPolynomial.coeff_homogeneousComponent] at hnz
    split_ifs at hnz with hdeg
    · exact hF_not_var k hk ((mem_vars_iff_mem_support k).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hnz, hm_k⟩)
    · exact hnz rfl
  have hFr_eq (c : Fin 4) (hnd : aeval (d0UpCoord Q x c) d ≠ 0) :
      MvPolynomial.aeval (jacLin (stratumJac 0 q c)) Fr =
        MvPolynomial.aeval (jacLin (stratumJac 0 q 0)) Fr := by
    obtain ⟨U, hUP, hUF⟩ := hserF c hnd
    have hU0 : PowerSeries.constantCoeff U = 1 := by
      have hc0 := congrArg PowerSeries.constantCoeff hUP
      rw [map_mul, constantCoeff_aeval_ser_eq (h0 c) P, constantCoeff_aeval_ser_eq (h0 0) P] at hc0
      apply mul_right_cancel₀ (C_ne_zero.mpr hP0)
      rw [one_mul]; exact hc0.symm
    have h := order_r_of_ser_eq h0 hJac_q hMA_F hrF_min (lam := 1) (by rw [hU0, map_one]) hUF
    simpa only [map_one, one_mul] using h
  have hbuild_R23 (hFr_X4 : ∀ i : Fin 7, i ∈ Fr.vars → i = 4) (S_vars : Finset (Fin 7))
      (hS_sub : ∀ i : Fin 7, i ∉ S_vars → (i ∉ P.vars ∧ i ∉ R.vars)) :
      ∃ R₂ R₃ : MvPolynomial (Fin 7) K,
        R₂.IsHomogeneous 2 ∧ R₃.IsHomogeneous 3 ∧ R₂.vars ⊆ S_vars ∧
        ∀ c : Fin 4, aeval (d0UpCoord Q x c) d ≠ 0 →
          ∀ m ≤ 3, PowerSeries.coeff m (MvPolynomial.aeval (Ψ c) (X 4 + R₂ + R₃)) =
            PowerSeries.coeff m (MvPolynomial.aeval (Ψ 0) (X 4 + R₂ + R₃)) := by
    obtain ⟨hrF1, c1, hc1_ne, hF1_eq⟩ := leading_form_in_X4_eq hMA_Fr hHom_Fr hrF_pos hrF_ne hFr_X4
    have hF1 : F.homogeneousComponent 1 = C c1 * X 4 := hrF1 ▸ hF1_eq
    have hvarsP_S : ∀ i ∈ P.vars, i ∈ S_vars := fun i hi ↦ by
      by_contra hnotS; exact (hS_sub i hnotS).1 hi
    have hvarsF_S : ∀ i ∈ F.vars, i ∈ S_vars := fun i hi ↦ by
      by_contra hnotS; exact hF_not_var i (hS_sub i hnotS) hi
    obtain ⟨hR2, hR3, hR2_sub, hcoeff_eq⟩ :=
      caseA_extract_R2_R3 h0 hP0 hF0 hc1_ne hF1 S_vars hvarsP_S hvarsF_S
    refine ⟨_, _, hR2, hR3, hR2_sub, fun c hnd m hm ↦ ?_⟩
    obtain ⟨U, hUP, hUF⟩ := hserF c hnd
    rw [hcoeff_eq c m hm, hcoeff_eq 0 m hm, caseA_trunc_ser_eq h0 hP0 hF0 hUP hUF m hm]
  by_cases hnd4 : aeval (d0UpCoord Q x 3) d ≠ 0
  · have hFr_X4 : ∀ i : Fin 7, i ∈ Fr.vars → i = 4 :=
      vars_subset_of_p0_face4_smul q one_ne_zero (by rw [map_one, one_mul]; exact hFr_eq 3 hnd4)
    by_cases hnd3 : aeval (d0UpCoord Q x 2) d ≠ 0
    · obtain ⟨R₂, R₃, hR2, hR3, _, hmatch⟩ :=
        hbuild_R23 hFr_X4 Finset.univ (fun i hi ↦ absurd (Finset.mem_univ i) hi)
      rcases hq with rfl | rfl
      · by_cases hnd2 : aeval (d0UpCoord Q x 1) d ≠ 0
        · refine theorem3_reg_kills_hess (Or.inl rfl) hSymH hInactive h0 hJac_q h2 h3_shared hR2 hR3 ?_
          right; left
          refine ⟨rfl, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl | rfl
            · exact hmatch 1 hnd2 2 (by omega)
            · exact hmatch 2 hnd3 2 (by omega)
            · exact hmatch 3 hnd4 2 (by omega)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl
            · rw [hmatch 2 hnd3 3 (by omega), hmatch 1 hnd2 3 (by omega)]
            · rw [hmatch 3 hnd4 3 (by omega), hmatch 1 hnd2 3 (by omega)]
        · push Not at hnd2
          have hl2_dead : rename s1Collapse4 (wronskianSub Q (fam0Free 5)) = 0 := by
            rcases hSlot5 with hd5 | ha5
            · exact hd5
            · exact absurd hnd2 (d0_face23_nondead_of_l2 hMA hA hW0 ha5 hd_ne).1
          have hH45_56 : H 4 5 + H 5 6 = 0 := by
            rw [hH_col_dead 5 hl2_dead 4, hSymH 5 6, hH_col_dead 5 hl2_dead 6, add_zero]
          refine theorem3_reg_kills_hess (Or.inl rfl) hSymH hInactive h0 hJac_q h2 h3_shared hR2 hR3 ?_
          right; right; left
          refine ⟨rfl, hH45_56, fun c hc ↦ ?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact hmatch 2 hnd3 2 (by omega)
            · exact hmatch 3 hnd4 2 (by omega)
          · rw [hmatch 3 hnd4 3 (by omega), hmatch 2 hnd3 3 (by omega)]
      · refine theorem3_reg_kills_hess (Or.inr rfl) hSymH hInactive h0 hJac_q h2 h3_shared hR2 hR3 ?_
        left
        refine ⟨rfl, fun c hc ↦ ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact hmatch 2 hnd3 2 (by omega)
          · exact hmatch 3 hnd4 2 (by omega)
        · rw [hmatch 3 hnd4 3 (by omega), hmatch 2 hnd3 3 (by omega)]
    · push Not at hnd3
      have hl2_dead : rename s1Collapse4 (wronskianSub Q (fam0Free 5)) = 0 := by
        rcases hSlot5 with hd5 | ha5
        · exact hd5
        · exact absurd hnd3 (d0_face23_nondead_of_l2 hMA hA hW0 ha5 hd_ne).2
      have hW6 : d0Wronskian7 Q x 6 ≠ 0 := by
        rcases hSlot6 with hd6 | ha6
        · exact absurd ⟨hl2_dead, hd6⟩ h56_dead
        · exact ha6
      have h4_in_d : (4 : Fin 7) ∈ d.vars := by
        refine mem_vars_of_dead_face_rat_del_minor hMA hA 2 4 ![3, 6, 8, 10, 0, 5] ?_ hd_ne hnd3
        rw [df3_minor_del_l1]
        exact mul_ne_zero (hd_s0 1) (d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW6 3)
      exact absurd (eq_zero_of_hom_empty_vars hMA_Fr hHom_Fr hrF_pos
        (fun i hi ↦ hFr_not_var 4 (hnot_d 4 h4_in_d) (hFr_X4 i hi ▸ hi))) hrF_ne
  · push Not at hnd4
    have hl3_dead : rename s1Collapse4 (wronskianSub Q (fam0Free 6)) = 0 := by
      rcases hSlot6 with hd6 | ha6
      · exact hd6
      · exact absurd hnd4 (d0_face4_nondead_of_l3 hMA hA hW0 ha6 hd_ne)
    have hH_col6 : ∀ i : Fin 7, H i 6 = 0 := hH_col_dead 6 hl3_dead
    have h6_not_PR := hnot_dead 6 hl3_dead
    have hW5 : d0Wronskian7 Q x 5 ≠ 0 := by
      rcases hSlot5 with hd5 | ha5
      · exact absurd ⟨hd5, hl3_dead⟩ h56_dead
      · exact ha5
    have hnd23 := d0_face23_nondead_of_l2 hMA hA hW0 hW5 hd_ne
    have hFr_46 : ∀ i : Fin 7, i ∈ Fr.vars → i = 4 ∨ i = 6 :=
      vars_subset_of_p0_face3_smul q one_ne_zero (by rw [map_one, one_mul]; exact hFr_eq 2 hnd23.2)
    have hFr_X4 : ∀ i : Fin 7, i ∈ Fr.vars → i = 4 := fun i hi ↦
      (hFr_46 i hi).resolve_right (fun h6 ↦ hFr_not_var 6 h6_not_PR (h6 ▸ hi))
    rcases hSlot1 with hd1 | hW1
    · rcases hSlot2 with hd2 | hW2
      · have hq0 : q = 0 := hq.resolve_right (fun hq1 ↦
          hq1_w02 hq1 (d0Wronskian7_eq_zero_of_global_dead 2 hd2 x))
        subst hq0
        obtain ⟨R₂, R₃, hR2, hR3, hR2_sub, hmatch⟩ := hbuild_R23 hFr_X4 {0, 3, 4, 5} (fun i hi ↦ by
          fin_cases i
          · exact absurd (by decide) hi
          · exact hnot_dead 1 hd1
          · exact hnot_dead 2 hd2
          · exact absurd (by decide) hi
          · exact absurd (by decide) hi
          · exact absurd (by decide) hi
          · exact h6_not_PR)
        refine theorem3_reg_kills_hess (Or.inl rfl) hSymH hInactive h0 hJac_q h2 h3_shared hR2 hR3 ?_
        right; right; right; right
        exact ⟨rfl, hH_col6, hR2_sub, hmatch 2 hnd23.2 2 (by omega),
          by rw [hmatch 2 hnd23.2 3 (by omega), hmatch 1 hnd23.1 3 (by omega)]⟩
      · have h4_in_d : (4 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 3 4 ![4, 7, 9, 10, 0, 2] ?_ hd_ne hnd4
          rw [df4a_minor_del_l1]
          exact mul_ne_zero (hd_s0 1) (d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW2 2)
        exact absurd (eq_zero_of_hom_empty_vars hMA_Fr hHom_Fr hrF_pos
          (fun i hi ↦ hFr_not_var 4 (hnot_d 4 h4_in_d) (hFr_X4 i hi ▸ hi))) hrF_ne
    · rcases hSlot2 with hd2 | hW2
      · have hq0 : q = 0 := hq.resolve_right (fun hq1 ↦
          hq1_w02 hq1 (d0Wronskian7_eq_zero_of_global_dead 2 hd2 x))
        subst hq0
        have hrel_b : d0RatDeriv Q x 2 1 * d0RatDeriv Q x 1 0 =
            d0RatDeriv Q x 1 1 * d0RatDeriv Q x 2 0 := by
          have hdet0 : ((genericJac (d0RatDeriv Q x) 3).submatrix id ![4, 7, 9, 10, 0, 1, 2]).det = 0 := by
            by_contra hne
            exact d0_face_nondead_of_rat_minor hMA hA 3 ![4, 7, 9, 10, 0, 1, 2] hne hd_ne hnd4
          rw [df4c_7x7_minor0, d0RatDeriv_eq_zero_of_wronskian_eq_zero
            (d0Wronskian7_eq_zero_of_global_dead 2 hd2 x) 2, mul_zero, zero_add] at hdet0
          have hfac : d0RatDeriv Q x 0 1 * (d0RatDeriv Q x 1 0 * d0RatDeriv Q x 2 1 -
              d0RatDeriv Q x 1 1 * d0RatDeriv Q x 2 0) = 0 := by linear_combination hdet0
          have hdiff := (mul_eq_zero.mp hfac).resolve_left
            (d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW1 0)
          linear_combination hdiff
        have hd_w01 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW1
        have h3_in_d : (3 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 3 3 ![4, 7, 9, 0, 1, 10] ?_ hd_ne hnd4
          intro hz
          have hmul := df4b_minor_del_w03 (d0RatDeriv Q x) hrel_b
          rw [hz, mul_zero] at hmul
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (hd_s0 0) (hd_l1 1)) (hd_w01 1)) (hd_s0 2)) hmul.symm
        have h5_in_d : (5 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 3 5 ![4, 7, 9, 10, 0, 1] ?_ hd_ne hnd4
          intro hz
          have hmul := df4b_minor_del_l2 (d0RatDeriv Q x) hrel_b
          rw [hz, mul_zero] at hmul
          exact mul_ne_zero (mul_ne_zero (hd_s0 0) (hd_w01 1)) (hd_s0 2) hmul.symm
        obtain ⟨R₂, R₃, hR2, hR3, hR2_sub, hmatch⟩ := hbuild_R23 hFr_X4 {0, 1, 4} (fun i hi ↦ by
          fin_cases i
          · exact absurd (by decide) hi
          · exact absurd (by decide) hi
          · exact hnot_dead 2 hd2
          · exact hnot_d 3 h3_in_d
          · exact absurd (by decide) hi
          · exact hnot_d 5 h5_in_d
          · exact h6_not_PR)
        refine theorem3_reg_kills_hess (Or.inl rfl) hSymH hInactive h0 hJac_q h2 h3_shared hR2 hR3 ?_
        right; right; right; left
        exact ⟨rfl, hH_col6, hR2_sub, hmatch 1 hnd23.1 2 (by omega)⟩
      · have hm0 : d0RatDeriv Q x 0 0 * d0RatDeriv Q x 1 1 * d0RatDeriv Q x 2 2 +
            d0RatDeriv Q x 0 1 * d0RatDeriv Q x 1 0 * d0RatDeriv Q x 2 1 -
            d0RatDeriv Q x 0 1 * d0RatDeriv Q x 1 1 * d0RatDeriv Q x 2 0 = 0 := by
          have hdet0 : ((genericJac (d0RatDeriv Q x) 3).submatrix id ![4, 7, 9, 10, 0, 1, 2]).det = 0 := by
            by_contra hne
            exact d0_face_nondead_of_rat_minor hMA hA 3 ![4, 7, 9, 10, 0, 1, 2] hne hd_ne hnd4
          rwa [df4c_7x7_minor0] at hdet0
        have hm1 : -d0RatDeriv Q x 0 0 * d0RatDeriv Q x 1 2 * d0RatDeriv Q x 2 1 +
            d0RatDeriv Q x 0 2 * d0RatDeriv Q x 1 0 * d0RatDeriv Q x 2 1 -
            d0RatDeriv Q x 0 2 * d0RatDeriv Q x 1 1 * d0RatDeriv Q x 2 0 = 0 := by
          have hdet0 : ((genericJac (d0RatDeriv Q x) 3).submatrix id ![4, 7, 9, 10, 0, 1, 3]).det = 0 := by
            by_contra hne
            exact d0_face_nondead_of_rat_minor hMA hA 3 ![4, 7, 9, 10, 0, 1, 3] hne hd_ne hnd4
          rwa [df4c_7x7_minor1] at hdet0
        have hd_w01 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW1
        have hd_w02 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW2
        obtain ⟨_, _, E, t, _, _, hE_ne, ht_ne, _, _, _, hd11, _, hd21, _⟩ :=
          df4c_rank_defect_chart (f := d0RatDeriv Q x 1 2) (hd_s0 0) (hd_w01 0) (hd_w02 0) (hd_s0 1) (hd_w01 1)
            (hd_s0 2) (hd_w01 2) (hd_w02 2) hm0 (by linear_combination hm1)
        have h4_in_d : (4 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 3 4 ![4, 7, 9, 10, 0, 1] ?_ hd_ne hnd4
          rw [df4c_minor_del_l1 (d0RatDeriv Q x) E t hd11 hd21]
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (hd_s0 1) (hd_s0 2)) hE_ne) ht_ne)
        exact absurd (eq_zero_of_hom_empty_vars hMA_Fr hHom_Fr hrF_pos
          (fun i hi ↦ hFr_not_var 4 (hnot_d 4 h4_in_d) (hFr_X4 i hi ▸ hi))) hrF_ne

/-- **Case (b) Local Engine (`eval 0 A' = 0 ∧ eval 0 B' = 0`):** handles ALL dead-face, usable-face,
and all-unusable configurations on both `core` (`q = 0`) and `w02` (`q = 1`) via
`theorem4_w02_caseB_kills_hess`, `core_df4_3d_kills_H45`, `core_usable_face2_kills_hess`, and
`theorem5_core_caseB_pencil_kills_hess`. -/
private theorem local_caseB_kills_hess [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    {q : K} (hq : q = 0 ∨ q = 1)
    {H : Fin 7 → Fin 7 → K} (hSymH : ∀ i j, H i j = H j i)
    (hInactive : ∀ i ∈ ({0, 1, 3, 5, 6} : Finset (Fin 7)), H i i = 0)
    (hH_col_dead : ∀ k : Fin 7, rename s1Collapse4 (wronskianSub Q (fam0Free k)) = 0 → ∀ i : Fin 7, H i k = 0)
    {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (hJac_q : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (stratumJac 0 q c) i)
    (h2 : ∀ c i, PowerSeries.coeff 2 (Ψ c i) = upperQuad H c i)
    (h3_dir : ∀ c (i : Fin 4), PowerSeries.coeff 3 (Ψ c (Fin.castAdd 3 i)) = 0)
    (hW0 : d0Wronskian7 Q x 0 ≠ 0) (hW4 : d0Wronskian7 Q x 4 ≠ 0)
    (hSlot1 : rename s1Collapse4 (wronskianSub Q (fam0Free 1)) = 0 ∨ d0Wronskian7 Q x 1 ≠ 0)
    (hSlot2 : rename s1Collapse4 (wronskianSub Q (fam0Free 2)) = 0 ∨ d0Wronskian7 Q x 2 ≠ 0)
    (hSlot5 : rename s1Collapse4 (wronskianSub Q (fam0Free 5)) = 0 ∨ d0Wronskian7 Q x 5 ≠ 0)
    (hSlot6 : rename s1Collapse4 (wronskianSub Q (fam0Free 6)) = 0 ∨ d0Wronskian7 Q x 6 ≠ 0)
    (h56_dead : ¬ (rename s1Collapse4 (wronskianSub Q (fam0Free 5)) = 0 ∧
                   rename s1Collapse4 (wronskianSub Q (fam0Free 6)) = 0))
    (hq1_w02 : q = 1 → d0Wronskian7 Q x 2 ≠ 0)
    {d A' B' : MvPolynomial (Fin 7) K} (hd_ne : d ≠ 0)
    (hMA_A' : IsMultiaffine A') (hMA_B' : IsMultiaffine B')
    (hA'0 : eval (0 : Fin 7 → K) A' = 0) (hB'0 : eval (0 : Fin 7 → K) B' = 0)
    (hIndep' : ∀ c₁ c₂ : K, (c₁ ≠ 0 ∨ c₂ ≠ 0) → C c₁ * A' + C c₂ * B' ≠ 0)
    (hmult : ∀ c : Fin 4, aeval (d0UpCoord Q x c) d ≠ 0 →
      ∃ (U : Ser (Fin 11) K) (lam : K),
        PowerSeries.constantCoeff U = C lam ∧ (PowerSeries.coeff 1 U).IsHomogeneous 1 ∧
        MvPolynomial.aeval (Ψ c) A' = U * MvPolynomial.aeval (Ψ 0) A' ∧
        MvPolynomial.aeval (Ψ c) B' = U * MvPolynomial.aeval (Ψ 0) B')
    (hnot_dead : ∀ k : Fin 7, rename s1Collapse4 (wronskianSub Q (fam0Free k)) = 0 → k ∉ A'.vars ∧ k ∉ B'.vars)
    (hnot_d : ∀ k : Fin 7, k ∈ d.vars → k ∉ A'.vars ∧ k ∉ B'.vars) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have hd_s0 : ∀ m : Fin 4, d0RatDeriv Q x m 0 ≠ 0 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW0
  have hd_l1 : ∀ m : Fin 4, d0RatDeriv Q x m 4 ≠ 0 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW4
  have hA'_ne : A' ≠ 0 := by simpa using hIndep' 1 0 (Or.inl one_ne_zero)
  obtain ⟨rA, hrA_pos, hrA_min, hrA_ne⟩ := exists_min_deg_multiaffine hMA_A' hA'0 hA'_ne
  let Pr := A'.homogeneousComponent rA
  have hMA_Pr : IsMultiaffine Pr := isMultiaffine_homogeneousComponent_loc hMA_A' rA
  have hHom_Pr : Pr.IsHomogeneous rA := MvPolynomial.homogeneousComponent_isHomogeneous rA A'
  have hPr_not_var (k : Fin 7) (hk : k ∉ A'.vars) : k ∉ Pr.vars := by
    intro hm
    obtain ⟨m, hm_s, hm_k⟩ := (mem_vars_iff_mem_support k).mp hm
    have hnz := MvPolynomial.mem_support_iff.mp hm_s
    rw [show Pr = A'.homogeneousComponent rA from rfl, MvPolynomial.coeff_homogeneousComponent] at hnz
    split_ifs at hnz with hdeg
    · exact hk ((mem_vars_iff_mem_support k).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hnz, hm_k⟩)
    · exact hnz rfl
  have hser_comb (c : Fin 4) {U : Ser (Fin 11) K}
      (hUA : MvPolynomial.aeval (Ψ c) A' = U * MvPolynomial.aeval (Ψ 0) A')
      (hUB : MvPolynomial.aeval (Ψ c) B' = U * MvPolynomial.aeval (Ψ 0) B')
      (c₁ c₂ : K) :
      MvPolynomial.aeval (Ψ c) (C c₁ * A' + C c₂ * B') =
        U * MvPolynomial.aeval (Ψ 0) (C c₁ * A' + C c₂ * B') := by
    simp only [map_add, map_mul, aeval_C, hUA, hUB]; ring
  have hMA_comb (c₁ c₂ : K) : IsMultiaffine (C c₁ * A' + C c₂ * B') := fun i ↦ by
    refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hMA_A' i)
    · exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hMA_B' i)
  have hcomb_not_var (k : Fin 7) (hk : k ∉ A'.vars ∧ k ∉ B'.vars) (c₁ c₂ : K) (r : ℕ) :
      k ∉ ((C c₁ * A' + C c₂ * B').homogeneousComponent r).vars := by
    intro hi
    obtain ⟨m, hm_s, hm_k⟩ := (mem_vars_iff_mem_support k).mp hi
    have hnz := MvPolynomial.mem_support_iff.mp hm_s
    rw [MvPolynomial.coeff_homogeneousComponent] at hnz
    split_ifs at hnz with hdeg
    · have hm_comb : k ∈ (C c₁ * A' + C c₂ * B').vars :=
        (mem_vars_iff_mem_support k).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hnz, hm_k⟩
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset (C c₁ * A') (C c₂ * B') hm_comb) with hL | hR
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul (C c₁) A' hL) with hC' | hA'
        · rw [MvPolynomial.vars_C] at hC'; exact absurd hC' (Finset.notMem_empty k)
        · exact hk.1 hA'
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul (C c₂) B' hR) with hC' | hB'
        · rw [MvPolynomial.vars_C] at hC'; exact absurd hC' (Finset.notMem_empty k)
        · exact hk.2 hB'
    · exact hnz rfl
  by_cases hnd4 : aeval (d0UpCoord Q x 3) d ≠ 0
  · obtain ⟨U4, lam4, hU4_0, hU4_1, hU4_A, hU4_B⟩ := hmult 3 hnd4
    by_cases hlam4 : lam4 ≠ 0
    · exfalso
      refine false_of_pencil_leading_in_X4 hMA_A' hMA_B' hA'0 hB'0 hIndep' fun c₁ c₂ r _ _ hmin _ ↦ ?_
      have hord := order_r_of_ser_eq h0 hJac_q (hMA_comb c₁ c₂) hmin hU4_0 (hser_comb 3 hU4_A hU4_B c₁ c₂)
      exact vars_subset_of_p0_face4_smul q hlam4 hord
    push Not at hlam4; subst hlam4
    rw [map_zero] at hU4_0
    have hzero4 : MvPolynomial.aeval (jacLin (stratumJac 0 q 3)) Pr = 0 := by
      have h := order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min (lam := 0) (by rw [hU4_0, map_zero]) hU4_A
      simpa only [map_zero, zero_mul] using h
    by_cases hnd3 : aeval (d0UpCoord Q x 2) d ≠ 0
    · obtain ⟨U3, lam3, hU3_0, hU3_1, hU3_A, hU3_B⟩ := hmult 2 hnd3
      by_cases hlam3 : lam3 ≠ 0
      · exfalso
        have hord3 := order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min hU3_0 hU3_A
        exact hrA_ne (eq_zero_of_p0_face4_zero_on_46 q (vars_subset_of_p0_face3_smul q hlam3 hord3) hzero4)
      push Not at hlam3; subst hlam3
      rw [map_zero] at hU3_0
      by_cases hnd2 : aeval (d0UpCoord Q x 1) d ≠ 0
      · obtain ⟨U2, lam2, hU2_0, hU2_1, hU2_A, hU2_B⟩ := hmult 1 hnd2
        obtain ⟨e3, hO3⟩ := order_r_succ_of_unusable_ser_eq h0 hJac_q h2 hMA_A' hrA_min hU3_0 hU3_1 hU3_A
        obtain ⟨e4, hO4⟩ := order_r_succ_of_unusable_ser_eq h0 hJac_q h2 hMA_A' hrA_min hU4_0 hU4_1 hU4_A
        rcases hq with rfl | rfl
        · by_cases hlam2 : lam2 ≠ 0
          · have hinv2 := (vars_subset_and_eq_of_p0_face2_smul (0 : K) hlam2
              (order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min hU2_0 hU2_A)).2
            exact core_usable_face2_kills_hess hSymH hMA_Pr hHom_Pr hrA_pos hrA_ne hinv2 hzero4 hO3 hO4
          · push Not at hlam2; subst hlam2
            rw [map_zero] at hU2_0
            let Uvec : Fin 3 → Ser (Fin 11) K := ![U2, U3, U4]
            exact theorem5_core_caseB_pencil_kills_hess hSymH
              (hInactive 5 (by decide)) (hInactive 6 (by decide))
              h0 hJac_q
              (fun c i ↦ by rw [h2 c (Fin.castAdd 3 i)]; fin_cases i <;> rfl)
              h3_dir
              (fun c k ↦ by rw [h2 c (Fin.natAdd 4 k)]; fin_cases k <;> rfl)
              (U := Uvec)
              (fun c ↦ by fin_cases c; exact hU2_0; exact hU3_0; exact hU4_0)
              (fun c ↦ by fin_cases c; exact hU2_1; exact hU3_1; exact hU4_1)
              hMA_A' hMA_B'
              (homogeneousComponent_zero_of_eval_zero_loc hA'0)
              (homogeneousComponent_zero_of_eval_zero_loc hB'0) hIndep'
              (fun c ↦ by fin_cases c; exact hU2_A; exact hU3_A; exact hU4_A)
              (fun c ↦ by fin_cases c; exact hU2_B; exact hU3_B; exact hU4_B)
        · by_cases hlam2 : lam2 ≠ 0
          · have hinv2 := (vars_subset_and_eq_of_p0_face2_smul (1 : K) hlam2
              (order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min hU2_0 hU2_A)).2
            exact theorem4_w02_caseB_kills_hess hSymH hMA_Pr hHom_Pr hrA_pos hrA_ne
              (e2 := 0) hO3 hO4 hzero4 (Or.inl hinv2)
          · push Not at hlam2; subst hlam2
            rw [map_zero] at hU2_0
            have hzero2 : MvPolynomial.aeval (jacLin (w02Jac (K := K) 1)) Pr = 0 := by
              have h := order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min (lam := 0) (by rw [hU2_0, map_zero]) hU2_A
              simpa only [map_zero, zero_mul] using h
            obtain ⟨e2, hO2⟩ := order_r_succ_of_unusable_ser_eq h0 hJac_q h2 hMA_A' hrA_min hU2_0 hU2_1 hU2_A
            exact theorem4_w02_caseB_kills_hess hSymH hMA_Pr hHom_Pr hrA_pos hrA_ne
              hO3 hO4 hzero4 (Or.inr ⟨hzero2, hO2⟩)
      · push Not at hnd2
        exfalso
        have h2_d : (2 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 1 2 ![2, 5, 9, 0, 8, 10] ?_ hd_ne hnd2
          rw [df2_minor_del_w02]; exact mul_ne_zero (mul_ne_zero (hd_l1 0) (hd_s0 2)) (hd_l1 3)
        have h3_d : (3 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 1 3 ![2, 5, 8, 0, 9, 10] ?_ hd_ne hnd2
          rw [df2_minor_del_w03]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hd_l1 0) (hd_l1 2)) (hd_s0 3))
        have h5_d : (5 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 1 5 ![2, 5, 8, 9, 0, 10] ?_ hd_ne hnd2
          rw [df2_minor_del_l2]; exact neg_ne_zero.mpr (mul_ne_zero (hd_l1 0) (hd_s0 3))
        have h6_d : (6 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 1 6 ![2, 5, 8, 9, 0, 10] ?_ hd_ne hnd2
          rw [df2_minor_del_l3]; exact neg_ne_zero.mpr (mul_ne_zero (hd_l1 0) (hd_s0 2))
        refine hrA_ne (eq_zero_of_p0_face4_zero_on_014 q (fun i hi ↦ ?_) hzero4)
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hi (hPr_not_var 2 (hnot_d 2 h2_d).1)
        · exact absurd hi (hPr_not_var 3 (hnot_d 3 h3_d).1)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hi (hPr_not_var 5 (hnot_d 5 h5_d).1)
        · exact absurd hi (hPr_not_var 6 (hnot_d 6 h6_d).1)
    · push Not at hnd3
      exfalso
      have hl2_dead : rename s1Collapse4 (wronskianSub Q (fam0Free 5)) = 0 := by
        rcases hSlot5 with hd5 | ha5
        · exact hd5
        · exact absurd hnd3 (d0_face23_nondead_of_l2 hMA hA hW0 ha5 hd_ne).2
      have hW6 : d0Wronskian7 Q x 6 ≠ 0 := by
        rcases hSlot6 with hd6 | ha6
        · exact absurd ⟨hl2_dead, hd6⟩ h56_dead
        · exact ha6
      have hd_l3 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW6
      have h1_d : (1 : Fin 7) ∈ d.vars := by
        refine mem_vars_of_dead_face_rat_del_minor hMA hA 2 1 ![3, 8, 10, 0, 5, 6] ?_ hd_ne hnd3
        rw [df3_minor_del_w01 _ (fun m ↦ d0RatDeriv_eq_zero_of_wronskian_eq_zero
          (d0Wronskian7_eq_zero_of_global_dead 5 hl2_dead x) m)]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hd_s0 0) (hd_l3 1)) (hd_l3 3))
      have h2_d : (2 : Fin 7) ∈ d.vars := by
        refine mem_vars_of_dead_face_rat_del_minor hMA hA 2 2 ![3, 6, 10, 0, 5, 8] ?_ hd_ne hnd3
        rw [df3_minor_del_w02]; exact mul_ne_zero (mul_ne_zero (hd_l3 0) (hd_s0 1)) (hd_l3 3)
      have h4_d : (4 : Fin 7) ∈ d.vars := by
        refine mem_vars_of_dead_face_rat_del_minor hMA hA 2 4 ![3, 6, 8, 10, 0, 5] ?_ hd_ne hnd3
        rw [df3_minor_del_l1]; exact mul_ne_zero (hd_s0 1) (hd_l3 3)
      have h5_d : (5 : Fin 7) ∈ d.vars := by
        refine mem_vars_of_dead_face_rat_del_minor hMA hA 2 5 ![3, 6, 8, 10, 0, 5] ?_ hd_ne hnd3
        rw [df3_minor_del_l2]; exact mul_ne_zero (hd_s0 0) (hd_l3 3)
      refine hrA_ne (eq_zero_of_p0_face4_zero_on_036 q (fun i hi ↦ ?_) hzero4)
      fin_cases i
      · exact Or.inl rfl
      · exact absurd hi (hPr_not_var 1 (hnot_d 1 h1_d).1)
      · exact absurd hi (hPr_not_var 2 (hnot_d 2 h2_d).1)
      · exact Or.inr (Or.inl rfl)
      · exact absurd hi (hPr_not_var 4 (hnot_d 4 h4_d).1)
      · exact absurd hi (hPr_not_var 5 (hnot_d 5 h5_d).1)
      · exact Or.inr (Or.inr rfl)
  · push Not at hnd4
    have hl3_dead : rename s1Collapse4 (wronskianSub Q (fam0Free 6)) = 0 := by
      rcases hSlot6 with hd6 | ha6
      · exact hd6
      · exact absurd hnd4 (d0_face4_nondead_of_l3 hMA hA hW0 ha6 hd_ne)
    have hH_col6 : ∀ i : Fin 7, H i 6 = 0 := hH_col_dead 6 hl3_dead
    have h6_not_AB := hnot_dead 6 hl3_dead
    have hW5 : d0Wronskian7 Q x 5 ≠ 0 := by
      rcases hSlot5 with hd5 | ha5
      · exact absurd ⟨hd5, hl3_dead⟩ h56_dead
      · exact ha5
    have hnd23 := d0_face23_nondead_of_l2 hMA hA hW0 hW5 hd_ne
    obtain ⟨U2, lam2, hU2_0, hU2_1, hU2_A, hU2_B⟩ := hmult 1 hnd23.1
    obtain ⟨U3, lam3, hU3_0, hU3_1, hU3_A, hU3_B⟩ := hmult 2 hnd23.2
    rcases hSlot1 with hd1 | hW1
    · rcases hSlot2 with hd2 | hW2
      · have hq0 : q = 0 := hq.resolve_right (fun hq1 ↦
          hq1_w02 hq1 (d0Wronskian7_eq_zero_of_global_dead 2 hd2 x))
        subst hq0
        have h1_not_AB := hnot_dead 1 hd1
        have h2_not_AB := hnot_dead 2 hd2
        by_cases hlam3 : lam3 ≠ 0
        · exfalso
          refine false_of_pencil_leading_in_X4 hMA_A' hMA_B' hA'0 hB'0 hIndep' fun c₁ c₂ r _ _ hmin _ i hi ↦ ?_
          have hord := order_r_of_ser_eq h0 hJac_q (hMA_comb c₁ c₂) hmin hU3_0 (hser_comb 2 hU3_A hU3_B c₁ c₂)
          exact (vars_subset_of_p0_face3_smul (0 : K) hlam3 hord i hi).resolve_right
            (fun h6 ↦ hcomb_not_var 6 h6_not_AB c₁ c₂ r (h6 ▸ hi))
        push Not at hlam3; subst hlam3
        rw [map_zero] at hU3_0
        have hzero3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) Pr = 0 := by
          have h := order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min (lam := 0) (by rw [hU3_0, map_zero]) hU3_A
          simpa only [map_zero, zero_mul] using h
        obtain ⟨e3, hO3⟩ := order_r_succ_of_unusable_ser_eq h0 hJac_q h2 hMA_A' hrA_min hU3_0 hU3_1 hU3_A
        have hPr_vars : ∀ i : Fin 7, i ∈ Pr.vars → i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 := fun i hi ↦ by
          fin_cases i
          · exact Or.inl rfl
          · exact absurd hi (hPr_not_var 1 h1_not_AB.1)
          · exact absurd hi (hPr_not_var 2 h2_not_AB.1)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact absurd hi (hPr_not_var 6 h6_not_AB.1)
        have hH45 : H 4 5 = 0 := by
          by_cases hlam2 : lam2 ≠ 0
          · have hinv2 := (vars_subset_and_eq_of_p0_face2_smul (0 : K) hlam2
              (order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min hU2_0 hU2_A)).2
            exact core_df4_3d_kills_H45 hSymH hMA_Pr hHom_Pr hrA_pos hrA_ne hPr_vars
              (e2 := 0) hO3 hzero3 (Or.inl hinv2)
          · push Not at hlam2; subst hlam2
            rw [map_zero] at hU2_0
            have hzero2 : MvPolynomial.aeval (jacLin (coreJac (K := K) 1)) Pr = 0 := by
              have h := order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min (lam := 0) (by rw [hU2_0, map_zero]) hU2_A
              simpa only [map_zero, zero_mul] using h
            obtain ⟨e2, hO2⟩ := order_r_succ_of_unusable_ser_eq h0 hJac_q h2 hMA_A' hrA_min hU2_0 hU2_1 hU2_A
            exact core_df4_3d_kills_H45 hSymH hMA_Pr hHom_Pr hrA_pos hrA_ne hPr_vars
              hO3 hzero3 (Or.inr ⟨hzero2, hO2⟩)
        exact ⟨hH45, hH_col6 4, hH_col6 5⟩
      · exfalso
        have hw01_0 : ∀ m : Fin 4, d0RatDeriv Q x m 1 = 0 := fun m ↦
          d0RatDeriv_eq_zero_of_wronskian_eq_zero (d0Wronskian7_eq_zero_of_global_dead 1 hd1 x) m
        have hd_w02 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW2
        have hd_l2 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW5
        have h1_d : (1 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 3 1 ![4, 9, 10, 0, 2, 7] ?_ hd_ne hnd4
          rw [df4a_minor_del_w01 _ hw01_0]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (hd_s0 0) (hd_l2 1)) (hd_w02 2))
        have h2_d : (2 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 3 2 ![4, 7, 10, 0, 2, 9] ?_ hd_ne hnd4
          rw [df4a_minor_del_w02 _ hw01_0]; exact mul_ne_zero (mul_ne_zero (hd_l2 0) (hd_s0 1)) (hd_w02 2)
        have h4_d : (4 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 3 4 ![4, 7, 9, 10, 0, 2] ?_ hd_ne hnd4
          rw [df4a_minor_del_l1]; exact mul_ne_zero (hd_s0 1) (hd_w02 2)
        have h5_d : (5 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 3 5 ![4, 7, 9, 10, 0, 2] ?_ hd_ne hnd4
          rw [df4a_minor_del_l2 _ hw01_0]; exact mul_ne_zero (hd_s0 0) (hd_w02 2)
        have hPr_03 : ∀ i : Fin 7, i ∈ Pr.vars → i = 0 ∨ i = 3 := fun i hi ↦ by
          fin_cases i
          · exact Or.inl rfl
          · exact absurd hi (hPr_not_var 1 (hnot_d 1 h1_d).1)
          · exact absurd hi (hPr_not_var 2 (hnot_d 2 h2_d).1)
          · exact Or.inr rfl
          · exact absurd hi (hPr_not_var 4 (hnot_d 4 h4_d).1)
          · exact absurd hi (hPr_not_var 5 (hnot_d 5 h5_d).1)
          · exact absurd hi (hPr_not_var 6 h6_not_AB.1)
        by_cases hlam3 : lam3 ≠ 0
        · have h46 := vars_subset_of_p0_face3_smul q hlam3
            (order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min hU3_0 hU3_A)
          exact hrA_ne (eq_zero_of_hom_empty_vars hMA_Pr hHom_Pr hrA_pos fun i hi ↦ by
            rcases hPr_03 i hi with rfl | rfl <;> rcases h46 _ hi with h' | h' <;> exact absurd h' (by decide))
        · push Not at hlam3; subst hlam3
          have hzero3 : MvPolynomial.aeval (jacLin (stratumJac 0 q 2)) Pr = 0 := by
            have h := order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min hU3_0 hU3_A
            simpa only [map_zero, zero_mul] using h
          exact hrA_ne (eq_zero_of_p0_face3_zero_on_03 q hPr_03 hzero3)
    · rcases hSlot2 with hd2 | hW2
      · exfalso
        have hq0 : q = 0 := hq.resolve_right (fun hq1 ↦
          hq1_w02 hq1 (d0Wronskian7_eq_zero_of_global_dead 2 hd2 x))
        subst hq0
        have hrel_b : d0RatDeriv Q x 2 1 * d0RatDeriv Q x 1 0 =
            d0RatDeriv Q x 1 1 * d0RatDeriv Q x 2 0 := by
          have hdet0 : ((genericJac (d0RatDeriv Q x) 3).submatrix id ![4, 7, 9, 10, 0, 1, 2]).det = 0 := by
            by_contra hne
            exact d0_face_nondead_of_rat_minor hMA hA 3 ![4, 7, 9, 10, 0, 1, 2] hne hd_ne hnd4
          rw [df4c_7x7_minor0, d0RatDeriv_eq_zero_of_wronskian_eq_zero
            (d0Wronskian7_eq_zero_of_global_dead 2 hd2 x) 2, mul_zero, zero_add] at hdet0
          have hfac : d0RatDeriv Q x 0 1 * (d0RatDeriv Q x 1 0 * d0RatDeriv Q x 2 1 -
              d0RatDeriv Q x 1 1 * d0RatDeriv Q x 2 0) = 0 := by linear_combination hdet0
          have hdiff := (mul_eq_zero.mp hfac).resolve_left
            (d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW1 0)
          linear_combination hdiff
        have hd_w01 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW1
        have h3_d : (3 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 3 3 ![4, 7, 9, 0, 1, 10] ?_ hd_ne hnd4
          intro hz
          have hmul := df4b_minor_del_w03 (d0RatDeriv Q x) hrel_b
          rw [hz, mul_zero] at hmul
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (hd_s0 0) (hd_l1 1)) (hd_w01 1)) (hd_s0 2)) hmul.symm
        have h5_d : (5 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 3 5 ![4, 7, 9, 10, 0, 1] ?_ hd_ne hnd4
          intro hz
          have hmul := df4b_minor_del_l2 (d0RatDeriv Q x) hrel_b
          rw [hz, mul_zero] at hmul
          exact mul_ne_zero (mul_ne_zero (hd_s0 0) (hd_w01 1)) (hd_s0 2) hmul.symm
        have h2_not_AB := hnot_dead 2 hd2
        have h3_not_AB := hnot_d 3 h3_d
        have h5_not_AB := hnot_d 5 h5_d
        by_cases hlam3 : lam3 ≠ 0
        · refine false_of_pencil_leading_in_X4 hMA_A' hMA_B' hA'0 hB'0 hIndep' fun c₁ c₂ r _ _ hmin _ i hi ↦ ?_
          have hord := order_r_of_ser_eq h0 hJac_q (hMA_comb c₁ c₂) hmin hU3_0 (hser_comb 2 hU3_A hU3_B c₁ c₂)
          exact (vars_subset_of_p0_face3_smul (0 : K) hlam3 hord i hi).resolve_right
            (fun h6 ↦ hcomb_not_var 6 h6_not_AB c₁ c₂ r (h6 ▸ hi))
        · push Not at hlam3; subst hlam3
          have hzero3 : MvPolynomial.aeval (jacLin (coreJac (K := K) 2)) Pr = 0 := by
            have h := order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min hU3_0 hU3_A
            simpa only [map_zero, zero_mul] using h
          have hPr_014 : ∀ i : Fin 7, i ∈ Pr.vars → i = 0 ∨ i = 1 ∨ i = 4 := fun i hi ↦ by
            fin_cases i
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd hi (hPr_not_var 2 h2_not_AB.1)
            · exact absurd hi (hPr_not_var 3 h3_not_AB.1)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hi (hPr_not_var 5 h5_not_AB.1)
            · exact absurd hi (hPr_not_var 6 h6_not_AB.1)
          exact hrA_ne ((core_df4_subcase_3b hPr_014).1 hzero3)
      · exfalso
        have hm0 : d0RatDeriv Q x 0 0 * d0RatDeriv Q x 1 1 * d0RatDeriv Q x 2 2 +
            d0RatDeriv Q x 0 1 * d0RatDeriv Q x 1 0 * d0RatDeriv Q x 2 1 -
            d0RatDeriv Q x 0 1 * d0RatDeriv Q x 1 1 * d0RatDeriv Q x 2 0 = 0 := by
          have hdet0 : ((genericJac (d0RatDeriv Q x) 3).submatrix id ![4, 7, 9, 10, 0, 1, 2]).det = 0 := by
            by_contra hne
            exact d0_face_nondead_of_rat_minor hMA hA 3 ![4, 7, 9, 10, 0, 1, 2] hne hd_ne hnd4
          rwa [df4c_7x7_minor0] at hdet0
        have hm1 : -d0RatDeriv Q x 0 0 * d0RatDeriv Q x 1 2 * d0RatDeriv Q x 2 1 +
            d0RatDeriv Q x 0 2 * d0RatDeriv Q x 1 0 * d0RatDeriv Q x 2 1 -
            d0RatDeriv Q x 0 2 * d0RatDeriv Q x 1 1 * d0RatDeriv Q x 2 0 = 0 := by
          have hdet0 : ((genericJac (d0RatDeriv Q x) 3).submatrix id ![4, 7, 9, 10, 0, 1, 3]).det = 0 := by
            by_contra hne
            exact d0_face_nondead_of_rat_minor hMA hA 3 ![4, 7, 9, 10, 0, 1, 3] hne hd_ne hnd4
          rwa [df4c_7x7_minor1] at hdet0
        have hd_w01 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW1
        have hd_w02 := d0RatDeriv_ne_zero_of_wronskian_ne_zero hMA hA hW2
        obtain ⟨_, _, E, t, _, _, hE_ne, ht_ne, h1mt_ne, _, _, hd11, _, hd21, _⟩ :=
          df4c_rank_defect_chart (f := d0RatDeriv Q x 1 2) (hd_s0 0) (hd_w01 0) (hd_w02 0) (hd_s0 1) (hd_w01 1)
            (hd_s0 2) (hd_w01 2) (hd_w02 2) hm0 (by linear_combination hm1)
        have h4_d : (4 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 3 4 ![4, 7, 9, 10, 0, 1] ?_ hd_ne hnd4
          rw [df4c_minor_del_l1 (d0RatDeriv Q x) E t hd11 hd21]
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (hd_s0 1) (hd_s0 2)) hE_ne) ht_ne)
        have h5_d : (5 : Fin 7) ∈ d.vars := by
          refine mem_vars_of_dead_face_rat_del_minor hMA hA 3 5 ![4, 7, 9, 10, 0, 1] ?_ hd_ne hnd4
          rw [df4c_minor_del_l2 (d0RatDeriv Q x) E t hd21]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hd_s0 0) (hd_s0 2)) hE_ne) h1mt_ne
        have hPr_0123 : ∀ i : Fin 7, i ∈ Pr.vars → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i hi ↦ by
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact absurd hi (hPr_not_var 4 (hnot_d 4 h4_d).1)
          · exact absurd hi (hPr_not_var 5 (hnot_d 5 h5_d).1)
          · exact absurd hi (hPr_not_var 6 h6_not_AB.1)
        by_cases hlam3 : lam3 ≠ 0
        · have h46 := vars_subset_of_p0_face3_smul q hlam3
            (order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min hU3_0 hU3_A)
          exact hrA_ne (eq_zero_of_hom_empty_vars hMA_Pr hHom_Pr hrA_pos fun i hi ↦ by
            rcases hPr_0123 i hi with rfl | rfl | rfl | rfl <;>
              rcases h46 _ hi with h' | h' <;> exact absurd h' (by decide))
        · push Not at hlam3; subst hlam3
          have hzero3 : MvPolynomial.aeval (jacLin (stratumJac 0 q 2)) Pr = 0 := by
            have h := order_r_of_ser_eq h0 hJac_q hMA_A' hrA_min hU3_0 hU3_A
            simpa only [map_zero, zero_mul] using h
          exact hrA_ne (eq_zero_of_p0_face3_zero_on_0123 q hPr_0123 hzero3)

/-- Dispatch between `local_caseA_kills_hess` and `local_caseB_kills_hess` at one non-proportional point `x`. -/
private theorem local_gauge_kills_hess [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hC : Consistent5 (polyFn Q))
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0)
    {q : K} (hq : q = 0 ∨ q = 1)
    {a b g : K} (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0)
    (hJac_q : ∀ c i, PowerSeries.coeff 1
        (gaugeFaceSer a b g (d0FaceSer hMA hΔ hα hA hg1) c i) =
        jacLin (stratumJac 0 q c) i)
    (hInactive : ∀ i ∈ ({0, 1, 3, 5, 6} : Finset (Fin 7)),
        gaugeHessian a b g (lowHess Q x) i i = 0)
    (hW0 : d0Wronskian7 Q x 0 ≠ 0)
    (hSlot1 : rename s1Collapse4 (wronskianSub Q (fam0Free 1)) = 0 ∨ d0Wronskian7 Q x 1 ≠ 0)
    (hSlot2 : rename s1Collapse4 (wronskianSub Q (fam0Free 2)) = 0 ∨ d0Wronskian7 Q x 2 ≠ 0)
    (hSlot5 : rename s1Collapse4 (wronskianSub Q (fam0Free 5)) = 0 ∨ d0Wronskian7 Q x 5 ≠ 0)
    (hSlot6 : rename s1Collapse4 (wronskianSub Q (fam0Free 6)) = 0 ∨ d0Wronskian7 Q x 6 ≠ 0)
    (hq1_w02 : q = 1 → d0Wronskian7 Q x 2 ≠ 0)
    (hnot : ¬ ProportionalAt Q x) :
    gaugeHessian a b g (lowHess Q x) 4 5 = 0 ∧
    gaugeHessian a b g (lowHess Q x) 4 6 = 0 ∧
    gaugeHessian a b g (lowHess Q x) 5 6 = 0 := by
  let H : Fin 7 → Fin 7 → K := gaugeHessian a b g (lowHess Q x)
  let Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K := gaugeFaceSer a b g (d0FaceSer hMA hΔ hα hA hg1)
  have hSymH : ∀ i j, H i j = H j i := gaugeHessian_symm a b g (lowHess_symm Q x)
  have h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0 := fun c i ↦
    constantCoeff_gaugeFaceSer a b g (constantCoeff_d0FaceSer hMA hΔ hα hA hg1) c i
  have h2 : ∀ c i, PowerSeries.coeff 2 (Ψ c i) = upperQuad H c i := fun c i ↦
    coeff_two_gaugeFaceSer a b g (coeff_two_d0FaceSer hMA hΔ hα hA hg1) c i
  have h3_dir : ∀ c (i : Fin 4), PowerSeries.coeff 3 (Ψ c (Fin.castAdd 3 i)) = 0 := fun c i ↦
    coeff_three_gaugeFaceSer_direct hMA hΔ hα hA hg1 a b g c i
  have h3_shared : ∀ c d : Fin 4, c ≠ 0 → d ≠ 0 → PowerSeries.coeff 3 (Ψ c 4) = PowerSeries.coeff 3 (Ψ d 4) :=
    fun c d hc hd ↦ coeff_three_gaugeFaceSer_lag_one_shared hMA hΔ hα hA hg1 a b g hc hd
  have hH_col_dead (k : Fin 7) (hdead : rename s1Collapse4 (wronskianSub Q (fam0Free k)) = 0) :
      ∀ i : Fin 7, H i k = 0 := fun i ↦ by
    dsimp only [H, gaugeHessian]
    rw [lowHess_col_zero_of_wronskian_zero hMA hΔ hα hA k
      (d0Wronskian7_eq_zero_of_global_dead k hdead x) i, mul_zero]
  by_cases h56_dead : rename s1Collapse4 (wronskianSub Q (fam0Free 5)) = 0 ∧
      rename s1Collapse4 (wronskianSub Q (fam0Free 6)) = 0
  · exact ⟨hH_col_dead 5 h56_dead.1 4, hH_col_dead 6 h56_dead.2 4, hH_col_dead 6 h56_dead.2 5⟩
  obtain ⟨d, A, B, hd_ne, hA_ne, hB_ne, hAd, hBd, hcop, hMA_A, hMA_B, hIndep⟩ :=
    exists_reduced_pair hMA hnot
  let e := centeredChange (uUp Q x) (targetScale a b g) (targetScale_ne_zero ha hb hg)
  let A' : MvPolynomial (Fin 7) K := e A
  let B' : MvPolynomial (Fin 7) K := e B
  have hMA_A' : IsMultiaffine A' := isMultiaffine_centeredChange _ _ _ hMA_A
  have hMA_B' : IsMultiaffine B' := isMultiaffine_centeredChange _ _ _ hMA_B
  have hIndep' : ∀ c₁ c₂ : K, (c₁ ≠ 0 ∨ c₂ ≠ 0) → C c₁ * A' + C c₂ * B' ≠ 0 :=
    indep_centeredChange _ _ _ hIndep
  have hface1_nd : aeval (d0UpCoord Q x 0) d ≠ 0 :=
    d0_face1_nondead hMA hΔ hα hA hg1 hd_ne
  have hmult (c : Fin 4) (hnd : aeval (d0UpCoord Q x c) d ≠ 0) :
      ∃ (U : Ser (Fin 11) K) (lam : K),
        PowerSeries.constantCoeff U = C lam ∧ (PowerSeries.coeff 1 U).IsHomogeneous 1 ∧
        MvPolynomial.aeval (Ψ c) A' = U * MvPolynomial.aeval (Ψ 0) A' ∧
        MvPolynomial.aeval (Ψ c) B' = U * MvPolynomial.aeval (Ψ 0) B' :=
    exists_gauged_multiplier_graded hMA hC hΔ hα hA hg1 hcop hAd hBd ha hb hg c hnd hface1_nd
  have hnot_dead (k : Fin 7) (hdead : rename s1Collapse4 (wronskianSub Q (fam0Free k)) = 0) :
      k ∉ A'.vars ∧ k ∉ B'.vars := by
    obtain ⟨h1, h2'⟩ := notMem_vars_of_global_dead k hdead hd_ne hAd hBd hcop
    exact ⟨notMem_vars_centeredChange _ _ _ h1, notMem_vars_centeredChange _ _ _ h2'⟩
  have hnot_d (k : Fin 7) (hk : k ∈ d.vars) : k ∉ A'.vars ∧ k ∉ B'.vars := by
    obtain ⟨h1, h2'⟩ := notMem_vars_of_mem_vars_factor hMA hd_ne hA_ne hB_ne hAd hBd hk
    exact ⟨notMem_vars_centeredChange _ _ _ h1, notMem_vars_centeredChange _ _ _ h2'⟩
  have hW4 : d0Wronskian7 Q x 4 ≠ 0 := by
    apply d0Wronskian7_ne_zero_of_normal_ne_zero
    rw [rationalNormal_low7_eq hMA hΔ hα hA 4, fam0Free_val_eq.2.2.2.2.1]; exact hg1
  by_cases hA'0 : eval (0 : Fin 7 → K) A' ≠ 0
  · exact local_caseA_kills_hess hMA hA hq hSymH hInactive hH_col_dead h0 hJac_q h2 h3_shared
      hW0 hW4 hSlot1 hSlot2 hSlot5 hSlot6 h56_dead hq1_w02 hd_ne hMA_A' hMA_B' hA'0 hIndep'
      (fun c hnd ↦ by obtain ⟨U, _, _, _, hUA, hUB⟩ := hmult c hnd; exact ⟨U, hUA, hUB⟩)
      hnot_dead hnot_d
  push Not at hA'0
  by_cases hB'0 : eval (0 : Fin 7 → K) B' ≠ 0
  · exact local_caseA_kills_hess hMA hA hq hSymH hInactive hH_col_dead h0 hJac_q h2 h3_shared
      hW0 hW4 hSlot1 hSlot2 hSlot5 hSlot6 h56_dead hq1_w02 hd_ne hMA_B' hMA_A' hB'0
      (fun c₁ c₂ hne heq ↦ hIndep' c₂ c₁ hne.symm (by linear_combination heq))
      (fun c hnd ↦ by obtain ⟨U, _, _, _, hUA, hUB⟩ := hmult c hnd; exact ⟨U, hUB, hUA⟩)
      (fun k hk ↦ (hnot_dead k hk).symm) (fun k hk ↦ (hnot_d k hk).symm)
  push Not at hB'0
  exact local_caseB_kills_hess hMA hA hq hSymH hInactive hH_col_dead h0 hJac_q h2 h3_dir
    hW0 hW4 hSlot1 hSlot2 hSlot5 hSlot6 h56_dead hq1_w02 hd_ne hMA_A' hMA_B' hA'0 hB'0 hIndep'
    hmult hnot_dead hnot_d

/-- **Unconditional Local Dichotomy for `Sing1DomEmptyCore` and `Sing1DomEmptyW02`:**
On a nonempty principal open `Ω ≠ 0`, at every nondegenerate point `x`, either `(upA7 Q x, upB7 Q x)`
are pointwise proportional (`ProportionalAt Q x`) or the three inactive mixed lag Hessian entries
vanish (`LagHessZeroAt Q x`). -/
theorem dom0_local_dichotomy [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hS : Sing1DomEmptyCore Q ∨ Sing1DomEmptyW02 Q) :
    ∃ Ω : MvPolynomial (Fin 4) K, Ω ≠ 0 ∧
      ∀ x : Fin 4 → K, eval x Ω ≠ 0 → NondegOnW3 Q {1} x →
        ProportionalAt Q x ∨ LagHessZeroAt Q x := by
  classical
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hC : Consistent5 (polyFn Q) := (allDegCandidate_of_isBHCCPoly h.hQ).1.consistent
  have hSupp : SingW3SuppEq Q {1} := hS.elim (fun hs ↦ hs.1) (fun hs ↦ hs.1)
  have hg0 : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne; exact absurd ((hSupp 0).mp hne) (by decide)
  have hg2 : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hSupp 2).mp hne) (by decide)
  have hg3 : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hSupp 3).mp hne) (by decide)
  have hW1 : ∀ p : Fin 4, clearedGradX Q (singV p) = 0 := hS.elim (fun hs ↦ hs.2.1) (fun hs ↦ hs.2.1)
  have hW2 : ∀ r : Fin 6, r ≠ 4 → clearedGradX Q (w2V r) = 0 :=
    hS.elim (fun hs r _ ↦ hs.2.2 r) (fun hs ↦ hs.2.2.2)
  obtain ⟨Ω0, hΩ0_ne, hΩ0_alive⟩ :=
    exists_open_d0Wronskian7_ne_zero 0 (s0_alive_on_fam0_singData h hSupp)
  have mkSlot (k : Fin 7) : ∃ Ωk : MvPolynomial (Fin 4) K, Ωk ≠ 0 ∧
      (rename s1Collapse4 (wronskianSub Q (fam0Free k)) = 0 ∨
       ∀ x : Fin 4 → K, eval x Ωk ≠ 0 → d0Wronskian7 Q x k ≠ 0) := by
    by_cases hdk : rename s1Collapse4 (wronskianSub Q (fam0Free k)) = 0
    · exact ⟨1, one_ne_zero, Or.inl hdk⟩
    · obtain ⟨Ωk, hΩk_ne, hΩk_ev⟩ := exists_open_d0Wronskian7_ne_zero k hdk
      exact ⟨Ωk, hΩk_ne, Or.inr hΩk_ev⟩
  obtain ⟨Ω1, hΩ1_ne, hSlot1⟩ := mkSlot 1
  obtain ⟨Ω2, hΩ2_ne, hSlot2⟩ := mkSlot 2
  obtain ⟨Ω5, hΩ5_ne, hSlot5⟩ := mkSlot 5
  obtain ⟨Ω6, hΩ6_ne, hSlot6⟩ := mkSlot 6
  let Ωs : MvPolynomial (Fin 4) K := Ω0 * Ω1 * Ω2 * Ω5 * Ω6
  have hΩs_ne : Ωs ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hΩ0_ne hΩ1_ne) hΩ2_ne) hΩ5_ne) hΩ6_ne
  have hLowInactive (x : Fin 4 → K) (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
      (hA : eval x (allDegA Q) ≠ 0) (i : Fin 7) (hi : i ∈ ({0, 1, 3, 5, 6} : Finset (Fin 7))) :
      lowHess Q x i i = 0 := by
    refine lowHess_diag_zero_of_nu_zero hMA x i ?_
    rw [rationalNormal_low7_eq hMA h.hΔ hα hA i]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [fam0Free_val_eq.1, eval_pderiv_zero_of_cleared hα _ (hW1 0)]; simp
    · rw [fam0Free_val_eq.2.1, eval_pderiv_zero_of_cleared hα _ (hW2 5 (by decide))]; simp
    · rw [fam0Free_val_eq.2.2.2.1, eval_pderiv_zero_of_cleared hα _ (hW2 3 (by decide))]; simp
    · rw [fam0Free_val_eq.2.2.2.2.2.1, eval_pderiv_zero_of_cleared hα _ hg2]; simp
    · rw [fam0Free_val_eq.2.2.2.2.2.2, eval_pderiv_zero_of_cleared hα _ hg3]; simp
  rcases hS with hCore | hW02
  · refine ⟨Ωs, hΩs_ne, fun x hx hnd ↦ ?_⟩
    by_cases hprop : ProportionalAt Q x
    · exact Or.inl hprop
    right
    obtain ⟨hα, hA, hgrad⟩ := hnd
    have hg1 : normG Q x 1 ≠ 0 := by
      have h1 := hgrad 1 (by decide)
      rw [eval_clearedGradX Q (lagW3 1) x hα] at h1
      exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul h1)) hA
    simp only [Ωs, map_mul] at hx
    have hx0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)))
    have hx1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)))
    have hx2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
    have hx5 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hx6 := right_ne_zero_of_mul hx
    have hJac_q : ∀ c i, PowerSeries.coeff 1
        (gaugeFaceSer 1 1 (normG Q x 1) (d0FaceSer hMA h.hΔ hα hA hg1) c i) =
        jacLin (stratumJac 0 0 c) i := fun c i ↦ by
      have h1 := coeff_one_gaugeFaceSer (a := (1 : K)) (b := (1 : K)) (g := normG Q x 1)
        one_ne_zero one_ne_zero hg1 0
        (Ψ := d0FaceSer hMA h.hΔ hα hA hg1)
        (fun c' i' ↦ by
          rw [coeff_one_d0FaceSer, d0Jac_of_core_or_w02 h (Or.inl hCore) hα hA c',
            p0WeightTwo_core hCore hα]) c i
      simpa only [zero_mul, zero_div] using h1
    have hInactive : ∀ i ∈ ({0, 1, 3, 5, 6} : Finset (Fin 7)),
        gaugeHessian 1 1 (normG Q x 1) (lowHess Q x) i i = 0 := fun i hi ↦ by
      unfold gaugeHessian; rw [hLowInactive x hα hA i hi, mul_zero]
    have hHkill := local_gauge_kills_hess hMA hC h.hΔ hα hA hg1 (Or.inl rfl)
      one_ne_zero one_ne_zero hg1 hJac_q hInactive
      (hΩ0_alive x hx0)
      (hSlot1.imp id fun f ↦ f x hx1)
      (hSlot2.imp id fun f ↦ f x hx2)
      (hSlot5.imp id fun f ↦ f x hx5)
      (hSlot6.imp id fun f ↦ f x hx6)
      (fun h01 ↦ absurd h01 zero_ne_one)
      hprop
    rw [gaugeHessian_mixed_zero_iff 1 one_ne_zero hg1 (lowHess Q x)] at hHkill
    exact (lowHess_mixed_zero_iff_lagHessZeroAt hMA h.hΔ h.hα hg0 hg2 hg3 hα hA).mp hHkill
  · let Ω := Ωs * clearedGradX Q (w2V 4)
    have hΩ_ne : Ω ≠ 0 := mul_ne_zero hΩs_ne hW02.2.2.1
    refine ⟨Ω, hΩ_ne, fun x hx hnd ↦ ?_⟩
    by_cases hprop : ProportionalAt Q x
    · exact Or.inl hprop
    right
    obtain ⟨hα, hA, hgrad⟩ := hnd
    have hg1 : normG Q x 1 ≠ 0 := by
      have h1 := hgrad 1 (by decide)
      rw [eval_clearedGradX Q (lagW3 1) x hα] at h1
      exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul h1)) hA
    simp only [Ω, Ωs, map_mul] at hx
    have hxs := left_ne_zero_of_mul hx
    have hxq := right_ne_zero_of_mul hx
    have hq0_ne : p0WeightTwo Q x ≠ 0 := p0WeightTwo_ne_zero hα hA hxq
    have hx0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hxs)))
    have hx1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hxs)))
    have hx2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hxs))
    have hx5 := right_ne_zero_of_mul (left_ne_zero_of_mul hxs)
    have hx6 := right_ne_zero_of_mul hxs
    have hJac_q : ∀ c i, PowerSeries.coeff 1
        (gaugeFaceSer (normG Q x 1) (p0WeightTwo Q x) (normG Q x 1)
          (d0FaceSer hMA h.hΔ hα hA hg1) c i) =
        jacLin (stratumJac 0 1 c) i := fun c i ↦ by
      have h1 := coeff_one_gaugeFaceSer (a := normG Q x 1) (b := p0WeightTwo Q x) (g := normG Q x 1)
        hg1 hq0_ne hg1 (p0WeightTwo Q x)
        (Ψ := d0FaceSer hMA h.hΔ hα hA hg1)
        (fun c' i' ↦ by
          rw [coeff_one_d0FaceSer, d0Jac_of_core_or_w02 h (Or.inr hW02) hα hA c']) c i
      have hqg : p0WeightTwo Q x * normG Q x 1 / (normG Q x 1 * p0WeightTwo Q x) = (1 : K) := by
        field_simp [hq0_ne, hg1]
      simpa only [hqg] using h1
    have hInactive : ∀ i ∈ ({0, 1, 3, 5, 6} : Finset (Fin 7)),
        gaugeHessian (normG Q x 1) (p0WeightTwo Q x) (normG Q x 1) (lowHess Q x) i i = 0 := fun i hi ↦ by
      unfold gaugeHessian; rw [hLowInactive x hα hA i hi, mul_zero]
    have hW2_ne : d0Wronskian7 Q x 2 ≠ 0 := by
      apply d0Wronskian7_ne_zero_of_normal_ne_zero
      rw [rationalNormal_low7_eq hMA h.hΔ hα hA 2, fam0Free_val_eq.2.2.1]; exact hq0_ne
    have hHkill := local_gauge_kills_hess hMA hC h.hΔ hα hA hg1 (Or.inr rfl)
      hg1 hq0_ne hg1 hJac_q hInactive
      (hΩ0_alive x hx0)
      (hSlot1.imp id fun f ↦ f x hx1)
      (hSlot2.imp id fun f ↦ f x hx2)
      (hSlot5.imp id fun f ↦ f x hx5)
      (hSlot6.imp id fun f ↦ f x hx6)
      (fun _ ↦ hW2_ne)
      hprop
    rw [gaugeHessian_mixed_zero_iff (normG Q x 1) hq0_ne hg1 (lowHess Q x)] at hHkill
    exact (lowHess_mixed_zero_iff_lagHessZeroAt hMA h.hΔ h.hα hg0 hg2 hg3 hα hA).mp hHkill

end MasterDichotomy

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1Dom0Local

end
