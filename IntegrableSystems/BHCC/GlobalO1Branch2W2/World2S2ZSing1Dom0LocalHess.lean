/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0LocalGauge
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0Reg

/-!
# Graded Power-Series Jets & Exact Lower Hessian Bridge for `O1SingCell1` (`core` & `w02`)

Connects the localized power-series face maps `d0FaceSer` / `gaugeFaceSer` to the exact
lower Hessian `lowHess Q x` and proves:
1. Every coefficient `PowerSeries.coeff n` of `d0SrcToSer` and `sourceChange a b (d0SrcToSer ...)`
   is homogeneous of degree `n` (`isHomogeneous_coeff_sourceChange`), giving both scalar constant
   terms and homogeneous degree-1 linear multipliers `coeff 1 U_c` automatically.
2. Exact 2-jet `coeff_two_d0FaceSer` (`= upperQuad (lowHess Q x) c i`), vanishing of higher direct
   jets (`coeff_ge_two_d0FaceSer_direct`, `coeff_three_gaugeFaceSer_direct`), and shared cubic `l₁`
   jet (`coeff_three_gaugeFaceSer_lag_one_shared`).
3. Symmetry, inactive-diagonal vanishing (`lowHess_diag_zero_of_nu_zero`), dead-slot column
   vanishing (`lowHess_col_zero_of_wronskian_zero`), and the exact equivalence
   `lowHess_mixed_zero_iff_lagHessZeroAt` relating `(lowHess Q x 4 5, 4 6, 5 6) = 0` to
   `Sing1Dom0Bridge.LagHessZeroAt Q x`.
4. `centeredChange` preservation helpers (`IsMultiaffine`, absent variables, `eval 0`, linear
   independence).
-/

@[expose] public section

set_option maxHeartbeats 800000
set_option maxRecDepth 2000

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

/-! ## Section 0. Basic Partial-Derivative Helpers -/

section PderivHelpers

theorem pderiv_comm_local {σ : Type*} [DecidableEq σ] (i j : σ) (P : MvPolynomial σ K) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k ih =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, ih]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · subst hik hjk; simp [Pi.single_eq_same]
    · subst hik; simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hjk)]; ring
    · subst hjk; simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hik)]; ring
    · simp [Pi.single_eq_of_ne (Ne.symm hik), Pi.single_eq_of_ne (Ne.symm hjk)]

theorem pderiv_pderiv_eq_zero_of_deg_le_one {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {i : σ} (hdeg : P.degreeOf i ≤ 1) :
    pderiv i (pderiv i P) = 0 := by
  ext m
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]
  have hlt : P.degreeOf i < ((m + Finsupp.single i 1 + Finsupp.single i 1 : σ →₀ ℕ) i) := by
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
  have hnot : m + Finsupp.single i 1 + Finsupp.single i 1 ∉ P.support := fun hs ↦
    not_lt_of_ge (MvPolynomial.le_degreeOf_of_mem_support i hs) hlt
  rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul, zero_mul]

end PderivHelpers

/-! ## Section 1. Graded Homogeneity of `d0PolyToSer`, `d0SrcToSer`, and `sourceChange` -/

section GradedSeries

/-- Every Taylor coefficient `coeff n (d0PolyToSer x P)` is homogeneous of degree `n`. -/
theorem isHomogeneous_coeff_d0PolyToSer (x : Fin 4 → K) (P : D0Ring K) (n : ℕ) :
    (PowerSeries.coeff n (d0PolyToSer x P)).IsHomogeneous n := by
  induction P using MvPolynomial.induction_on generalizing n with
  | C a =>
    rw [d0PolyToSer, aeval_C, IsScalarTower.algebraMap_apply K (D0Ring K) (Ser (Fin 11) K),
      PowerSeries.algebraMap_eq, MvPolynomial.algebraMap_eq, PowerSeries.coeff_C]
    split_ifs with hn
    · subst hn; exact MvPolynomial.isHomogeneous_C (σ := Fin 11) a
    · exact MvPolynomial.isHomogeneous_zero (Fin 11) K n
  | add p q hp hq =>
    rw [map_add, map_add]; exact (hp n).add (hq n)
  | mul_X p j ih =>
    rw [map_mul]
    have hXj : d0PolyToSer x (X j) =
        PowerSeries.C (C (d0BasePt x j)) + PowerSeries.C (X j) * PowerSeries.X := by
      simp [d0PolyToSer]
    rw [hXj, mul_add, map_add, PowerSeries.coeff_mul_C]
    refine ((ih n).mul (MvPolynomial.isHomogeneous_C (σ := Fin 11) (d0BasePt x j))).add ?_
    cases n with
    | zero =>
      rw [show d0PolyToSer x p * (PowerSeries.C (X j) * PowerSeries.X) =
        (d0PolyToSer x p * PowerSeries.C (X j)) * PowerSeries.X by ring,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, mul_zero]
      exact MvPolynomial.isHomogeneous_zero (Fin 11) K 0
    | succ m =>
      rw [show d0PolyToSer x p * (PowerSeries.C (X j) * PowerSeries.X) =
        (d0PolyToSer x p * PowerSeries.C (X j)) * PowerSeries.X by ring,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C]
      exact (ih m).mul (MvPolynomial.isHomogeneous_X K j)

/-- Every Taylor coefficient `coeff n (d0SrcToSer ... z)` is homogeneous of degree `n`. -/
theorem isHomogeneous_coeff_d0SrcToSer [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (z : D0SrcLoc Q x) (n : ℕ) :
    (PowerSeries.coeff n (d0SrcToSer hMA hΔ hα hA hg1 z)).IsHomogeneous n := by
  obtain ⟨⟨P, ⟨_, k, rfl⟩⟩, hPz⟩ := IsLocalization.surj (Submonoid.powers (d0SrcDen Q x)) z
  have hmul : d0SrcToSer hMA hΔ hα hA hg1 z * d0PolyToSer x (d0SrcDen Q x ^ k) =
      d0PolyToSer x P := by
    have hL (R : D0Ring K) : d0SrcToSer hMA hΔ hα hA hg1 (algebraMap (D0Ring K) (D0SrcLoc Q x) R) =
        d0PolyToSer x R := IsLocalization.lift_eq _ R
    have h1 := congrArg (d0SrcToSer hMA hΔ hα hA hg1) hPz
    rw [map_mul, hL, hL] at h1
    exact h1
  set c0 : K := eval (d0BasePt x) (d0SrcDen Q x ^ k)
  have hc0_ne : c0 ≠ 0 := by
    dsimp only [c0]; rw [map_pow]
    exact pow_ne_zero k (eval_d0BasePt_d0SrcDen_ne_zero hMA hΔ hα hA hg1)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcn := congrArg (PowerSeries.coeff n) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (d0SrcToSer hMA hΔ hα hA hg1 z) *
        PowerSeries.coeff b (d0PolyToSer x (d0SrcDen Q x ^ k))),
      Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_d0PolyToSer] at hcn
    have hsum_hom : (∑ m ∈ Finset.range n,
        PowerSeries.coeff m (d0SrcToSer hMA hΔ hα hA hg1 z) *
          PowerSeries.coeff (n - m) (d0PolyToSer x (d0SrcDen Q x ^ k))).IsHomogeneous n := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hhom := (ih m hm_lt).mul (isHomogeneous_coeff_d0PolyToSer x (d0SrcDen Q x ^ k) (n - m))
      rwa [Nat.add_sub_of_le (le_of_lt hm_lt)] at hhom
    have hprod_hom : (PowerSeries.coeff n (d0SrcToSer hMA hΔ hα hA hg1 z) * C c0).IsHomogeneous n := by
      have heq : PowerSeries.coeff n (d0SrcToSer hMA hΔ hα hA hg1 z) * C c0 =
          PowerSeries.coeff n (d0PolyToSer x P) -
            ∑ m ∈ Finset.range n,
              PowerSeries.coeff m (d0SrcToSer hMA hΔ hα hA hg1 z) *
                PowerSeries.coeff (n - m) (d0PolyToSer x (d0SrcDen Q x ^ k)) := by
        linear_combination hcn
      rw [heq]
      exact (isHomogeneous_coeff_d0PolyToSer x P n).sub hsum_hom
    have heq2 : PowerSeries.coeff n (d0SrcToSer hMA hΔ hα hA hg1 z) =
        C c0⁻¹ * (PowerSeries.coeff n (d0SrcToSer hMA hΔ hα hA hg1 z) * C c0) := by
      rw [mul_comm (PowerSeries.coeff n _), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0_ne,
        map_one, one_mul]
    rw [heq2]
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (σ := Fin 11) c0⁻¹).mul hprod_hom

/-- Diagonal source scaling preserves homogeneity of every polynomial. -/
theorem isHomogeneous_aeval_sourceScale (a b : K) {P : D0Ring K} {n : ℕ}
    (hP : P.IsHomogeneous n) :
    (aeval (fun j : Fin 11 ↦ C (sourceScale a b j) * X j) P).IsHomogeneous n := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hdeg : Finsupp.degree s = n := by
    have h := hP (MvPolynomial.mem_support_iff.mp hs)
    simpa only [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Pi.one_apply,
      smul_eq_mul, mul_one] using h
  rw [MvPolynomial.monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
  have hprod : aeval (fun j : Fin 11 ↦ C (sourceScale a b j) * X j)
      (s.prod fun j e ↦ (X j : D0Ring K) ^ e) =
      C (s.prod fun j e ↦ sourceScale a b j ^ e) * (s.prod fun j e ↦ (X j : D0Ring K) ^ e) := by
    simp only [Finsupp.prod, map_prod, map_pow, aeval_X, mul_pow, Finset.prod_mul_distrib]
  rw [hprod, ← mul_assoc, ← map_mul, ← MvPolynomial.monomial_eq]
  exact MvPolynomial.isHomogeneous_monomial (R := K) _ hdeg

/-- `sourceChange a b` preserves homogeneity of every series coefficient. -/
theorem isHomogeneous_coeff_sourceChange (a b : K) {s : Ser (Fin 11) K} {n : ℕ}
    (hs : (PowerSeries.coeff n s).IsHomogeneous n) :
    (PowerSeries.coeff n (sourceChange a b s)).IsHomogeneous n := by
  change (PowerSeries.coeff n (PowerSeries.map (aeval (fun j : Fin 11 ↦ C (sourceScale a b j) * X j)).toRingHom s)).IsHomogeneous n
  rw [PowerSeries.coeff_map]
  exact isHomogeneous_aeval_sourceScale a b hs

/-- Constant term of `sourceChange a b (d0SrcToSer ... z)` is the scalar `C (d0SrcAtBase ... z)`. -/
theorem constantCoeff_sourceChange_d0SrcToSer [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (a b : K) (z : D0SrcLoc Q x) :
    PowerSeries.constantCoeff (sourceChange a b (d0SrcToSer hMA hΔ hα hA hg1 z)) =
      C (d0SrcAtBase hMA hΔ hα hA hg1 z) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change PowerSeries.coeff 0
    (PowerSeries.map (aeval (fun j : Fin 11 ↦ C (sourceScale a b j) * X j)).toRingHom
      (d0SrcToSer hMA hΔ hα hA hg1 z)) = _
  rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_d0SrcToSer]
  simp [MvPolynomial.algebraMap_eq]

/-- A gauged multiplier from `exists_gauged_multiplier` has scalar constant term and
homogeneous degree-1 first Taylor coefficient. -/
theorem exists_gauged_multiplier_graded [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hC : Consistent5 (polyFn Q)) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg1 : normG Q x 1 ≠ 0)
    {d A B : MvPolynomial (Fin 7) K} (hcop : IsRelPrime A B)
    (hAd : upA7 Q x = d * A) (hBd : upB7 Q x = d * B)
    {a b g : K} (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0)
    (c : Fin 4) (hnd : aeval (d0UpCoord Q x c) d ≠ 0)
    (hnd0 : aeval (d0UpCoord Q x 0) d ≠ 0) :
    ∃ (U : Ser (Fin 11) K) (lam : K),
      PowerSeries.constantCoeff U = C lam ∧
      (PowerSeries.coeff 1 U).IsHomogeneous 1 ∧
      aeval (R := K) (gaugeFaceSer a b g (d0FaceSer (Q := Q) (x := x) hMA hΔ hα hA hg1) c)
          (centeredChange (uUp Q x) (targetScale a b g) (targetScale_ne_zero ha hb hg) A) =
        U * aeval (R := K) (gaugeFaceSer a b g (d0FaceSer (Q := Q) (x := x) hMA hΔ hα hA hg1) 0)
          (centeredChange (uUp Q x) (targetScale a b g) (targetScale_ne_zero ha hb hg) A) ∧
      aeval (R := K) (gaugeFaceSer a b g (d0FaceSer (Q := Q) (x := x) hMA hΔ hα hA hg1) c)
          (centeredChange (uUp Q x) (targetScale a b g) (targetScale_ne_zero ha hb hg) B) =
        U * aeval (R := K) (gaugeFaceSer a b g (d0FaceSer (Q := Q) (x := x) hMA hΔ hα hA hg1) 0)
          (centeredChange (uUp Q x) (targetScale a b g) (targetScale_ne_zero ha hb hg) B) := by
  obtain ⟨u, huA, huB⟩ := d0_factor_of_nondead hMA hC hΔ hα hA hg1 hcop hAd hBd c hnd hnd0
  refine ⟨sourceChange a b (d0SrcToSer hMA hΔ hα hA hg1 u), d0SrcAtBase hMA hΔ hα hA hg1 u,
    constantCoeff_sourceChange_d0SrcToSer hMA hΔ hα hA hg1 a b u,
    isHomogeneous_coeff_sourceChange a b (isHomogeneous_coeff_d0SrcToSer hMA hΔ hα hA hg1 u 1),
    ?_, ?_⟩
  · simp only [aeval_centered_gauge hMA hΔ hα hA hg1 ha hb hg]; rw [huA, map_mul, map_mul]
  · simp only [aeval_centered_gauge hMA hΔ hα hA hg1 ha hb hg]; rw [huB, map_mul, map_mul]

end GradedSeries

/-! ## Section 2. Exact Lower Hessian `lowHess Q x` & Series 2-Jet / 3-Jet -/

section LowerHessian

/-- Exact unnormalized 7×7 symmetric lower Hessian of the rational solve `-lowB7 / lowA7`
at `uLow x`. -/
def lowHess (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (i j : Fin 7) : K :=
  (-(eval (uLow x) (pderiv i (pderiv j (lowB7 Q x))) +
    x4Val Q x * eval (uLow x) (pderiv i (pderiv j (lowA7 Q x))) +
    rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) i * eval (uLow x) (pderiv j (lowA7 Q x)) +
    rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) j * eval (uLow x) (pderiv i (lowA7 Q x)))) /
    eval (uLow x) (lowA7 Q x)

theorem lowHess_symm (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (i j : Fin 7) :
    lowHess Q x i j = lowHess Q x j i := by
  unfold lowHess
  rw [pderiv_comm_local i j (lowB7 Q x), pderiv_comm_local i j (lowA7 Q x)]
  ring

theorem lowHess_diag_zero_of_nu_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (i : Fin 7)
    (hν : rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) i = 0) :
    lowHess Q x i i = 0 := by
  have hpB : pderiv i (pderiv i (lowB7 Q x)) = 0 :=
    pderiv_pderiv_eq_zero_of_deg_le_one (degreeOf_lowB7_le_one hMA x i)
  have hpA : pderiv i (pderiv i (lowA7 Q x)) = 0 :=
    pderiv_pderiv_eq_zero_of_deg_le_one (degreeOf_lowA7_le_one hMA x i)
  unfold lowHess
  simp [hpB, hpA, hν]

/-- If slot `k : Fin 7` is dead on `Fam₀_x` (`d0Wronskian7 Q x k = 0`), then column `k` of
`lowHess Q x` vanishes identically! -/
theorem lowHess_col_zero_of_wronskian_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (k : Fin 7) (hW : d0Wronskian7 Q x k = 0) (i : Fin 7) :
    lowHess Q x i k = 0 := by
  have hA0 : eval (uLow x) (lowA7 Q x) ≠ 0 := by rw [eval_uLow_lowA7 hMA]; exact hA
  have hBadd := eval_uLow_lowB7_add hMA hΔ hα
  have hνk : rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) k = 0 := by
    unfold rationalNormal
    have hWev : eval (uLow x) (d0Wronskian7 Q x k) = 0 := by rw [hW, map_zero]
    unfold d0Wronskian7 at hWev
    simp only [map_sub, map_mul, map_neg] at hWev ⊢
    rw [show eval (uLow x) (lowA7 Q x) * -eval (uLow x) (pderiv k (lowB7 Q x)) -
      -eval (uLow x) (lowB7 Q x) * eval (uLow x) (pderiv k (lowA7 Q x)) = 0 from by
        linear_combination hWev, zero_div]
  have hWk_ev : eval (uLow x) (pderiv k (lowB7 Q x)) + x4Val Q x * eval (uLow x) (pderiv k (lowA7 Q x)) = 0 := by
    have hWev : eval (uLow x) (d0Wronskian7 Q x k) = 0 := by rw [hW, map_zero]
    unfold d0Wronskian7 at hWev
    simp only [map_sub, map_mul, map_neg] at hWev
    apply mul_left_cancel₀ hA0
    linear_combination -hWev + eval (uLow x) (pderiv k (lowA7 Q x)) * hBadd
  have hpd := congrArg (fun P ↦ eval (uLow x) (pderiv i P)) hW
  rw [map_zero, map_zero] at hpd
  unfold d0Wronskian7 at hpd
  rw [map_sub, Derivation.leibniz, Derivation.leibniz, map_sub, map_add, map_add] at hpd
  simp only [smul_eq_mul, map_mul, map_neg] at hpd
  have hνi : eval (uLow x) (lowA7 Q x) * rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) i =
      -(eval (uLow x) (pderiv i (lowB7 Q x)) + x4Val Q x * eval (uLow x) (pderiv i (lowA7 Q x))) := by
    unfold rationalNormal
    simp only [map_neg]
    field_simp [hA0]
    linear_combination eval (uLow x) (pderiv i (lowA7 Q x)) * hBadd
  have hnum : eval (uLow x) (pderiv i (pderiv k (lowB7 Q x))) +
      x4Val Q x * eval (uLow x) (pderiv i (pderiv k (lowA7 Q x))) +
      rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) i * eval (uLow x) (pderiv k (lowA7 Q x)) +
      rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) k * eval (uLow x) (pderiv i (lowA7 Q x)) = 0 := by
    rw [hνk, zero_mul, add_zero]
    apply mul_left_cancel₀ hA0
    rw [mul_zero]
    linear_combination -hpd + eval (uLow x) (pderiv i (pderiv k (lowA7 Q x))) * hBadd -
      eval (uLow x) (pderiv i (lowA7 Q x)) * hWk_ev +
      eval (uLow x) (pderiv k (lowA7 Q x)) * hνi
  unfold lowHess
  rw [hnum, neg_zero, zero_div]

/-- Exact 2-jet identity for `d0PolyToSer x P` (doubled to avoid `2⁻¹` during induction):
`C 2 * coeff 2 (d0PolyToSer x P) = ∑ a, ∑ b, C (∂_a ∂_b P (d0BasePt x)) * X a * X b`. -/
theorem coeff_two_d0PolyToSer_mul_two (x : Fin 4 → K) (P : D0Ring K) :
    C (2 : K) * PowerSeries.coeff 2 (d0PolyToSer x P) =
      ∑ a : Fin 11, ∑ b : Fin 11,
        C (eval (d0BasePt x) (pderiv a (pderiv b P))) * X a * X b := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [d0PolyToSer, aeval_C, IsScalarTower.algebraMap_apply K (D0Ring K) (Ser (Fin 11) K),
      PowerSeries.algebraMap_eq, MvPolynomial.algebraMap_eq, PowerSeries.coeff_C,
      ite_eq_right (by decide : (2 : ℕ) ≠ 0), mul_zero]
    symm; exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by simp
  | add p q hp hq =>
    rw [map_add, map_add, mul_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [map_add, map_add, map_add, map_add]; ring
  | mul_X p j ih =>
    have hXj : d0PolyToSer x (X j) =
        PowerSeries.C (C (d0BasePt x j)) + PowerSeries.C (X j) * PowerSeries.X := by
      simp [d0PolyToSer]
    have hc2 : PowerSeries.coeff 2 (d0PolyToSer x (p * X j)) =
        PowerSeries.coeff 2 (d0PolyToSer x p) * C (d0BasePt x j) +
        PowerSeries.coeff 1 (d0PolyToSer x p) * X j := by
      rw [map_mul, hXj, mul_add, map_add, PowerSeries.coeff_mul_C]
      congr 1
      rw [show d0PolyToSer x p * (PowerSeries.C (X j) * PowerSeries.X) =
        (d0PolyToSer x p * PowerSeries.C (X j)) * PowerSeries.X by ring,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C]
    rw [hc2, mul_add, ← mul_assoc, ih, coeff_one_d0PolyToSer]
    have hrhs : ∀ a b : Fin 11,
        C (eval (d0BasePt x) (pderiv a (pderiv b (p * X j)))) * X a * X b =
        C (eval (d0BasePt x) (pderiv a (pderiv b p))) * X a * X b * C (d0BasePt x j) +
        (if b = j then C (eval (d0BasePt x) (pderiv a p)) * X a * X j else 0) +
        (if a = j then C (eval (d0BasePt x) (pderiv b p)) * X j * X b else 0) := by
      intro a b
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
        Pi.single_apply, eq_comm (a := j)]
      by_cases ha : a = j <;> by_cases hb : b = j
      · subst ha hb; simp; ring
      · subst ha; simp [hb]; ring
      · subst hb; simp [ha]; ring
      · simp [ha, hb]; ring
    simp_rw [hrhs, Finset.sum_add_distrib]
    have hS1 : (∑ a : Fin 11, ∑ b : Fin 11,
        C (eval (d0BasePt x) (pderiv a (pderiv b p))) * X a * X b * C (d0BasePt x j)) =
        (∑ a : Fin 11, ∑ b : Fin 11,
          C (eval (d0BasePt x) (pderiv a (pderiv b p))) * X a * X b) * C (d0BasePt x j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_mul]
    have hS2 : (∑ a : Fin 11, ∑ b : Fin 11,
        if b = j then C (eval (d0BasePt x) (pderiv a p)) * X a * X j else 0) =
        linForm (fun a ↦ eval (d0BasePt x) (pderiv a p)) * X j := by
      unfold linForm; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.sum_ite_eq' Finset.univ j]; simp
    have hS3 : (∑ a : Fin 11, ∑ b : Fin 11,
        if a = j then C (eval (d0BasePt x) (pderiv b p)) * X j * X b else 0) =
        linForm (fun b ↦ eval (d0BasePt x) (pderiv b p)) * X j := by
      rw [Finset.sum_comm]; unfold linForm; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ by
        rw [Finset.sum_ite_eq' Finset.univ j]; simp [mul_comm, mul_left_comm]
    rw [hS1, hS2, hS3, show (C (2 : K) : D0Ring K) = 2 from map_ofNat C 2]
    ring

/-- Doubled symmetric `lowerQuad` equals the full `Fin 7 × Fin 7` double sum. -/
theorem two_mul_lowerQuad [CharZero K] (H : Fin 7 → Fin 7 → K) (hSym : ∀ i j, H i j = H j i)
    (m : Fin 4) :
    C (2 : K) * lowerQuad H m =
      ∑ i : Fin 7, ∑ j : Fin 7, C (H i j) * X (lowVarIdx m i) * X (lowVarIdx m j) := by
  have h2z : (2 : K) ≠ 0 := two_ne_zero
  have h2 : (C (2 : K) : D0Ring K) = 2 := map_ofNat C 2
  unfold lowerQuad
  set y : Fin 7 → D0Ring K := fun i ↦ X (lowVarIdx m i)
  change C (2 : K) * (∑ i : Fin 7, ∑ j : Fin 7,
      if i < j then C (H i j) * y i * y j
      else if i = j then C (H i i / 2) * y i ^ 2 else 0) =
    ∑ i : Fin 7, ∑ j : Fin 7, C (H i j) * y i * y j
  have hswap : (∑ i : Fin 7, ∑ j : Fin 7, if j < i then C (H i j) * y i * y j else 0) =
      ∑ i : Fin 7, ∑ j : Fin 7, if i < j then C (H i j) * y i * y j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, hSym j i]; ring
    · simp only [hij, ↓reduceIte]
  have hrhs : (∑ i : Fin 7, ∑ j : Fin 7, C (H i j) * y i * y j) =
      (∑ i : Fin 7, ∑ j : Fin 7, if i < j then C (H i j) * y i * y j else 0) +
      (∑ i : Fin 7, ∑ j : Fin 7, if j < i then C (H i j) * y i * y j else 0) +
      (∑ i : Fin 7, ∑ j : Fin 7, if i = j then C (H i j) * y i * y j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hlt | heq | hgt
    · simp only [hlt, not_lt_of_gt hlt, ne_of_lt hlt, ↓reduceIte, add_zero]
    · subst heq; simp only [lt_irrefl, ↓reduceIte, zero_add]
    · simp only [hgt, not_lt_of_gt hgt, ne_of_gt hgt, ↓reduceIte, zero_add, add_zero]
  rw [hrhs, hswap, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hlt : i < j
  · simp only [hlt, ne_of_lt hlt, ↓reduceIte, add_zero, h2, two_mul]
  · by_cases heq : i = j
    · subst heq
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ h2z, sq, mul_assoc]
    · simp only [hlt, heq, ↓reduceIte, mul_zero, add_zero]

/-- Direct coordinates (`i < 4`) of `d0FaceSer` have vanishing Taylor coefficients of order `k ≥ 2`. -/
theorem coeff_ge_two_d0FaceSer_direct [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (c : Fin 4) (i : Fin 4) (k : ℕ) (hk : 2 ≤ k) :
    PowerSeries.coeff k (d0FaceSer hMA hΔ hα hA hg1 c (Fin.castAdd 3 i)) = 0 := by
  have hlt : (Fin.castAdd 3 i : Fin 7).val < 4 := i.isLt
  rw [d0FaceSer, map_sub, PowerSeries.coeff_C, ite_eq_right (by omega), sub_zero]
  simp only [d0UpLoc, aeval_X, hlt, ↓reduceDIte, d0SrcToSer, awayLiftAlgHom_algebraMap]
  have hser : d0PolyToSer x (X (upDirectIdx c ⟨(Fin.castAdd 3 i : Fin 7).val, hlt⟩)) =
      PowerSeries.C (C (d0BasePt x (upDirectIdx c ⟨(Fin.castAdd 3 i : Fin 7).val, hlt⟩))) +
        PowerSeries.C (X (upDirectIdx c ⟨(Fin.castAdd 3 i : Fin 7).val, hlt⟩)) * PowerSeries.X := by
    simp [d0PolyToSer]
  rw [hser, map_add, PowerSeries.coeff_C, ite_eq_right (by omega), zero_add]
  cases k with
  | zero => omega
  | succ m =>
    rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C, ite_eq_right (by omega)]

/-- Direct coordinates (`i < 4`) of `gaugeFaceSer` have vanishing cubic Taylor coefficients. -/
theorem coeff_three_gaugeFaceSer_direct [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (a b g : K) (c : Fin 4) (i : Fin 4) :
    PowerSeries.coeff 3 (gaugeFaceSer a b g (d0FaceSer hMA hΔ hα hA hg1) c (Fin.castAdd 3 i)) = 0 := by
  rw [gaugeFaceSer, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    coeff_ge_two_d0FaceSer_direct hMA hΔ hα hA hg1 c i 3 (by omega), map_zero, mul_zero]

/-- Shared cubic `l₁` jet across faces 2, 3, 4 after gauge. -/
theorem coeff_three_gaugeFaceSer_lag_one_shared [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (a b g : K) {c d : Fin 4} (hc : c ≠ 0) (hd : d ≠ 0) :
    PowerSeries.coeff 3 (gaugeFaceSer a b g (d0FaceSer hMA hΔ hα hA hg1) c 4) =
      PowerSeries.coeff 3 (gaugeFaceSer a b g (d0FaceSer hMA hΔ hα hA hg1) d 4) := by
  rw [gaugeFaceSer, gaugeFaceSer, d0FaceSer_lag_one_shared hMA hΔ hα hA hg1 hc hd]

/-- Exact 2-jet of `d0FaceSer`: `coeff 2 (d0FaceSer ... c i) = upperQuad (lowHess Q x) c i`! -/
theorem coeff_two_d0FaceSer [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (c : Fin 4) (i : Fin 7) :
    PowerSeries.coeff 2 (d0FaceSer hMA hΔ hα hA hg1 c i) = upperQuad (lowHess Q x) c i := by
  by_cases hi : i.val < 4
  · have hcast : i = Fin.castAdd 3 ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hcast, coeff_ge_two_d0FaceSer_direct hMA hΔ hα hA hg1 c ⟨i.val, hi⟩ 2 (le_refl 2)]
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  · set k : Fin 3 := ⟨i.val - 4, by omega⟩
    set m := upSolveFace c k
    have hik : i = Fin.natAdd 4 k := Fin.ext (by dsimp [k]; omega)
    have hupper : upperQuad (lowHess Q x) c i = lowerQuad (lowHess Q x) m := by
      dsimp only [m, k]
      fin_cases i
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · rfl
      · rfl
      · rfl
    rw [hupper, d0FaceSer, map_sub, PowerSeries.coeff_C, ite_eq_right (by decide : (2 : ℕ) ≠ 0),
      sub_zero]
    simp only [d0UpLoc, aeval_X, hi, ↓reduceDIte]
    set z := d0SrcToSer hMA hΔ hα hA hg1
      (algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx m) (lowB7 Q x)) *
        regularInv (d0Src_lowA7_isUnit Q x m))
    have hmul : d0PolyToSer x (rename (lowVarIdx m) (lowA7 Q x)) * z =
        d0PolyToSer x (-rename (lowVarIdx m) (lowB7 Q x)) := by
      have h1 : algebraMap (D0Ring K) (D0SrcLoc Q x) (rename (lowVarIdx m) (lowA7 Q x)) *
          (algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx m) (lowB7 Q x)) *
            regularInv (d0Src_lowA7_isUnit Q x m)) =
          algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx m) (lowB7 Q x)) := by
        have hinv := mul_regularInv (d0Src_lowA7_isUnit Q x m)
        linear_combination algebraMap (D0Ring K) (D0SrcLoc Q x) (-rename (lowVarIdx m) (lowB7 Q x)) * hinv
      have hL (R : D0Ring K) : d0SrcToSer hMA hΔ hα hA hg1 (algebraMap (D0Ring K) (D0SrcLoc Q x) R) =
          d0PolyToSer x R := IsLocalization.lift_eq _ R
      have h2 := congrArg (d0SrcToSer hMA hΔ hα hA hg1) h1
      rw [map_mul, hL, hL] at h2
      exact h2
    have hcz : PowerSeries.constantCoeff z = C (x4Val Q x) := by
      rw [constantCoeff_d0SrcToSer]
      have hup := d0SrcAtBase_d0UpLoc hMA hΔ hα hA hg1 c (X i)
      simp only [d0UpLoc, aeval_X, hi, ↓reduceDIte, eval_X] at hup
      have hup_val : uUp Q x i = x4Val Q x := by rw [hik]; exact uUp_lag_eq_x4Val hMA hΔ hα hA k
      rw [hup_val] at hup
      exact congrArg C hup
    have hc1z : PowerSeries.coeff 1 z = linForm (d0Jac Q x c i) := by
      have h1 := coeff_one_d0FaceSer hMA hΔ hα hA hg1 c i
      rw [d0FaceSer, map_sub, PowerSeries.coeff_C, ite_eq_right one_ne_zero, sub_zero] at h1
      simpa only [d0UpLoc, aeval_X, hi, ↓reduceDIte, z, m, k] using h1
    have hA_ev : eval (d0BasePt x) (rename (lowVarIdx m) (lowA7 Q x)) = eval (uLow x) (lowA7 Q x) := by
      rw [eval_rename, show d0BasePt x ∘ lowVarIdx m = uLow x from funext (uLow_eq_d0BasePt_lowVarIdx x m)]
    have hA_ne : eval (uLow x) (lowA7 Q x) ≠ 0 := by rw [eval_uLow_lowA7 hMA]; exact hA
    have hc2 := congrArg (PowerSeries.coeff 2) hmul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (d0PolyToSer x (rename (lowVarIdx m) (lowA7 Q x))) *
        PowerSeries.coeff b z),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hc2
    simp only [Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_d0PolyToSer, hA_ev, hcz] at hc2
    have h2A_ne : (C (2 : K) * C (eval (uLow x) (lowA7 Q x)) : D0Ring K) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr two_ne_zero) (C_ne_zero.mpr hA_ne)
    apply mul_left_cancel₀ h2A_ne
    rw [show C (2 : K) * C (eval (uLow x) (lowA7 Q x)) * PowerSeries.coeff 2 z =
        C (2 : K) * PowerSeries.coeff 2 (d0PolyToSer x (-rename (lowVarIdx m) (lowB7 Q x))) -
        C (2 : K) * PowerSeries.coeff 2 (d0PolyToSer x (rename (lowVarIdx m) (lowA7 Q x))) * C (x4Val Q x) -
        C (2 : K) * (PowerSeries.coeff 1 (d0PolyToSer x (rename (lowVarIdx m) (lowA7 Q x))) *
          PowerSeries.coeff 1 z) by linear_combination C (2 : K) * hc2]
    rw [coeff_two_d0PolyToSer_mul_two, coeff_two_d0PolyToSer_mul_two, coeff_one_d0PolyToSer, hc1z,
      mul_comm (C (2 : K)) (C (eval (uLow x) (lowA7 Q x))), mul_assoc,
      two_mul_lowerQuad (lowHess Q x) (lowHess_symm Q x) m]
    have hpd1 (P : MvPolynomial (Fin 7) K) (a : Fin 11) :
        eval (d0BasePt x) (pderiv a (rename (lowVarIdx m) P)) =
          match lowVarSlot m a with
          | some r => eval (uLow x) (pderiv r P)
          | none => 0 := by
      rw [pderiv_rename_sum, map_sum]
      cases hs : lowVarSlot m a with
      | none =>
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [(lowVarSlot_eq_none_iff m a).mp hs r]
      | some r =>
        rw [Finset.sum_eq_single r]
        · simp [(lowVarSlot_eq_some_iff m a r).mp hs, eval_rename,
            show d0BasePt x ∘ lowVarIdx m = uLow x from funext (uLow_eq_d0BasePt_lowVarIdx x m)]
        · intro b _ hbr
          have hne : lowVarIdx m b ≠ a := fun h ↦ hbr (lowVarIdx_injective m
            (h.trans ((lowVarSlot_eq_some_iff m a r).mp hs).symm))
          simp [hne]
        · intro hr; exact absurd (Finset.mem_univ r) hr
    have hpd2 (P : MvPolynomial (Fin 7) K) (a b : Fin 11) :
        eval (d0BasePt x) (pderiv a (pderiv b (rename (lowVarIdx m) P))) =
          match lowVarSlot m a, lowVarSlot m b with
          | some r, some s => eval (uLow x) (pderiv r (pderiv s P))
          | _, _ => 0 := by
      rw [pderiv_rename_sum (lowVarIdx m) P b]
      cases hsb : lowVarSlot m b with
      | none =>
        have hz : (∑ s : Fin 7, if lowVarIdx m s = b then rename (lowVarIdx m) (pderiv s P) else 0) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ by simp [(lowVarSlot_eq_none_iff m b).mp hsb s]
        rw [hz, map_zero, map_zero]; cases lowVarSlot m a <;> rfl
      | some s =>
        rw [Finset.sum_eq_single s]
        · rw [ite_eq_left ((lowVarSlot_eq_some_iff m b s).mp hsb), hpd1 (pderiv s P) a]
          cases lowVarSlot m a <;> rfl
        · intro t _ hts
          have hne : lowVarIdx m t ≠ b := fun h ↦ hts (lowVarIdx_injective m
            (h.trans ((lowVarSlot_eq_some_iff m b s).mp hsb).symm))
          simp [hne]
        · intro hs; exact absurd (Finset.mem_univ s) hs
    have hd0j (a : Fin 11) : d0Jac Q x c i a =
        match lowVarSlot m a with
        | some r => rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) r
        | none => 0 := by
      dsimp only [d0Jac, genericJac, m, k]
      fin_cases i
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · rfl
      · rfl
      · rfl
    have hsum1 (g : Fin 7 → D0Ring K) :
        (∑ a : Fin 11, match lowVarSlot m a with | some r => g r | none => 0) =
        ∑ r : Fin 7, g r := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (lowVarIdx m))) (fun a _ ha ↦ by
        cases hs : lowVarSlot m a with
        | none => rfl
        | some r =>
          exfalso; apply ha
          exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, (lowVarSlot_eq_some_iff m a r).mp hs⟩)]
      rw [Finset.sum_image (fun r _ s _ hrs ↦ lowVarIdx_injective m hrs)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [(lowVarSlot_eq_some_iff m (lowVarIdx m r) r).mpr rfl]
    have hsum2 (f : Fin 7 → Fin 7 → D0Ring K) :
        (∑ a : Fin 11, ∑ b : Fin 11,
          match lowVarSlot m a, lowVarSlot m b with
          | some r, some s => f r s
          | _, _ => 0) =
        ∑ r : Fin 7, ∑ s : Fin 7, f r s := by
      have hinner (a : Fin 11) :
          (∑ b : Fin 11, match lowVarSlot m a, lowVarSlot m b with
            | some r, some s => f r s
            | _, _ => 0) =
          match lowVarSlot m a with
          | some r => ∑ s : Fin 7, f r s
          | none => 0 := by
        cases lowVarSlot m a with
        | none => exact Finset.sum_eq_zero fun _ _ ↦ rfl
        | some r =>
          trans (∑ b : Fin 11, match lowVarSlot m b with | some s => f r s | none => 0)
          · exact Finset.sum_congr rfl fun b _ ↦ by cases lowVarSlot m b <;> rfl
          · exact hsum1 (f r)
      simp_rw [hinner]
      exact hsum1 (fun r ↦ ∑ s : Fin 7, f r s)
    have hT1 : (∑ a : Fin 11, ∑ b : Fin 11,
        C (eval (d0BasePt x) (pderiv a (pderiv b (-rename (lowVarIdx m) (lowB7 Q x))))) * X a * X b) =
        ∑ r : Fin 7, ∑ s : Fin 7,
          C (-eval (uLow x) (pderiv r (pderiv s (lowB7 Q x)))) * X (lowVarIdx m r) * X (lowVarIdx m s) := by
      rw [← hsum2]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show -rename (lowVarIdx m) (lowB7 Q x) = rename (lowVarIdx m) (-lowB7 Q x) by rw [map_neg],
        hpd2 (-lowB7 Q x) a b]
      cases hsa : lowVarSlot m a with
      | none => simp
      | some r =>
        cases hsb : lowVarSlot m b with
        | none => simp
        | some s =>
          rw [← (lowVarSlot_eq_some_iff m a r).mp hsa, ← (lowVarSlot_eq_some_iff m b s).mp hsb]
          simp [map_neg]
    have hT2 : (∑ a : Fin 11, ∑ b : Fin 11,
        C (eval (d0BasePt x) (pderiv a (pderiv b (rename (lowVarIdx m) (lowA7 Q x))))) * X a * X b) *
          C (x4Val Q x) =
        ∑ r : Fin 7, ∑ s : Fin 7,
          C (x4Val Q x * eval (uLow x) (pderiv r (pderiv s (lowA7 Q x)))) *
            X (lowVarIdx m r) * X (lowVarIdx m s) := by
      rw [Finset.sum_mul, ← hsum2]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hpd2 (lowA7 Q x) a b]
      cases hsa : lowVarSlot m a with
      | none => simp
      | some r =>
        cases hsb : lowVarSlot m b with
        | none => simp
        | some s =>
          rw [← (lowVarSlot_eq_some_iff m a r).mp hsa, ← (lowVarSlot_eq_some_iff m b s).mp hsb]
          simp only [map_mul]; ring
    have hlinA : linForm (fun a : Fin 11 ↦ eval (d0BasePt x) (pderiv a (rename (lowVarIdx m) (lowA7 Q x)))) =
        ∑ r : Fin 7, C (eval (uLow x) (pderiv r (lowA7 Q x))) * X (lowVarIdx m r) := by
      unfold linForm; rw [← hsum1]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only
      rw [hpd1 (lowA7 Q x) a]
      cases hsa : lowVarSlot m a with
      | none => simp
      | some r => rw [← (lowVarSlot_eq_some_iff m a r).mp hsa]
    have hlinZ : linForm (d0Jac Q x c i) =
        ∑ s : Fin 7, C (rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) s) * X (lowVarIdx m s) := by
      unfold linForm; rw [← hsum1]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hd0j a]
      cases hsa : lowVarSlot m a with
      | none => simp
      | some s => rw [← (lowVarSlot_eq_some_iff m a s).mp hsa]
    have hT3 : C (2 : K) * (linForm (fun a ↦ eval (d0BasePt x) (pderiv a (rename (lowVarIdx m) (lowA7 Q x)))) *
        linForm (d0Jac Q x c i)) =
        ∑ r : Fin 7, ∑ s : Fin 7,
          C (rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) r * eval (uLow x) (pderiv s (lowA7 Q x)) +
             rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) s * eval (uLow x) (pderiv r (lowA7 Q x))) *
            X (lowVarIdx m r) * X (lowVarIdx m s) := by
      rw [hlinA, hlinZ, Finset.sum_mul, Finset.mul_sum]
      have hsym_sum :
          (∑ r : Fin 7, ∑ s : Fin 7,
            C (rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) r * eval (uLow x) (pderiv s (lowA7 Q x))) *
              X (lowVarIdx m r) * X (lowVarIdx m s)) =
          ∑ r : Fin 7, ∑ s : Fin 7,
            C (eval (uLow x) (pderiv r (lowA7 Q x)) * rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) s) *
              X (lowVarIdx m r) * X (lowVarIdx m s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [mul_comm (rationalNormal _ _ _ s)]; ring
      have h2 : (C (2 : K) : D0Ring K) = 2 := map_ofNat C 2
      simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      rw [hsym_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [h2]; simp only [map_mul]; ring
    rw [hT1, hT2, hT3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    unfold lowHess
    have hcoeff : -eval (uLow x) (pderiv r (pderiv s (lowB7 Q x))) -
        x4Val Q x * eval (uLow x) (pderiv r (pderiv s (lowA7 Q x))) -
        (rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) r * eval (uLow x) (pderiv s (lowA7 Q x)) +
         rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) s * eval (uLow x) (pderiv r (lowA7 Q x))) =
        eval (uLow x) (lowA7 Q x) *
          ((-(eval (uLow x) (pderiv r (pderiv s (lowB7 Q x))) +
            x4Val Q x * eval (uLow x) (pderiv r (pderiv s (lowA7 Q x))) +
            rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) r * eval (uLow x) (pderiv s (lowA7 Q x)) +
            rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) s * eval (uLow x) (pderiv r (lowA7 Q x)))) /
            eval (uLow x) (lowA7 Q x)) := by
      field_simp [hA_ne]; ring
    have hC := congrArg (fun t : K ↦ (C t : D0Ring K) * X (lowVarIdx m r) * X (lowVarIdx m s)) hcoeff
    simp only [map_sub, map_mul] at hC
    rw [map_mul (C : K →+* D0Ring K) (x4Val Q x)]
    linear_combination hC

end LowerHessian

/-! ## Section 3. Exact Equivalence `lowHess_mixed_zero_iff_lagHessZeroAt` -/

section HessEquiv

/-- Weight map `NonTop4 → Fin 4` (`u ↦ weight u.1`). -/
private def weight4 (u : NonTop4) : Fin 4 :=
  ⟨Cube.weight u.1, (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u⟩

private theorem weight4_eq_three_iff (u : NonTop4) :
    weight4 u = 3 ↔ ∃ r : Fin 4, u = w3Sub r := by
  fin_cases u <;> decide

omit [Field K] in
private theorem wLowNonTop_eq_weight4 (x : Fin 4 → K) (u : NonTop4) :
    wLowNonTop (x 0) (x 1) (x 2) (x 3) u = x (weight4 u) := by
  fin_cases u <;> rfl

/-- Exact polynomial decomposition `Q = X top4V * rename Subtype.val (topASub Q) + rename Subtype.val (topBSub Q)`
for any multiaffine `Q : MvPolynomial (Vertex 4) K`. -/
theorem eq_topASub_topBSub [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    Q = X top4V * rename (Subtype.val : NonTop4 → Vertex 4) (topASub Q) +
        rename (Subtype.val : NonTop4 → Vertex 4) (topBSub Q) := by
  refine MvPolynomial.funext fun g ↦ ?_
  let gNon : NonTop4 → K := fun u ↦ g u.1
  have hg_eq : g = extTop4 gNon (g top4V) := by
    funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv, gNon]
  have hlin := eval_update_linear (hMA top4V) (extTop4 gNon 0) (g top4V)
  have hupd : update (extTop4 gNon 0) top4V (g top4V) = g := by
    rw [hg_eq]; funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
  have hupd0 : update (extTop4 gNon 0) top4V 0 = extTop4 gNon 0 := by
    funext v; unfold extTop4; by_cases hv : v = top4V <;> simp [hv]
  rw [hupd, eval_evalZeroVar, hupd0] at hlin
  rw [hlin, map_add, map_mul, eval_X, eval_rename, eval_rename]
  have hcomp : g ∘ (Subtype.val : NonTop4 → Vertex 4) = gNon := rfl
  rw [hcomp, eval_topASub_eq_eval_pderiv, eval_topBSub_eq_eval_killVarBT, eval_killVarBT, hupd0]
  ring

/-- `pderiv u.1 (rename Subtype.val P) = rename Subtype.val (pderiv u P)` for `u : NonTop4`. -/
private theorem pderiv_rename_nonTop4 (u : NonTop4) (P : MvPolynomial NonTop4 K) :
    pderiv u.1 (rename (Subtype.val : NonTop4 → Vertex 4) P) =
      rename (Subtype.val : NonTop4 → Vertex 4) (pderiv u P) := by
  rw [pderiv_rename_sum, Finset.sum_eq_single u]
  · simp
  · intro v _ hvu; simp [show v.1 ≠ u.1 from fun h ↦ hvu (Subtype.ext h)]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Exact second-derivative identity on `Fam₀`:
`∂_i ∂_j B_low(uLow x) + x4Val Q x * ∂_i ∂_j A_low(uLow x) = (∂_{fam0Free i} ∂_{fam0Free j} Q)(splitProfX Q x)`. -/
theorem eval_uLow_low_hess [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (i j : Fin 7) :
    eval (uLow x) (pderiv i (pderiv j (lowB7 Q x))) +
      x4Val Q x * eval (uLow x) (pderiv i (pderiv j (lowA7 Q x))) =
      eval (splitProfX Q x) (pderiv (fam0Free i).1 (pderiv (fam0Free j).1 Q)) := by
  have hprof : (fun u : NonTop4 ↦ eval (uLow x) (lowFam0Map x u)) =
      wLowNonTop (x 0) (x 1) (x 2) (x 3) := by
    funext u; dsimp only [lowFam0Map]
    cases hu : fam0FreeIdx u with
    | none => simp
    | some k =>
      have hk := (fam0FreeIdx_eq_some_iff u k).mp hu
      subst hk; simp [uLow]
  rw [lowB7, lowA7, pderiv_aeval_lowFam0Map, pderiv_aeval_lowFam0Map,
    pderiv_aeval_lowFam0Map, pderiv_aeval_lowFam0Map,
    Sing1W01Cancel.eval_aeval_eq, Sing1W01Cancel.eval_aeval_eq, hprof]
  have hQeq := eq_topASub_topBSub hMA
  have hpd : pderiv (fam0Free i).1 (pderiv (fam0Free j).1 Q) =
      X top4V * rename (Subtype.val : NonTop4 → Vertex 4) (pderiv (fam0Free i) (pderiv (fam0Free j) (topASub Q))) +
      rename (Subtype.val : NonTop4 → Vertex 4) (pderiv (fam0Free i) (pderiv (fam0Free j) (topBSub Q))) := by
    conv_lhs => rw [hQeq]
    rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (fam0Free j).2.symm, smul_zero,
      add_zero, smul_eq_mul, pderiv_rename_nonTop4, pderiv_rename_nonTop4,
      map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (fam0Free i).2.symm, smul_zero,
      add_zero, smul_eq_mul, pderiv_rename_nonTop4, pderiv_rename_nonTop4]
  rw [hpd, map_add, map_mul, eval_X, eval_rename, eval_rename]
  have htop : splitProfX Q x top4V = x4Val Q x := by
    rw [splitProfX_eq_weightFin5]; rfl
  have hsub : splitProfX Q x ∘ (Subtype.val : NonTop4 → Vertex 4) =
      wLowNonTop (x 0) (x 1) (x 2) (x 3) := by
    funext u; rw [Function.comp_apply, splitProfX_eq_weightFin5]
    fin_cases u <;> rfl
  rw [htop, hsub]; ring

/-- Differentiating a layered identity `PA * x4 + PB = 0` with respect to `x 3`. -/
private theorem pderiv3_layered_rel [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hα0 : allDegAlpha Q ≠ 0) (PA PB : MvPolynomial NonTop4 K)
    (hvan : ∀ y : Fin 4 → K, eval (midTriple y) (allDegAlpha Q) ≠ 0 →
      eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) PB +
        x4Val Q y * eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) PA = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    (∑ r : Fin 4,
      (eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub r) PB) +
       x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub r) PA))) +
    (-(eval x (pderiv 3 (rename (Fin.succ : Fin 3 → Fin 4) (allDegBeta Q))) +
       x4Val Q x * eval x (pderiv 3 (rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q)))) /
      eval (midTriple x) (allDegAlpha Q)) *
      eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) PA = 0 := by
  let α4 : MvPolynomial (Fin 4) K := rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q)
  let β4 : MvPolynomial (Fin 4) K := rename (Fin.succ : Fin 3 → Fin 4) (allDegBeta Q)
  have hα4_ne : α4 ≠ 0 := fun hz ↦
    hα0 (rename_injective Fin.succ (Fin.succ_injective _) (by simpa [α4] using hz))
  have hmid (y : Fin 4 → K) : y ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple y :=
    funext fun k ↦ by fin_cases k <;> rfl
  have hpoly0 : α4 * rename weight4 PB - β4 * rename weight4 PA = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4_ne fun y hy ↦ ?_
    have hyα : eval (midTriple y) (allDegAlpha Q) ≠ 0 := by
      simpa only [α4, eval_rename, hmid y] using hy
    have hvy := hvan y hyα
    simp only [α4, β4, map_sub, map_mul, eval_rename, hmid y]
    have hw : y ∘ weight4 = wLowNonTop (y 0) (y 1) (y 2) (y 3) :=
      funext fun u ↦ (wLowNonTop_eq_weight4 y u).symm
    rw [hw]
    have hx4 : eval (midTriple y) (allDegAlpha Q) * x4Val Q y = -eval (midTriple y) (allDegBeta Q) := by
      unfold x4Val; field_simp [hyα]
    linear_combination eval (midTriple y) (allDegAlpha Q) * hvy -
      eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) PA * hx4
  have hpd := congrArg (fun R ↦ eval x (pderiv 3 R)) hpoly0
  rw [map_zero, map_zero, map_sub, Derivation.leibniz, Derivation.leibniz,
    map_sub, map_add, map_add] at hpd
  simp only [smul_eq_mul, map_mul] at hpd
  have hw : x ∘ weight4 = wLowNonTop (x 0) (x 1) (x 2) (x 3) :=
    funext fun u ↦ (wLowNonTop_eq_weight4 x u).symm
  have hpd_w (P : MvPolynomial NonTop4 K) :
      eval x (pderiv 3 (rename weight4 P)) =
        ∑ r : Fin 4, eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub r) P) := by
    rw [pderiv_rename_sum, map_sum]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image w3Sub)) (fun u _ hu ↦ by
      have hne : weight4 u ≠ 3 := fun heq ↦ by
        obtain ⟨r, rfl⟩ := (weight4_eq_three_iff u).mp heq
        exact hu (Finset.mem_image_of_mem w3Sub (Finset.mem_univ r))
      simp [hne])]
    rw [Finset.sum_image (fun r _ s _ hrs ↦ by
      fin_cases r <;> fin_cases s <;> first | rfl | exact absurd hrs (by decide))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hw3 : weight4 (w3Sub r) = 3 := (weight4_eq_three_iff (w3Sub r)).mpr ⟨r, rfl⟩
    rw [ite_eq_left hw3, eval_rename, hw]
  rw [hpd_w PB, hpd_w PA] at hpd
  simp only [eval_rename, hw, hmid x, α4, β4] at hpd
  have hvx := hvan x hα
  have hx4 : eval (midTriple x) (allDegAlpha Q) * x4Val Q x = -eval (midTriple x) (allDegBeta Q) := by
    unfold x4Val; field_simp [hα]
  have hsum_add : (∑ r : Fin 4,
      (eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub r) PB) +
       x4Val Q x * eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub r) PA))) =
      (∑ r : Fin 4, eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub r) PB)) +
      x4Val Q x * (∑ r : Fin 4, eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub r) PA)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum_add]
  apply mul_left_cancel₀ hα
  rw [mul_zero]
  have hdiv : eval (midTriple x) (allDegAlpha Q) *
      (-(eval x (pderiv 3 (rename (Fin.succ : Fin 3 → Fin 4) (allDegBeta Q))) +
         x4Val Q x * eval x (pderiv 3 (rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q)))) /
        eval (midTriple x) (allDegAlpha Q)) =
      -(eval x (pderiv 3 (rename (Fin.succ : Fin 3 → Fin 4) (allDegBeta Q))) +
        x4Val Q x * eval x (pderiv 3 (rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q)))) :=
    mul_div_cancel₀ _ hα
  linear_combination hpd - eval x (pderiv 3 (rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q))) * hvx +
    (∑ r : Fin 4, eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub r) PA)) * hx4 +
    eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) PA * hdiv

/-- **Exact Lower-Hessian / `LagHessZeroAt` Equivalence:**
On `Sing {1}` (`clearedGradX Q (lagW3 r) = 0` for `r ∈ {0, 2, 3}`), at any `(α ≠ 0, A ≠ 0)` point `x`:
- `lowHess Q x 5 6 = -h23 / A`
- `lowHess Q x 4 5 = (h02 + h23) / A`
- `lowHess Q x 4 6 = (h03 + h23) / A`
and hence `(lowHess Q x 4 5 = 0 ∧ lowHess Q x 4 6 = 0 ∧ lowHess Q x 5 6 = 0) ↔ LagHessZeroAt Q x`! -/
theorem lowHess_mixed_zero_iff_lagHessZeroAt [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) (hα0 : allDegAlpha Q ≠ 0)
    (hg0 : clearedGradX Q (lagW3 0) = 0)
    (hg2 : clearedGradX Q (lagW3 2) = 0)
    (hg3 : clearedGradX Q (lagW3 3) = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) :
    (lowHess Q x 4 5 = 0 ∧ lowHess Q x 4 6 = 0 ∧ lowHess Q x 5 6 = 0) ↔ LagHessZeroAt Q x := by
  have hA0 : eval (uLow x) (lowA7 Q x) = eval x (allDegA Q) := eval_uLow_lowA7 hMA x
  have hprof : (fun u : NonTop4 ↦ eval (uLow x) (lowFam0Map x u)) =
      wLowNonTop (x 0) (x 1) (x 2) (x 3) := by
    funext u; dsimp only [lowFam0Map]
    cases hu : fam0FreeIdx u with
    | none => simp
    | some k =>
      have hk := (fam0FreeIdx_eq_some_iff u k).mp hu
      subst hk; simp [uLow]
  have hgrad_w3 (y : Fin 4 → K) (r : Fin 4) :
      eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub r) (topBSub Q)) +
        x4Val Q y * eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub r) (topASub Q)) =
        eval (splitProfX Q y) (pderiv (lagW3 r) Q) := by
    have hQeq := eq_topASub_topBSub hMA
    have hpd : pderiv (w3Sub r).1 Q =
        X top4V * rename (Subtype.val : NonTop4 → Vertex 4) (pderiv (w3Sub r) (topASub Q)) +
        rename (Subtype.val : NonTop4 → Vertex 4) (pderiv (w3Sub r) (topBSub Q)) := by
      conv_lhs => rw [hQeq]
      rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (w3Sub r).2.symm, smul_zero,
        add_zero, smul_eq_mul, pderiv_rename_nonTop4, pderiv_rename_nonTop4]
    have hlag : (w3Sub r).1 = lagW3 r := by fin_cases r <;> decide
    rw [← hlag, hpd, map_add, map_mul, eval_X, eval_rename, eval_rename]
    have htop : splitProfX Q y top4V = x4Val Q y := by rw [splitProfX_eq_weightFin5]; rfl
    have hsub : splitProfX Q y ∘ (Subtype.val : NonTop4 → Vertex 4) =
        wLowNonTop (y 0) (y 1) (y 2) (y 3) := by
      funext u; rw [Function.comp_apply, splitProfX_eq_weightFin5]; fin_cases u <;> rfl
    rw [htop, hsub]; ring
  have hhess_w3 (y : Fin 4 → K) (r s : Fin 4) :
      eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub r) (pderiv (w3Sub s) (topBSub Q))) +
        x4Val Q y * eval (wLowNonTop (y 0) (y 1) (y 2) (y 3)) (pderiv (w3Sub r) (pderiv (w3Sub s) (topASub Q))) =
        eval (splitProfX Q y) (pderiv (lagW3 r) (pderiv (lagW3 s) Q)) := by
    have hQeq := eq_topASub_topBSub hMA
    have hpd : pderiv (w3Sub r).1 (pderiv (w3Sub s).1 Q) =
        X top4V * rename (Subtype.val : NonTop4 → Vertex 4) (pderiv (w3Sub r) (pderiv (w3Sub s) (topASub Q))) +
        rename (Subtype.val : NonTop4 → Vertex 4) (pderiv (w3Sub r) (pderiv (w3Sub s) (topBSub Q))) := by
      conv_lhs => rw [hQeq]
      rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (w3Sub s).2.symm, smul_zero,
        add_zero, smul_eq_mul, pderiv_rename_nonTop4, pderiv_rename_nonTop4,
        map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne (w3Sub r).2.symm, smul_zero,
        add_zero, smul_eq_mul, pderiv_rename_nonTop4, pderiv_rename_nonTop4]
    have hlagr : (w3Sub r).1 = lagW3 r := by fin_cases r <;> decide
    have hlags : (w3Sub s).1 = lagW3 s := by fin_cases s <;> decide
    rw [← hlagr, ← hlags, hpd, map_add, map_mul, eval_X, eval_rename, eval_rename]
    have htop : splitProfX Q y top4V = x4Val Q y := by rw [splitProfX_eq_weightFin5]; rfl
    have hsub : splitProfX Q y ∘ (Subtype.val : NonTop4 → Vertex 4) =
        wLowNonTop (y 0) (y 1) (y 2) (y 3) := by
      funext u; rw [Function.comp_apply, splitProfX_eq_weightFin5]; fin_cases u <;> rfl
    rw [htop, hsub]; ring
  set κ : K := -(eval x (pderiv 3 (rename (Fin.succ : Fin 3 → Fin 4) (allDegBeta Q))) +
      x4Val Q x * eval x (pderiv 3 (rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q)))) /
      eval (midTriple x) (allDegAlpha Q)
  have hκ_eq : κ = normG Q x 1 := by
    have hrelQ := pderiv3_layered_rel hα0 (topASub Q) (topBSub Q) (fun y hy ↦ by
      have hB := eval_uLow_lowB7_add hMA hΔ hy
      have hprof_y : (fun u : NonTop4 ↦ eval (uLow y) (lowFam0Map y u)) =
          wLowNonTop (y 0) (y 1) (y 2) (y 3) := by
        funext u; dsimp only [lowFam0Map]
        cases hu : fam0FreeIdx u with
        | none => simp
        | some k =>
          have hk := (fam0FreeIdx_eq_some_iff u k).mp hu
          subst hk; simp [uLow]
      simpa only [lowB7, lowA7, Sing1W01Cancel.eval_aeval_eq, hprof_y] using hB) hα
    simp_rw [hgrad_w3 x] at hrelQ
    rw [Fin.sum_univ_four] at hrelQ
    rw [eval_pderiv_zero_of_cleared hα _ hg0, eval_pderiv_zero_of_cleared hα _ hg2,
      eval_pderiv_zero_of_cleared hα _ hg3, zero_add, add_zero, add_zero] at hrelQ
    have hA_top : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (topASub Q) = eval x (allDegA Q) := by
      simpa only [lowA7, Sing1W01Cancel.eval_aeval_eq, hprof] using hA0
    rw [hA_top] at hrelQ
    unfold normG
    apply mul_right_cancel₀ hA
    rw [div_mul_cancel₀ _ hA]
    linear_combination hrelQ
  have hν4 : rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) 4 = normG Q x 1 := by
    rw [rationalNormal_low7_eq hMA hΔ hα hA 4, fam0Free_val_eq.2.2.2.2.1]; rfl
  have hν5 : rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) 5 = 0 := by
    rw [rationalNormal_low7_eq hMA hΔ hα hA 5, fam0Free_val_eq.2.2.2.2.2.1,
      eval_pderiv_zero_of_cleared hα _ hg2, neg_zero, zero_div]
  have hν6 : rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) 6 = 0 := by
    rw [rationalNormal_low7_eq hMA hΔ hα hA 6, fam0Free_val_eq.2.2.2.2.2.2,
      eval_pderiv_zero_of_cleared hα _ hg3, neg_zero, zero_div]
  have hH56 : lowHess Q x 5 6 =
      -eval (splitProfX Q x) (pderiv (lagW3 2) (pderiv (lagW3 3) Q)) / eval x (allDegA Q) := by
    unfold lowHess
    rw [hA0, hν5, hν6, zero_mul, zero_mul, add_zero, add_zero, eval_uLow_low_hess hMA x 5 6,
      fam0Free_val_eq.2.2.2.2.2.1, fam0Free_val_eq.2.2.2.2.2.2]
  have hrel2 := pderiv3_layered_rel hα0 (pderiv (w3Sub 2) (topASub Q)) (pderiv (w3Sub 2) (topBSub Q))
    (fun y hy ↦ by rw [hgrad_w3 y 2]; exact eval_pderiv_zero_of_cleared hy _ hg2) hα
  simp_rw [hhess_w3 x _ 2] at hrel2
  rw [Fin.sum_univ_four, pderiv_pderiv_eq_zero_of_deg_le_one (hMA (lagW3 2)), map_zero,
    add_zero] at hrel2
  change _ + κ * _ = 0 at hrel2
  rw [hκ_eq] at hrel2
  have hA_pd5 : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub 2) (topASub Q)) =
      eval (uLow x) (pderiv 5 (lowA7 Q x)) := by
    rw [lowA7, pderiv_aeval_lowFam0Map, Sing1W01Cancel.eval_aeval_eq, hprof]; rfl
  rw [hA_pd5] at hrel2
  have hH45 : lowHess Q x 4 5 =
      (eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv (lagW3 2) Q)) +
       eval (splitProfX Q x) (pderiv (lagW3 2) (pderiv (lagW3 3) Q))) / eval x (allDegA Q) := by
    unfold lowHess
    rw [hA0, hν4, hν5, zero_mul, add_zero, eval_uLow_low_hess hMA x 4 5,
      fam0Free_val_eq.2.2.2.2.1, fam0Free_val_eq.2.2.2.2.2.1]
    rw [pderiv_comm_local (lagW3 3) (lagW3 2) Q] at hrel2
    congr 1; linear_combination -hrel2
  have hrel3 := pderiv3_layered_rel hα0 (pderiv (w3Sub 3) (topASub Q)) (pderiv (w3Sub 3) (topBSub Q))
    (fun y hy ↦ by rw [hgrad_w3 y 3]; exact eval_pderiv_zero_of_cleared hy _ hg3) hα
  simp_rw [hhess_w3 x _ 3] at hrel3
  rw [Fin.sum_univ_four, pderiv_pderiv_eq_zero_of_deg_le_one (hMA (lagW3 3)), map_zero,
    add_zero] at hrel3
  change _ + κ * _ = 0 at hrel3
  rw [hκ_eq] at hrel3
  have hA_pd6 : eval (wLowNonTop (x 0) (x 1) (x 2) (x 3)) (pderiv (w3Sub 3) (topASub Q)) =
      eval (uLow x) (pderiv 6 (lowA7 Q x)) := by
    rw [lowA7, pderiv_aeval_lowFam0Map, Sing1W01Cancel.eval_aeval_eq, hprof]; rfl
  rw [hA_pd6] at hrel3
  have hH46 : lowHess Q x 4 6 =
      (eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv (lagW3 3) Q)) +
       eval (splitProfX Q x) (pderiv (lagW3 2) (pderiv (lagW3 3) Q))) / eval x (allDegA Q) := by
    unfold lowHess
    rw [hA0, hν4, hν6, zero_mul, add_zero, eval_uLow_low_hess hMA x 4 6,
      fam0Free_val_eq.2.2.2.2.1, fam0Free_val_eq.2.2.2.2.2.2]
    congr 1; linear_combination -hrel3
  unfold LagHessZeroAt
  rw [hH45, hH46, hH56]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h23 : eval (splitProfX Q x) (pderiv (lagW3 2) (pderiv (lagW3 3) Q)) = 0 := by
      have := (div_eq_zero_iff.mp h3).resolve_right hA
      exact neg_eq_zero.mp this
    have h02 : eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv (lagW3 2) Q)) = 0 := by
      have := (div_eq_zero_iff.mp h1).resolve_right hA
      linear_combination this - h23
    have h03 : eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv (lagW3 3) Q)) = 0 := by
      have := (div_eq_zero_iff.mp h2).resolve_right hA
      linear_combination this - h23
    exact ⟨h02, h03, h23⟩
  · rintro ⟨h02, h03, h23⟩
    rw [h02, h03, h23]; simp

end HessEquiv

/-! ## Section 4. `centeredChange` Preservation Helpers -/

section CenteredHelpers

/-- `diagonalChange s hs` preserves individual coordinate degrees (in fact `≤`). -/
theorem degreeOf_diagonalChange_le {s : Fin 7 → K} (hs : ∀ i, s i ≠ 0)
    (P : MvPolynomial (Fin 7) K) (i : Fin 7) :
    (diagonalChange s hs P).degreeOf i ≤ P.degreeOf i := by
  rw [diagonalChange, AlgEquiv.ofAlgHom_apply]
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.degreeOf_sum_le i P.support _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [aeval_monomial]
  refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
  have hC : (algebraMap K (MvPolynomial (Fin 7) K) (P.coeff m)).degreeOf i = 0 := by
    rw [MvPolynomial.algebraMap_eq]; simp
  rw [hC, zero_add]
  have hprod : (m.prod fun j e ↦ (C (s j) * X j : MvPolynomial (Fin 7) K) ^ e) =
      C (m.prod fun j e ↦ s j ^ e) * (m.prod fun j e ↦ (X j : MvPolynomial (Fin 7) K) ^ e) := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
  rw [hprod]
  refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  have hmon : (m.prod fun j e ↦ (X j : MvPolynomial (Fin 7) K) ^ e) = MvPolynomial.monomial m (1 : K) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
  rw [hmon]
  have hdeg_m : (MvPolynomial.monomial m (1 : K)).degreeOf i = m i := by
    classical
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_monomial, ite_eq_right one_ne_zero,
      Finset.sup_singleton]
  rw [hdeg_m]
  exact MvPolynomial.le_degreeOf_of_mem_support i hm

/-- `d0Shift u` preserves individual coordinate degree bounds (`degreeOf i (d0Shift u P) ≤ degreeOf i P`). -/
theorem degreeOf_d0Shift_le (u : Fin 7 → K) (P : MvPolynomial (Fin 7) K) (i : Fin 7) :
    (d0Shift u P).degreeOf i ≤ P.degreeOf i := by
  rw [d0Shift, AlgEquiv.ofAlgHom_apply]
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.degreeOf_sum_le i P.support _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [aeval_monomial]
  refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
  have hC : (algebraMap K (MvPolynomial (Fin 7) K) (P.coeff m)).degreeOf i = 0 := by
    rw [MvPolynomial.algebraMap_eq]; simp
  rw [hC, zero_add, Finsupp.prod]
  have hprod_le : ∀ t : Finset (Fin 7),
      (∏ j ∈ t, (X j + C (u j) : MvPolynomial (Fin 7) K) ^ m j).degreeOf i ≤
      if i ∈ t then m i else 0 := by
    intro t; induction t using Finset.induction_on with
    | empty => simp
    | @insert j t' hj ih =>
      rw [Finset.prod_insert hj]
      refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
      have hpow : ((X j + C (u j) : MvPolynomial (Fin 7) K) ^ m j).degreeOf i ≤
          if j = i then m i else 0 := by
        have h1 := MvPolynomial.degreeOf_pow_le i (X j + C (u j) : MvPolynomial (Fin 7) K) (m j)
        have hlin : (X j + C (u j) : MvPolynomial (Fin 7) K).degreeOf i ≤ if j = i then 1 else 0 := by
          refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ (by simp))
          rw [MvPolynomial.degreeOf_X]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, Ne.symm hji]
        refine h1.trans ?_
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte] at hlin ⊢; simpa using Nat.mul_le_mul_left (m j) hlin
        · simp only [hji, ↓reduceIte] at hlin ⊢
          have h0 : (X j + C (u j) : MvPolynomial (Fin 7) K).degreeOf i = 0 := Nat.eq_zero_of_le_zero hlin
          rw [h0, mul_zero]
      refine (Nat.add_le_add hpow ih).trans ?_
      by_cases hji : j = i
      · subst hji; simp [hj]
      · simp [hji, Ne.symm hji]
  exact (hprod_le m.support).trans (by
    split_ifs
    · exact MvPolynomial.le_degreeOf_of_mem_support i hm
    · exact Nat.zero_le _)

/-- `centeredChange` preserves `IsMultiaffine`. -/
theorem isMultiaffine_centeredChange (u s : Fin 7 → K) (hs : ∀ i, s i ≠ 0)
    {P : MvPolynomial (Fin 7) K} (hMA : IsMultiaffine P) :
    IsMultiaffine (centeredChange u s hs P) := fun i ↦ by
  rw [centeredChange, AlgEquiv.trans_apply]
  exact (degreeOf_diagonalChange_le hs _ i).trans ((degreeOf_d0Shift_le u P i).trans (hMA i))

/-- `centeredChange` preserves absent variables (`i ∉ P.vars → i ∉ (centeredChange ... P).vars`). -/
theorem notMem_vars_centeredChange (u s : Fin 7 → K) (hs : ∀ i, s i ≠ 0)
    {P : MvPolynomial (Fin 7) K} {i : Fin 7} (hi : i ∉ P.vars) :
    i ∉ (centeredChange u s hs P).vars := by
  have h0 : P.degreeOf i = 0 := by
    by_contra hne; exact hi (mem_vars_iff_degreeOf_ne_zero.mpr hne)
  have h1 : (centeredChange u s hs P).degreeOf i = 0 := by
    rw [centeredChange, AlgEquiv.trans_apply]
    exact Nat.eq_zero_of_le_zero ((degreeOf_diagonalChange_le hs _ i).trans
      ((degreeOf_d0Shift_le u P i).trans (le_of_eq h0)))
  intro hmem; exact mem_vars_iff_degreeOf_ne_zero.mp hmem h1

/-- `eval 0 (centeredChange u s hs P) = eval u P`. -/
theorem eval_zero_centeredChange (u s : Fin 7 → K) (hs : ∀ i, s i ≠ 0)
    (P : MvPolynomial (Fin 7) K) :
    eval (0 : Fin 7 → K) (centeredChange u s hs P) = eval u P := by
  rw [centeredChange, AlgEquiv.trans_apply, diagonalChange, AlgEquiv.ofAlgHom_apply,
    Sing1W01Cancel.eval_aeval_eq]
  have hz : (fun i : Fin 7 ↦ eval (0 : Fin 7 → K) (C (s i) * X i)) = (0 : Fin 7 → K) := by
    funext i; simp
  rw [hz, eval_zero_d0Shift]

/-- `centeredChange` preserves `K`-linear independence of a pair `(A, B)`. -/
theorem indep_centeredChange (u s : Fin 7 → K) (hs : ∀ i, s i ≠ 0)
    {A B : MvPolynomial (Fin 7) K}
    (hIndep : ∀ a b : K, (a ≠ 0 ∨ b ≠ 0) → C a * A + C b * B ≠ 0) :
    ∀ a b : K, (a ≠ 0 ∨ b ≠ 0) →
      C a * centeredChange u s hs A + C b * centeredChange u s hs B ≠ 0 := by
  intro a b hab hzero
  apply hIndep a b hab
  apply (centeredChange u s hs).injective
  rw [map_add, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes, AlgEquiv.commutes, MvPolynomial.algebraMap_eq, map_zero]
  exact hzero

end CenteredHelpers

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1Dom0Local

end
