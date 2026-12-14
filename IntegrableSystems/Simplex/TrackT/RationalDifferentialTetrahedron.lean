module

public import IntegrableSystems.Simplex.TrackT.RationalTripleCharts

/-!
# Rational tetrahedron identities differentiate on their original path charts

Arbitrary polynomial numerator/denominator data retain the exact three local denominator
guards at each of the eight actual calls. A scalar tetrahedron identity on this nonempty
chart over an infinite field transports to the full quotient-rule tangent map, with no
restrictions on the variations and no field structure on the dual numbers.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.RationalDifferentialTetrahedron

open MvPolynomial RefactorizationPrinciple RationalTripleCharts

variable {K : Type*} [Field K]

/-- The literal rational triple map with independent polynomial numerators and denominators. -/
def rationalMap (P Q : Fin 3 → MvPolynomial (Fin 3) K) (t : Triple K) : Triple K :=
  let v := fun i ↦ MvPolynomial.eval (tripleVector t) (P i) /
    MvPolynomial.eval (tripleVector t) (Q i)
  (v 0, v 1, v 2)

/-- Exactly the three denominators used by the local rational formula. -/
def LocalChart (Q : Fin 3 → MvPolynomial (Fin 3) K) (t : Triple K) : Prop :=
  ∀ i, MvPolynomial.eval (tripleVector t) (Q i) ≠ 0

theorem ringMap_id_eq (P Q : Fin 3 → MvPolynomial (Fin 3) K) :
    ringMap (RingHom.id K) P Q = rationalMap P Q := by
  funext t
  simp [ringMap, rationalMap, eval₂_id, Ring.inverse_eq_inv, div_eq_mul_inv]

theorem localChart_iff_unitChart (Q : Fin 3 → MvPolynomial (Fin 3) K) (t : Triple K) :
    LocalChart Q t ↔ UnitChart (RingHom.id K) Q t := by
  simp [LocalChart, UnitChart, eval₂_id, isUnit_iff_ne_zero]

theorem scalar_pathsDomain_iff (P Q : Fin 3 → MvPolynomial (Fin 3) K) (x : State K) :
    PathsDomain (ringMap (RingHom.id K) P Q) (UnitChart (RingHom.id K) Q) x ↔
      PathsDomain (rationalMap P Q) (LocalChart Q) x := by
  rw [ringMap_id_eq]
  simp only [PathsDomain, ← localChart_iff_unitChart]

/-- Exact equivalence between the chart polynomial and every original local denominator
guard on the actual two paths. Canceled endpoint denominators remain guarded. -/
theorem chartPolynomial_ne_zero_iff_actual (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (x : State K) :
    MvPolynomial.eval x (chartPolynomial P Q) ≠ 0 ↔
      PathsDomain (rationalMap P Q) (LocalChart Q) x :=
  (chartPolynomial_ne_zero_iff x P Q).trans (scalar_pathsDomain_iff P Q x)

/-- Polynomial dual-number evaluation gives the value and formal directional derivative. -/
theorem eval_dual_pair {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ K) (z : σ → DualNumber K) :
    eval₂ (TrivSqZeroExt.inlHom K K) z p =
      (MvPolynomial.eval (fun i ↦ (z i).1) p,
        ∑ i, MvPolynomial.eval (fun j ↦ (z j).1) (pderiv i p) * (z i).2) := by
  have hi : (fun i ↦ TrivSqZeroExt.inl (z i).1 + TrivSqZeroExt.inr (z i).2) = z := by
    funext i
    exact TrivSqZeroExt.inl_fst_add_inr_snd_eq (z i)
  have he := PolynomialDifferentialTetrahedron.eval_dual p (fun i ↦ (z i).1) (fun i ↦ (z i).2)
  rw [hi] at he
  exact he.trans (by apply TrivSqZeroExt.ext <;> simp)

/-- A polynomial evaluated in dual numbers is a unit exactly when its scalar value is nonzero. -/
theorem unit_eval_dual_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ K) (z : σ → DualNumber K) :
    IsUnit (eval₂ (TrivSqZeroExt.inlHom K K) z p) ↔
      MvPolynomial.eval (fun i ↦ (z i).1) p ≠ 0 := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, eval_dual_pair]
  simp [isUnit_iff_ne_zero]

/-- The unit inverse in the dual-number ring agrees with its explicit algebraic inverse. -/
theorem ring_inverse_dual (z : DualNumber K) : Ring.inverse z = z⁻¹ := by
  by_cases hz : TrivSqZeroExt.fst z = 0
  · have hu : ¬ IsUnit z := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
      exact not_not_intro hz
    rw [Ring.inverse_non_unit z hu]
    apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_inv, hz]
  · have hu : IsUnit z := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hz)
    apply hu.mul_left_cancel
    rw [Ring.mul_inverse_cancel z hu, TrivSqZeroExt.mul_inv_cancel hz]

private theorem snd_inverse (z : DualNumber K) :
    TrivSqZeroExt.snd z⁻¹ =
      -((TrivSqZeroExt.fst z)⁻¹ * TrivSqZeroExt.snd z * (TrivSqZeroExt.fst z)⁻¹) := rfl

/-- The dual-number quotient is exactly the stated quotient rule. At a pole both formulas
use the zero-inverse convention; subsequent identity theorems retain the original chart. -/
theorem dual_quotient (u v : DualNumber K) :
    u * Ring.inverse v =
      ((u.1 / v.1, (u.2 * v.1 - u.1 * v.2) / v.1^2) : DualNumber K) := by
  rw [ring_inverse_dual]
  by_cases hq : v.1 = 0
  · apply TrivSqZeroExt.ext <;>
      simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv, DualNumber.snd_mul,
        snd_inverse, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk]
    all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
    all_goals simp [hq]
  · apply TrivSqZeroExt.ext <;>
      simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv, DualNumber.snd_mul,
        snd_inverse, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk]
    all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
    all_goals field_simp [hq] <;> ring

/-- Full quotient-rule tangent update. All polynomial values and formal derivatives are
evaluated at the current local background, which is transported in the first components. -/
def tangentMap (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (t : Triple (K × K)) : Triple (K × K) :=
  let x := fun i ↦ (tripleVector t i).1
  let dx := fun i ↦ (tripleVector t i).2
  let p := fun i ↦ MvPolynomial.eval x (P i)
  let q := fun i ↦ MvPolynomial.eval x (Q i)
  let dp := fun i ↦ ∑ j, MvPolynomial.eval x (pderiv j (P i)) * dx j
  let dq := fun i ↦ ∑ j, MvPolynomial.eval x (pderiv j (Q i)) * dx j
  let v := fun i ↦ (p i / q i, (dp i * q i - p i * dq i) / q i^2)
  (v 0, v 1, v 2)

/-- Dual-number evaluation is exactly the full quotient-rule tangent formula. -/
theorem ringMap_dual_eq_tangent (P Q : Fin 3 → MvPolynomial (Fin 3) K) :
    ringMap (TrivSqZeroExt.inlHom K K) P Q = tangentMap P Q := by
  funext t
  simp only [ringMap, tangentMap]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals exact (dual_quotient _ _).trans (by simp only [eval_dual_pair]; rfl)

/-- The complete dual-number path chart is equivalent to the SAME original scalar path
chart at the background. Arbitrary variations create no additional denominator conditions. -/
theorem dual_pathsDomain_iff (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (z : State (DualNumber K)) :
    PathsDomain (ringMap (TrivSqZeroExt.inlHom K K) P Q)
        (UnitChart (TrivSqZeroExt.inlHom K K) Q) z ↔
      PathsDomain (rationalMap P Q) (LocalChart Q) (fun i ↦ (z i).1) := by
  rw [← chartPolynomial_isUnit_iff (TrivSqZeroExt.inlHom K K) z P Q,
    unit_eval_dual_iff, chartPolynomial_ne_zero_iff_actual]

/-- General rational differential tetrahedron theorem. The assumptions concern only the
literal scalar rational map on its nonempty original eight-call denominator chart. The
conclusion is the full moving-background tangent identity on that same scalar path domain. -/
theorem rational_differential_tetrahedron [Infinite K]
    (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (hne : ∃ x : State K, PathsDomain (rationalMap P Q) (LocalChart Q) x)
    (hTE : ∀ x : State K, PathsDomain (rationalMap P Q) (LocalChart Q) x →
      leftPath (rationalMap P Q) x = rightPath (rationalMap P Q) x)
    (z : State (K × K))
    (hz : PathsDomain (rationalMap P Q) (LocalChart Q) (fun i ↦ (z i).1)) :
    leftPath (tangentMap P Q) z = rightPath (tangentMap P Q) z := by
  have hne' : ∃ x : State K,
      PathsDomain (ringMap (RingHom.id K) P Q) (UnitChart (RingHom.id K) Q) x := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (scalar_pathsDomain_iff P Q x).mpr hx⟩
  have hTE' (x : State K)
      (hx : PathsDomain (ringMap (RingHom.id K) P Q) (UnitChart (RingHom.id K) Q) x) :
      leftPath (ringMap (RingHom.id K) P Q) x = rightPath (ringMap (RingHom.id K) P Q) x := by
    rw [ringMap_id_eq]
    exact hTE x ((scalar_pathsDomain_iff P Q x).mp hx)
  have hdual := tetrahedron_transfer P Q hne' hTE' (TrivSqZeroExt.inlHom K K) z
    ((dual_pathsDomain_iff P Q z).mpr hz)
  rw [ringMap_dual_eq_tangent] at hdual
  exact hdual

/-- Literal polynomial numerators of the rational Hirota control. -/
def hirotaNumerators : Fin 3 → MvPolynomial (Fin 3) ℚ :=
  ![X 0 * X 1, X 0 + X 2, X 2 * X 1]

/-- Literal denominators of the rational Hirota control. -/
def hirotaDenominators : Fin 3 → MvPolynomial (Fin 3) ℚ := ![X 0 + X 2, 1, X 0 + X 2]

/-- The general interface has a nonempty genuine rational path chart. -/
theorem hirota_chart_control :
    PathsDomain (rationalMap hirotaNumerators hirotaDenominators) (LocalChart hirotaDenominators)
      (![1, 1, 1, 1, 1, 1] : State ℚ) := by
  intro i
  fin_cases i <;>
    norm_num [LocalChart, leftInputs, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
      onTriple, readTriple, rationalMap, tripleVector, hirotaNumerators, hirotaDenominators,
      Fin.forall_fin_succ]

/-- The quotient-rule implementation transports a nonzero variation at a background that
actually changes. This is a local formula control, not an additional scalar TE hypothesis. -/
theorem rational_moving_control :
    tangentMap hirotaNumerators hirotaDenominators ((1, 4), (2, 5), (3, 6)) =
        ((1/2, 2), (4, 10), (3/2, 3)) ∧
      rationalMap hirotaNumerators hirotaDenominators (1, 2, 3) ≠ (1, 2, 3) := by
  constructor
  · norm_num [tangentMap, tripleVector, hirotaNumerators, hirotaDenominators,
      pderiv_mul, Fin.sum_univ_three]
  · norm_num [rationalMap, tripleVector, hirotaNumerators, hirotaDenominators]

end IntegrableSystems.Simplex.TrackT.RationalDifferentialTetrahedron
