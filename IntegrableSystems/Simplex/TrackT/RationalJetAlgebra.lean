module

public import IntegrableSystems.Simplex.TrackT.RationalDifferentialTetrahedron
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Rational updates preserve finite formal jets

Finite jets are actual coefficient arrays. Polynomial evaluation and the unit inverse
preserve equality through any prescribed order, including in positive characteristic.
The quotient coefficients satisfy a recursive equation with only the original constant
denominator as pivot. No factorials or division by the jet order occur.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.RationalJetAlgebra

open MvPolynomial RefactorizationPrinciple RationalTripleCharts RationalDifferentialTetrahedron

variable {K : Type*} [Field K]

/-- A finite formal jet through order `n`, including its background coefficient. -/
abbrev Jet (K : Type*) (n : ℕ) := Fin (n + 1) → K

/-- Read exactly the coefficients retained by a finite jet. -/
def project (n : ℕ) (f : PowerSeries K) : Jet K n := fun i ↦ PowerSeries.coeff i.val f

/-- Extend a finite jet to a series by setting all higher coefficients to zero. -/
def embed (n : ℕ) (v : Jet K n) : PowerSeries K :=
  PowerSeries.mk fun k ↦ if h : k < n + 1 then v ⟨k, h⟩ else 0

theorem project_embed (n : ℕ) (v : Jet K n) : project n (embed n v) = v := by
  funext i
  simp only [project, embed, PowerSeries.coeff_mk, dite_eq_left i.isLt]

theorem constantCoeff_embed (n : ℕ) (v : Jet K n) :
    PowerSeries.constantCoeff (embed n v) = v 0 := by
  simpa only [project, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff] using
    congrFun (project_embed n v) 0

/-- Equality of actual series coefficients through order `n`. -/
def AgreesThrough (n : ℕ) (f g : PowerSeries K) : Prop :=
  ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g

theorem agreesThrough_iff_project (n : ℕ) (f g : PowerSeries K) :
    AgreesThrough n f g ↔ project n f = project n g := by
  constructor
  · intro h
    funext i
    exact h i.val (Nat.le_of_lt_succ i.isLt)
  · intro h k hk
    exact congrFun h ⟨k, Nat.lt_succ_of_le hk⟩

theorem agreesThrough_embed_project (n : ℕ) (f : PowerSeries K) :
    AgreesThrough n (embed n (project n f)) f :=
  (agreesThrough_iff_project n _ _).mpr (project_embed n _)

theorem agreesThrough_add {n : ℕ} {f g f' g' : PowerSeries K}
    (hf : AgreesThrough n f f') (hg : AgreesThrough n g g') :
    AgreesThrough n (f + g) (f' + g') := by
  intro k hk
  simp only [map_add, hf k hk, hg k hk]

theorem agreesThrough_mul {n : ℕ} {f g f' g' : PowerSeries K}
    (hf : AgreesThrough n f f') (hg : AgreesThrough n g g') :
    AgreesThrough n (f * g) (f' * g') := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

/-- Inversion preserves every finite coefficient prefix, also at a zero constant
denominator under the total zero-inverse convention. Identity theorems retain unit charts. -/
theorem agreesThrough_inv {n : ℕ} {f g : PowerSeries K} (h : AgreesThrough n f g) :
    AgreesThrough n f⁻¹ g⁻¹ := by
  have h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h 0 (Nat.zero_le n)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [PowerSeries.coeff_inv, PowerSeries.coeff_inv, h0]
    split_ifs with hz
    · rfl
    · congr 1
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs with hp2
      · have hp' := Finset.mem_antidiagonal.mp hp
        rw [h p.1 (by omega), ih p.2 hp2 (hp2.le.trans hk)]
      · rfl

/-- The canonical unit inverse agrees with the explicit power-series inverse. -/
theorem ring_inverse_series (f : PowerSeries K) : Ring.inverse f = f⁻¹ := by
  by_cases h0 : PowerSeries.constantCoeff f = 0
  · rw [Ring.inverse_non_unit f (by simpa only [PowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero] using not_not_intro h0)]
    exact (PowerSeries.inv_eq_zero.mpr h0).symm
  · have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)
    apply hu.mul_left_cancel
    rw [Ring.mul_inverse_cancel f hu, PowerSeries.mul_inv_cancel f h0]

theorem agreesThrough_eval {σ : Type*} (n : ℕ) (p : MvPolynomial σ K)
    (x y : σ → PowerSeries K) (h : ∀ i, AgreesThrough n (x i) (y i)) :
    AgreesThrough n (eval₂ PowerSeries.C x p) (eval₂ PowerSeries.C y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => intro k hk; simp only [eval₂_C]
  | add p q hp hq => simpa only [eval₂_add] using agreesThrough_add hp hq
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X] using agreesThrough_mul hp (h i)

/-- The constant coefficient of polynomial evaluation is its value at the background. -/
theorem constantCoeff_eval {σ : Type*} (p : MvPolynomial σ K) (x : σ → PowerSeries K) :
    PowerSeries.constantCoeff (eval₂ PowerSeries.C x p) =
      MvPolynomial.eval (PowerSeries.constantCoeff ∘ x) p := by
  rw [eval₂_comp_left, PowerSeries.constantCoeff_comp_C, eval₂_id]

/-- A polynomial denominator in formal series is a unit precisely on the original scalar chart. -/
theorem unit_eval_iff {σ : Type*} (p : MvPolynomial σ K) (x : σ → PowerSeries K) :
    IsUnit (eval₂ PowerSeries.C x p) ↔
      MvPolynomial.eval (PowerSeries.constantCoeff ∘ x) p ≠ 0 := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_eval, isUnit_iff_ne_zero]

/-- Every original intermediate denominator, including those canceled at the endpoint,
is a unit exactly when the scalar background belongs to the original eight-call domain. -/
theorem pathsDomain_iff (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (s : State (PowerSeries K)) :
    PathsDomain (ringMap PowerSeries.C P Q) (UnitChart PowerSeries.C Q) s ↔
      PathsDomain (rationalMap P Q) (LocalChart Q) (PowerSeries.constantCoeff ∘ s) := by
  rw [← chartPolynomial_isUnit_iff, unit_eval_iff, chartPolynomial_ne_zero_iff_actual]

/-- The background of an actual series quotient is the original scalar quotient. -/
theorem constantCoeff_quotient (f g : PowerSeries K) :
    PowerSeries.constantCoeff (f * Ring.inverse g) =
      PowerSeries.constantCoeff f / PowerSeries.constantCoeff g := by
  rw [ring_inverse_series, map_mul, PowerSeries.constantCoeff_inv, div_eq_mul_inv]

/-- Each higher quotient coefficient is determined by the numerator coefficient and
earlier quotient coefficients, with the original constant denominator as the sole pivot. -/
theorem coeff_quotient_succ (f g : PowerSeries K)
    (hg : PowerSeries.constantCoeff g ≠ 0) (n : ℕ) :
    PowerSeries.coeff (n + 1) (f * Ring.inverse g) =
      (PowerSeries.coeff (n + 1) f -
        ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff (p.1 + 1) g * PowerSeries.coeff p.2 (f * Ring.inverse g)) /
        PowerSeries.constantCoeff g := by
  have hu : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hg)
  have he : g * (f * Ring.inverse g) = f := by
    rw [mul_left_comm, Ring.mul_inverse_cancel g hu, mul_one]
  have hc := congrArg (PowerSeries.coeff (n + 1)) he
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ] at hc
  apply (eq_div_iff hg).mpr
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff, mul_comm] using
    (eq_sub_iff_add_eq.mpr hc)

end IntegrableSystems.Simplex.TrackT.RationalJetAlgebra
