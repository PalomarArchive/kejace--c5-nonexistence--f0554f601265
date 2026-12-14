module

public import IntegrableSystems.BHCC.AllMinusAllDeg.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Formal 5-cube consistency of `Q_κ` and its Möbius transforms

Proves:
- `exists_series_completion_Qκ`: over every characteristic-zero field `K` and every `κ : K`
  (uniformly, including `κ = 0`), any zero-constant-term initial power series on the 5-cube
  extends to a zero-constant-term solution of `Qκ κ` on all ten 4-faces.
- `exists_series_completion_mobius`: formal series completion at zero is preserved by
  `mobiusTransform t` for every multiaffine polynomial `P`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusAllDeg

open Cube MvPolynomial PowerSeries

/-! ## `QuadExt` algebraic helpers -/

namespace QuadExt

section Helpers

variable {R : Type*} [CommRing R] {κ : R}

/-- Conjugation automorphism `a + b s ↦ a - b s` on `QuadExt R κ`. -/
def conj : QuadExt R κ →+* QuadExt R κ where
  toFun x := ⟨x.fst, -x.snd⟩
  map_one' := by apply QuadExt.ext <;> simp
  map_mul' a b := by apply QuadExt.ext; · simp
                     · simp; ring
  map_zero' := by apply QuadExt.ext <;> simp
  map_add' a b := by apply QuadExt.ext; · simp
                     · simp; ring

@[simp] theorem conj_fst (x : QuadExt R κ) : (conj x).fst = x.fst := rfl
@[simp] theorem conj_snd (x : QuadExt R κ) : (conj x).snd = -x.snd := rfl
@[simp] theorem conj_ofR (r : R) : conj (ofR (κ := κ) r) = ofR r := by
  apply QuadExt.ext <;> simp
@[simp] theorem conj_s : conj (s (κ := κ)) = -s := by
  apply QuadExt.ext <;> simp

private theorem sum_fst {ι : Type*} (t : Finset ι) (g : ι → QuadExt R κ) :
    (∑ i ∈ t, g i).fst = ∑ i ∈ t, (g i).fst := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Transfer `PowerSeries (QuadExt R κ)` into `QuadExt (PowerSeries R) (PowerSeries.C κ)`. -/
noncomputable def ofPowerSeries :
    PowerSeries (QuadExt R κ) →+* QuadExt (PowerSeries R) (PowerSeries.C κ) where
  toFun p := ⟨PowerSeries.mk fun n ↦ (PowerSeries.coeff n p).fst,
    PowerSeries.mk fun n ↦ (PowerSeries.coeff n p).snd⟩
  map_one' := by
    apply QuadExt.ext <;> ext n
    · simp only [one_fst, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      split_ifs <;> rfl
    · simp only [one_snd, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
      split_ifs <;> rfl
  map_mul' p q := by
    apply QuadExt.ext <;> ext n
    · simp only [PowerSeries.coeff_mk, mul_fst, map_add]
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mul, sum_fst, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [PowerSeries.coeff_mk, mul_assoc]
    · simp only [mul_snd, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
      rw [QuadExt.sum_snd, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ rfl
  map_zero' := by
    apply QuadExt.ext <;> ext n <;> simp
  map_add' p q := by
    apply QuadExt.ext <;> ext n <;> simp

@[simp] theorem ofPowerSeries_C (x : QuadExt R κ) :
    ofPowerSeries (PowerSeries.C x) = ⟨PowerSeries.C x.fst, PowerSeries.C x.snd⟩ := by
  apply QuadExt.ext <;> ext n <;> simp [ofPowerSeries, PowerSeries.coeff_C] <;>
    split_ifs <;> rfl

@[simp] theorem ofPowerSeries_map_ofR (f : PowerSeries R) :
    ofPowerSeries (f.map (ofR (κ := κ))) = ofR f := by
  apply QuadExt.ext <;> ext n <;> simp [ofPowerSeries]

end Helpers

section RatAlg

variable {K : Type*} [Field K] [CharZero K] {κ : K}

private local instance instAlgebraRatQuadExt : Algebra ℚ (QuadExt K κ) :=
  ((ofR (κ := κ)).comp (algebraMap ℚ K)).toAlgebra

private theorem hasUniqueDiv_quadExt : HasUniqueDiv (QuadExt K κ) := by
  refine ⟨fun n hn x y h ↦ ?_⟩
  have hcast : (n : QuadExt K κ) = ofR (n : K) := (map_natCast (ofR (κ := κ)) n).symm
  have hmul : ofR (n : K) * x = ofR (n : K) * y := by
    simpa only [nsmul_eq_mul, hcast] using h
  have h1 : (n : K) * x.fst = (n : K) * y.fst := by
    have := congrArg QuadExt.fst hmul
    simp only [QuadExt.mul_fst, QuadExt.ofR_fst, QuadExt.ofR_snd, mul_zero, zero_mul, add_zero] at this
    exact this
  have h2 : (n : K) * x.snd = (n : K) * y.snd := by
    have := congrArg QuadExt.snd hmul
    simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, zero_mul, add_zero] at this
    exact this
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact QuadExt.ext (mul_left_cancel₀ hnK h1) (mul_left_cancel₀ hnK h2)

end RatAlg

end QuadExt

/-! ## The formal coordinate `θ_κ` and its compositional inverse `ψ_κ` -/

/-- The odd power series `θ_κ(T) = ∑_{r≥0} (κ^r / (2r + 1)) T^{2r+1}`. -/
noncomputable def thetaSeries {K : Type*} [Field K] (κ : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ if n % 2 = 1 then κ ^ (n / 2) / (n : K) else 0

theorem constantCoeff_thetaSeries {K : Type*} [Field K] (κ : K) :
    PowerSeries.constantCoeff (thetaSeries κ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, thetaSeries, PowerSeries.coeff_mk]
  simp

theorem coeff_one_thetaSeries {K : Type*} [Field K] (κ : K) :
    PowerSeries.coeff 1 (thetaSeries κ) = 1 := by
  simp [thetaSeries]

theorem derivative_thetaSeries {K : Type*} [Field K] [CharZero K] (κ : K) :
    d⁄dX (thetaSeries κ) = PowerSeries.mk fun n ↦ if n % 2 = 0 then κ ^ (n / 2) else 0 := by
  ext n
  rw [PowerSeries.coeff_derivative, thetaSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 = 1 := by omega
    have h2 : (n + 1) / 2 = n / 2 := by omega
    rw [ite_eq_left h1, ite_eq_left h, h2]
    have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    push_cast at hne ⊢
    exact div_mul_cancel₀ _ hne
  · have h1 : (n + 1) % 2 ≠ 1 := by omega
    rw [ite_eq_right h1, ite_eq_right h, zero_mul]

theorem derivative_thetaSeries_mul {K : Type*} [Field K] [CharZero K] (κ : K) :
    d⁄dX (thetaSeries κ) * (1 - PowerSeries.C κ * PowerSeries.X ^ 2) = 1 := by
  rw [derivative_thetaSeries, mul_sub, mul_one]
  ext n
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  have hmul : PowerSeries.coeff n
      ((PowerSeries.mk fun k ↦ if k % 2 = 0 then κ ^ (k / 2) else 0) *
        (PowerSeries.C κ * PowerSeries.X ^ 2)) =
      if 2 ≤ n then κ * (if (n - 2) % 2 = 0 then κ ^ ((n - 2) / 2) else 0) else 0 := by
    rw [mul_comm (PowerSeries.C κ), ← mul_assoc, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_mul_X_pow']
    by_cases h2 : 2 ≤ n
    · rw [ite_eq_left h2, ite_eq_left h2, PowerSeries.coeff_mk, mul_comm]
    · rw [ite_eq_right h2, ite_eq_right h2, zero_mul]
  rw [hmul]
  rcases n with _ | _ | m
  · simp
  · simp
  · have hge : 2 ≤ m + 1 + 1 := by omega
    have hne : m + 1 + 1 ≠ 0 := by omega
    have hsub : m + 1 + 1 - 2 = m := by omega
    rw [ite_eq_right hne, ite_eq_left hge, hsub]
    by_cases hm : m % 2 = 0
    · have hm2 : (m + 1 + 1) % 2 = 0 := by omega
      have hdiv : (m + 1 + 1) / 2 = m / 2 + 1 := by omega
      rw [ite_eq_left hm2, ite_eq_left hm, hdiv, pow_succ']
      ring
    · have hm2 : (m + 1 + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right hm2, ite_eq_right hm, mul_zero, sub_self]

theorem subst_neg_X_thetaSeries {K : Type*} [Field K] (κ : K) :
    (thetaSeries κ).subst (-PowerSeries.X) = -(thetaSeries κ) := by
  have hneg : (-PowerSeries.X : PowerSeries K) = (-1 : K) • PowerSeries.X := by
    simp
  rw [hneg, ← PowerSeries.rescale_eq_subst]
  ext n
  rw [PowerSeries.coeff_rescale, map_neg, thetaSeries, PowerSeries.coeff_mk]
  by_cases h : n % 2 = 1
  · rw [ite_eq_left h]
    have hpow : (-1 : K) ^ n = -1 := by
      have hodd : Odd n := Nat.odd_iff.mpr h
      exact hodd.neg_one_pow
    rw [hpow]
    ring
  · rw [ite_eq_right h, mul_zero, neg_zero]

/-- The formal compositional inverse `ψ_κ` of `θ_κ`. -/
noncomputable def psiSeries {K : Type*} [Field K] [CharZero K] (κ : K) : PowerSeries K :=
  (thetaSeries κ).substInvOfIsUnit (by rw [coeff_one_thetaSeries]; exact isUnit_one)

theorem constantCoeff_psiSeries {K : Type*} [Field K] [CharZero K] (κ : K) :
    PowerSeries.constantCoeff (psiSeries κ) = 0 :=
  PowerSeries.constantCoeff_substInvOfIsUnit _ _

theorem subst_theta_psi {K : Type*} [Field K] [CharZero K] (κ : K) :
    (thetaSeries κ).subst (psiSeries κ) = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_right _ (constantCoeff_thetaSeries κ) _

theorem subst_psi_theta {K : Type*} [Field K] [CharZero K] (κ : K) :
    (psiSeries κ).subst (thetaSeries κ) = PowerSeries.X :=
  PowerSeries.subst_substInvOfIsUnit_left _ (constantCoeff_thetaSeries κ) _

/-! ## Differential equation in `PowerSeries (QuadExt K κ)` -/

section QuadSeries

variable {K : Type*} [Field K] [CharZero K]

private theorem constantCoeff_map_eq {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.constantCoeff (f.map φ) = φ (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem derivative_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : PowerSeries R) :
    d⁄dX (f.map φ) = (d⁄dX f).map φ := by
  ext n
  simp [PowerSeries.coeff_derivative]

private theorem constantCoeff_subst_exp {A : Type*} [CommRing A] [Algebra ℚ A]
    {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.constantCoeff ((PowerSeries.exp A).subst f) = 1 := by
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hf,
    PowerSeries.constantCoeff_exp, map_one]

private theorem subst_exp_add {A : Type*} [CommRing A] [Algebra ℚ A] [HasUniqueDiv A]
    {u w : PowerSeries A} (hu : PowerSeries.constantCoeff u = 0)
    (hw : PowerSeries.constantCoeff w = 0) :
    (PowerSeries.exp A).subst u * (PowerSeries.exp A).subst w =
      (PowerSeries.exp A).subst (u + w) := by
  have hsu : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  have hsw : HasSubst w := HasSubst.of_constantCoeff_zero' hw
  have huw : PowerSeries.constantCoeff (u + w) = 0 := by simp [hu, hw]
  have hnuw : PowerSeries.constantCoeff (-(u + w)) = 0 := by simp [hu, hw]
  have hsn : HasSubst (-(u + w)) := HasSubst.of_constantCoeff_zero' hnuw
  have hinv_aux : ∀ {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 0),
      (PowerSeries.exp A).subst f * (PowerSeries.exp A).subst (-f) = 1 := by
    intro f hf
    have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
    have hnf : PowerSeries.constantCoeff (-f) = 0 := by simp [hf]
    have hsnf : HasSubst (-f) := HasSubst.of_constantCoeff_zero' hnf
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [Derivation.leibniz, PowerSeries.derivative_subst hsf, PowerSeries.derivative_subst hsnf,
        PowerSeries.derivative_exp, PowerSeries.derivative_one, map_neg, smul_eq_mul, smul_eq_mul]
      ring
    · rw [map_mul, constantCoeff_subst_exp hf, constantCoeff_subst_exp hnf, mul_one, map_one]
  have hprod : (PowerSeries.exp A).subst u * (PowerSeries.exp A).subst w *
      (PowerSeries.exp A).subst (-(u + w)) = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · simp only [Derivation.leibniz, PowerSeries.derivative_subst hsu,
        PowerSeries.derivative_subst hsw, PowerSeries.derivative_subst hsn,
        PowerSeries.derivative_exp, PowerSeries.derivative_one, map_neg, map_add,
        smul_eq_mul]
      ring
    · rw [map_mul, map_mul, constantCoeff_subst_exp hu, constantCoeff_subst_exp hw,
        constantCoeff_subst_exp hnuw, mul_one, mul_one, map_one]
  calc (PowerSeries.exp A).subst u * (PowerSeries.exp A).subst w
      = ((PowerSeries.exp A).subst u * (PowerSeries.exp A).subst w) *
          ((PowerSeries.exp A).subst (-(u + w)) * (PowerSeries.exp A).subst (u + w)) := by
        rw [mul_comm ((PowerSeries.exp A).subst (-(u + w))), hinv_aux huw, mul_one]
    _ = ((PowerSeries.exp A).subst u * (PowerSeries.exp A).subst w *
          (PowerSeries.exp A).subst (-(u + w))) * (PowerSeries.exp A).subst (u + w) := by ring
    _ = (PowerSeries.exp A).subst (u + w) := by rw [hprod, one_mul]

private theorem prod_subst_exp {A ι : Type*} [CommRing A] [Algebra ℚ A] [HasUniqueDiv A]
    (t : Finset ι) (u : ι → PowerSeries A) (hu : ∀ i ∈ t, PowerSeries.constantCoeff (u i) = 0) :
    (∏ i ∈ t, (PowerSeries.exp A).subst (u i)) = (PowerSeries.exp A).subst (∑ i ∈ t, u i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp [PowerSeries.subst_zero_eq_C_constantCoeff]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))]
    refine subst_exp_add (hu a (Finset.mem_insert_self a t)) ?_
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)

private theorem one_add_s_X_eq (κ : K) :
    letI : Algebra ℚ (QuadExt K κ) := ((QuadExt.ofR (κ := κ)).comp (algebraMap ℚ K)).toAlgebra
    (1 + PowerSeries.C (QuadExt.s (κ := κ)) * PowerSeries.X : PowerSeries (QuadExt K κ)) =
      (1 - PowerSeries.C (QuadExt.s (κ := κ)) * PowerSeries.X) *
        (PowerSeries.exp (QuadExt K κ)).subst
          (PowerSeries.C (2 * QuadExt.s (κ := κ)) *
            (thetaSeries κ).map (QuadExt.ofR (κ := κ))) := by
  let _ : Algebra ℚ (QuadExt K κ) := ((QuadExt.ofR (κ := κ)).comp (algebraMap ℚ K)).toAlgebra
  have _ : HasUniqueDiv (QuadExt K κ) := QuadExt.hasUniqueDiv_quadExt
  set sQ : QuadExt K κ := QuadExt.s (κ := κ)
  set θQ : PowerSeries (QuadExt K κ) := (thetaSeries κ).map (QuadExt.ofR (κ := κ))
  set arg : PowerSeries (QuadExt K κ) := PowerSeries.C (2 * sQ) * θQ
  have hθ0 : PowerSeries.constantCoeff θQ = 0 := by
    rw [constantCoeff_map_eq, constantCoeff_thetaSeries, map_zero]
  have harg0 : PowerSeries.constantCoeff arg = 0 := by
    simp [arg, hθ0]
  have hsarg : HasSubst arg := HasSubst.of_constantCoeff_zero' harg0
  have hdθ : d⁄dX θQ * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2) = 1 := by
    have h := congrArg (PowerSeries.map (QuadExt.ofR (κ := κ))) (derivative_thetaSeries_mul κ)
    simpa [θQ, derivative_map] using h
  have hfac : (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2 : PowerSeries (QuadExt K κ)) =
      (1 + PowerSeries.C sQ * PowerSeries.X) * (1 - PowerSeries.C sQ * PowerSeries.X) := by
    have hs2 : PowerSeries.C sQ * PowerSeries.C sQ = PowerSeries.C (QuadExt.ofR (κ := κ) κ) := by
      rw [← map_mul, ← pow_two, QuadExt.s_sq]
    calc 1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2
        = 1 - (PowerSeries.C sQ * PowerSeries.C sQ) * PowerSeries.X ^ 2 := by rw [hs2]
      _ = (1 + PowerSeries.C sQ * PowerSeries.X) * (1 - PowerSeries.C sQ * PowerSeries.X) := by ring
  set E : PowerSeries (QuadExt K κ) := (PowerSeries.exp (QuadExt K κ)).subst arg
  set A : PowerSeries (QuadExt K κ) := (1 - PowerSeries.C sQ * PowerSeries.X) * E
  have hdE : d⁄dX E = E * (PowerSeries.C (2 * sQ) * d⁄dX θQ) := by
    simp only [E, PowerSeries.derivative_subst hsarg, PowerSeries.derivative_exp, arg,
      Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, mul_zero, add_zero]
  have hdA_mul : d⁄dX A * (1 + PowerSeries.C sQ * PowerSeries.X) *
      (1 - PowerSeries.C sQ * PowerSeries.X) =
      A * PowerSeries.C sQ * (1 - PowerSeries.C sQ * PowerSeries.X) := by
    have hdA : d⁄dX A = -PowerSeries.C sQ * E +
        (1 - PowerSeries.C sQ * PowerSeries.X) * (E * (PowerSeries.C (2 * sQ) * d⁄dX θQ)) := by
      simp only [A, Derivation.leibniz, map_sub, PowerSeries.derivative_one,
        PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, mul_zero, mul_one, hdE]
      ring
    have h2s : PowerSeries.C (2 * sQ) = 2 * PowerSeries.C sQ := by
      rw [map_mul, map_ofNat]
    have hstep1 : d⁄dX A * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2) =
        -PowerSeries.C sQ * E * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2) +
          (1 - PowerSeries.C sQ * PowerSeries.X) * E * PowerSeries.C (2 * sQ) *
            (d⁄dX θQ * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2)) := by
      rw [hdA]; ring
    calc d⁄dX A * (1 + PowerSeries.C sQ * PowerSeries.X) * (1 - PowerSeries.C sQ * PowerSeries.X)
        = d⁄dX A * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2) := by
          rw [mul_assoc, ← hfac]
      _ = -PowerSeries.C sQ * E * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2) +
          (1 - PowerSeries.C sQ * PowerSeries.X) * E * PowerSeries.C (2 * sQ) *
            (d⁄dX θQ * (1 - PowerSeries.C (QuadExt.ofR κ) * PowerSeries.X ^ 2)) := hstep1
      _ = -PowerSeries.C sQ * E *
            ((1 + PowerSeries.C sQ * PowerSeries.X) * (1 - PowerSeries.C sQ * PowerSeries.X)) +
          (1 - PowerSeries.C sQ * PowerSeries.X) * E * (2 * PowerSeries.C sQ) * 1 := by
          rw [hdθ, hfac, h2s]
      _ = A * PowerSeries.C sQ * (1 - PowerSeries.C sQ * PowerSeries.X) := by
          simp only [A]; ring
  set u₁ : PowerSeries (QuadExt K κ) :=
    PowerSeries.invOfUnit (1 - PowerSeries.C sQ * PowerSeries.X) 1
  have hu₁ : (1 - PowerSeries.C sQ * PowerSeries.X) * u₁ = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hdA_eq : d⁄dX A * (1 + PowerSeries.C sQ * PowerSeries.X) = A * PowerSeries.C sQ := by
    have h := congrArg (· * u₁) hdA_mul
    simpa only [mul_assoc, hu₁, mul_one] using h
  set u₂ : PowerSeries (QuadExt K κ) :=
    PowerSeries.invOfUnit (1 + PowerSeries.C sQ * PowerSeries.X) 1
  have hu₂ : (1 + PowerSeries.C sQ * PowerSeries.X) * u₂ = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hdu₂ : d⁄dX u₂ * (1 + PowerSeries.C sQ * PowerSeries.X) + u₂ * PowerSeries.C sQ = 0 := by
    have h := congrArg d⁄dX hu₂
    simp only [Derivation.leibniz, map_add, PowerSeries.derivative_one, PowerSeries.derivative_C,
      PowerSeries.derivative_X, smul_eq_mul, mul_zero, zero_add, mul_one] at h
    linear_combination h
  have hdAu₂ : d⁄dX (A * u₂) = 0 := by
    have hmul0 : d⁄dX (A * u₂) * (1 + PowerSeries.C sQ * PowerSeries.X) = 0 := by
      simp only [Derivation.leibniz, smul_eq_mul]
      linear_combination u₂ * hdA_eq + A * hdu₂
    have h := congrArg (· * u₂) hmul0
    simpa only [mul_assoc, hu₂, mul_one, zero_mul] using h
  have hAu₂_const : PowerSeries.constantCoeff (A * u₂) = 1 := by
    have hE0 : PowerSeries.constantCoeff E = 1 := constantCoeff_subst_exp harg0
    simp [A, u₂, hE0]
  have hAu₂ : A * u₂ = 1 :=
    PowerSeries.derivative.ext (by rw [hdAu₂, PowerSeries.derivative_one]) (by simp [hAu₂_const])
  symm
  calc A = A * (u₂ * (1 + PowerSeries.C sQ * PowerSeries.X)) := by
          rw [mul_comm u₂, hu₂, mul_one]
    _ = (A * u₂) * (1 + PowerSeries.C sQ * PowerSeries.X) := (mul_assoc A u₂ _).symm
    _ = 1 + PowerSeries.C sQ * PowerSeries.X := by rw [hAu₂, one_mul]

end QuadSeries

/-! ## Alternating linear 5-cube completion -/

private abbrev top5V : Cube.Vertex 5 := fun _ ↦ true
private abbrev top4V' : Cube.Vertex 4 := fun _ ↦ true

private theorem weight_eq_sum {n : ℕ} (v : Cube.Vertex n) :
    weight v = ∑ j : Fin n, if v j = true then 1 else 0 := by
  unfold weight
  rw [Finset.card_filter]

private theorem weight_insertNth_false (i : Fin 5) (u : Cube.Vertex 4) :
    weight (Fin.insertNth i false u) = weight u := by
  rw [weight_eq_sum, weight_eq_sum, Fin.sum_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private theorem weight_insertNth_true (i : Fin 5) (u : Cube.Vertex 4) :
    weight (Fin.insertNth i true u) = weight u + 1 := by
  rw [weight_eq_sum, weight_eq_sum, Fin.sum_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, add_comm]

private theorem altSign5_insertNth_false {R : Type*} [CommRing R] (i : Fin 5) (u : Cube.Vertex 4) :
    altSign R (Fin.insertNth i false u) = g4 u := by
  simp [g4, altSign, weight_insertNth_false]

private theorem altSign5_insertNth_true {R : Type*} [CommRing R] (i : Fin 5) (u : Cube.Vertex 4) :
    altSign R (Fin.insertNth i true u) = -(g4 u) := by
  simp [g4, altSign, weight_insertNth_true, pow_succ]

private theorem sum_vertex5_split {M : Type*} [AddCommMonoid M] (i : Fin 5)
    (F : Cube.Vertex 5 → M) :
    ∑ w : Cube.Vertex 5, F w =
      (∑ u : Cube.Vertex 4, F (Fin.insertNth i false u)) +
        ∑ u : Cube.Vertex 4, F (Fin.insertNth i true u) := by
  let e : Bool × Cube.Vertex 4 ≃ Cube.Vertex 5 :=
    { toFun := fun p ↦ Fin.insertNth i p.1 p.2
      invFun := fun w ↦ (w i, Fin.removeNth i w)
      left_inv := fun ⟨b, u⟩ ↦ by ext <;> simp
      right_inv := fun w ↦ by simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private theorem weight_lt_four_of_ne_top4 {u : Cube.Vertex 4} (hu : u ≠ top4V') :
    weight u < 4 := by
  have hle : weight u ≤ 4 := by
    calc weight u ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
      _ = 4 := by simp
  refine lt_of_le_of_ne hle fun h4 ↦ hu ?_
  have hcard : (Finset.univ.filter fun j : Fin 4 ↦ u j = true).card = Fintype.card (Fin 4) := by
    simpa [weight] using h4
  have hall : (Finset.univ.filter fun j : Fin 4 ↦ u j = true) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  funext j
  have hj : j ∈ Finset.univ.filter (fun j : Fin 4 ↦ u j = true) := by rw [hall]; exact Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

private theorem exists_unique_false_of_weight_four {w : Cube.Vertex 5} (hw : weight w = 4) :
    ∃! i : Fin 5, w i = false := by
  have hcard : (Finset.univ.filter fun j : Fin 5 ↦ w j = false).card = 1 := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin 5 ↦ w j = true)
        (Finset.univ.filter fun j : Fin 5 ↦ w j = false) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; simp [h1] at h2
    have hunion : (Finset.univ.filter fun j : Fin 5 ↦ w j = true) ∪
        (Finset.univ.filter fun j : Fin 5 ↦ w j = false) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases w j <;> simp
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    have hwt : (Finset.univ.filter fun j : Fin 5 ↦ w j = true).card = 4 := hw
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, ?_, fun j hj ↦ ?_⟩
  · have : i ∈ Finset.univ.filter (fun j : Fin 5 ↦ w j = false) := by rw [hi]; simp
    exact (Finset.mem_filter.mp this).2
  · have : j ∈ Finset.univ.filter (fun j : Fin 5 ↦ w j = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hi, Finset.mem_singleton] at this
    exact this

private theorem linear5_completion {R : Type*} [CommRing R]
    (b : Cube.InitialData 4 R) :
    ∃ y : Cube.Vertex 5 → R,
      (∀ v : Cube.InitialVertex 4, y v.val = b v) ∧
      (∀ (i : Fin 5) (c : Bool),
        ∑ u : Cube.Vertex 4, g4 u * y (Fin.insertNth i c u) = 0) := by
  classical
  let yLower (i : Fin 5) : R :=
    -∑ u : Cube.Vertex 4,
      if hu : u = top4V' then 0
      else g4 u * b ⟨Fin.insertNth i false u, by
        rw [weight_insertNth_false]
        exact weight_lt_four_of_ne_top4 hu⟩
  let y0 : Cube.Vertex 5 → R := fun w ↦
    if hw : weight w < 4 then b ⟨w, hw⟩
    else if hw4 : weight w = 4 then yLower (exists_unique_false_of_weight_four hw4).choose
    else 0
  let yTop : R := ∑ w ∈ (Finset.univ : Finset (Cube.Vertex 5)).erase top5V, altSign R w * y0 w
  let y : Cube.Vertex 5 → R := fun w ↦ if w = top5V then yTop else y0 w
  have htop5_weight : weight top5V = 5 := by decide
  have hinit : ∀ v : Cube.InitialVertex 4, y v.val = b v := by
    intro v
    have hne : v.val ≠ top5V := fun h ↦ by have := v.property; rw [h, htop5_weight] at this; omega
    simp [y, y0, hne, v.property]
  have hy_eq_y0_of_ne : ∀ w : Cube.Vertex 5, w ≠ top5V → y w = y0 w := fun w h ↦ ite_eq_right h
  have hy_lower_val : ∀ i : Fin 5, y (Fin.insertNth i false top4V') = yLower i := by
    intro i
    have hw4 : weight (Fin.insertNth i false top4V') = 4 := by
      rw [weight_insertNth_false]; decide
    have hne : Fin.insertNth i false top4V' ≠ top5V := fun h ↦ by
      have := congrArg weight h; rw [hw4, htop5_weight] at this; omega
    rw [hy_eq_y0_of_ne _ hne]
    simp only [y0, hw4, show ¬(4 < 4) by omega, dite_false, dite_true]
    have hch : (exists_unique_false_of_weight_four hw4).choose = i :=
      (exists_unique_false_of_weight_four hw4).unique
        (exists_unique_false_of_weight_four hw4).choose_spec.1 (by simp)
    rw [hch]
  have hlower : ∀ i : Fin 5, ∑ u : Cube.Vertex 4, g4 u * y (Fin.insertNth i false u) = 0 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V'), g4_top, one_mul, hy_lower_val i]
    have hrest : ∑ u ∈ Finset.univ.erase top4V', g4 u * y (Fin.insertNth i false u) = -yLower i := by
      simp only [yLower, neg_neg]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V'), dite_eq_left rfl, zero_add]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne : u ≠ top4V' := Finset.ne_of_mem_erase hu
      rw [dite_eq_right hne]
      have hlt : weight (Fin.insertNth i false u) < 4 := by
        rw [weight_insertNth_false]
        exact weight_lt_four_of_ne_top4 hne
      rw [hinit ⟨Fin.insertNth i false u, hlt⟩]
    rw [hrest, add_neg_cancel]
  have htot : ∑ w : Cube.Vertex 5, altSign R w * y w = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top5V)]
    have halt5 : altSign R top5V = -1 := by
      unfold altSign; rw [htop5_weight]; norm_num
    have hytop : y top5V = yTop := by simp [y]
    rw [halt5, hytop]
    have hrest : ∑ w ∈ Finset.univ.erase top5V, altSign R w * y w = yTop := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [hy_eq_y0_of_ne w (Finset.ne_of_mem_erase hw)]
    rw [hrest]
    ring
  refine ⟨y, hinit, fun i c ↦ ?_⟩
  cases c with
  | false => exact hlower i
  | true =>
    have hsplit := sum_vertex5_split i (fun w ↦ altSign R w * y w)
    rw [htot] at hsplit
    simp only [altSign5_insertNth_false, altSign5_insertNth_true, neg_mul,
      Finset.sum_neg_distrib, hlower i, zero_add] at hsplit
    linear_combination hsplit

/-! ## Formal 5-cube consistency of `Q_κ` -/

private theorem subst_map_eq {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    {a : PowerSeries R} (ha : HasSubst a) (f : PowerSeries R) :
    PowerSeries.subst (PowerSeries.map h a) (PowerSeries.map h f) =
      PowerSeries.map h (PowerSeries.subst a f) :=
  (PowerSeries.map_subst ha f).symm

private theorem map_Qκ {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (κ : R) :
    MvPolynomial.map φ (Qκ κ) = Qκ (φ κ) := by
  unfold Qκ elemSymSigned
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, MvPolynomial.map_C, map_pow, map_sum]
  refine congrArg (MvPolynomial.C (φ κ ^ r) * ·) (Finset.sum_congr rfl fun S _ ↦ ?_)
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
  simp only [altSign, map_pow, map_neg, map_one]

private theorem eval₂_C_Qκ_eq_eval {K : Type*} [Field K] (κ : K)
    (f : Cube.Vertex 4 → PowerSeries K) :
    MvPolynomial.eval₂ PowerSeries.C f (Qκ κ) = MvPolynomial.eval f (Qκ (PowerSeries.C κ)) := by
  rw [← MvPolynomial.eval_map, map_Qκ]

/-- Over every characteristic-zero field `K` and every `κ : K` (including `κ = 0`), every
zero-constant-term initial power series on the 5-cube extends to a zero-constant-term formal
solution of `Qκ κ` on all ten 4-faces. -/
theorem exists_series_completion_Qκ {K : Type*} [Field K] [CharZero K] (κ : K)
    (a : Cube.InitialData 4 (PowerSeries K))
    (ha : ∀ v, PowerSeries.constantCoeff (a v) = 0) :
    ∃ x : Cube.Vertex 5 → PowerSeries K,
      (∀ v : Cube.InitialVertex 4, x v.val = a v) ∧
      (∀ v, PowerSeries.constantCoeff (x v) = 0) ∧
      ∀ (i : Fin 5) (b : Bool),
        MvPolynomial.eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (Qκ κ) = 0 := by
  classical
  let _ : Algebra ℚ (QuadExt K κ) := ((QuadExt.ofR (κ := κ)).comp (algebraMap ℚ K)).toAlgebra
  have _ : HasUniqueDiv (QuadExt K κ) := QuadExt.hasUniqueDiv_quadExt
  let b0 : Cube.InitialData 4 (PowerSeries K) := fun v ↦ (thetaSeries κ).subst (a v)
  have hb0_const : ∀ v, PowerSeries.constantCoeff (b0 v) = 0 := fun v ↦
    PowerSeries.constantCoeff_subst_eq_zero (ha v) _ (constantCoeff_thetaSeries κ)
  obtain ⟨y, hy_init, hy_faces⟩ := linear5_completion b0
  have hy_const : ∀ w : Cube.Vertex 5, PowerSeries.constantCoeff (y w) = 0 := by
    have hlt4 : ∀ w : Cube.Vertex 5, weight w < 4 → PowerSeries.constantCoeff (y w) = 0 := by
      intro w hw
      rw [hy_init ⟨w, hw⟩]
      exact hb0_const ⟨w, hw⟩
    have heq4 : ∀ w : Cube.Vertex 5, weight w = 4 → PowerSeries.constantCoeff (y w) = 0 := by
      intro w hw4
      obtain ⟨i, hi, _⟩ := exists_unique_false_of_weight_four hw4
      have hw_eq : Fin.insertNth i false top4V' = w := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [hi]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          rw [Fin.insertNth_apply_succAbove]
          change true = w (i.succAbove k)
          by_contra hfalse
          have hwf : w (i.succAbove k) = false := by cases h : w (i.succAbove k) <;> simp_all
          have := (exists_unique_false_of_weight_four hw4).unique hwf hi
          exact Fin.succAbove_ne i k this
      have hface := congrArg PowerSeries.constantCoeff (hy_faces i false)
      rw [map_sum, map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V')] at hface
      have hrest : ∑ u ∈ Finset.univ.erase top4V',
          PowerSeries.constantCoeff (g4 u * y (Fin.insertNth i false u)) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        rw [map_mul, hlt4 _ (by rw [weight_insertNth_false]
                                exact weight_lt_four_of_ne_top4 (Finset.ne_of_mem_erase hu)),
          mul_zero]
      rw [hrest, add_zero, g4_top, one_mul, hw_eq] at hface
      exact hface
    intro w
    have hle : weight w ≤ 5 := by
      calc weight w ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
        _ = 5 := by simp
    by_cases h1 : weight w < 4
    · exact hlt4 w h1
    · by_cases h2 : weight w = 4
      · exact heq4 w h2
      · have hw5 : weight w = 5 := by omega
        have hwtop : w = top5V := by
          have hcard : (Finset.univ.filter fun j : Fin 5 ↦ w j = true).card = Fintype.card (Fin 5) := by
            simpa [weight] using hw5
          have hall : (Finset.univ.filter fun j : Fin 5 ↦ w j = true) = Finset.univ :=
            Finset.eq_univ_of_card _ hcard
          funext j
          have hj : j ∈ Finset.univ.filter (fun j : Fin 5 ↦ w j = true) := by
            rw [hall]; exact Finset.mem_univ j
          exact (Finset.mem_filter.mp hj).2
        subst hwtop
        have hface := congrArg PowerSeries.constantCoeff (hy_faces 0 true)
        rw [map_sum, map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V')] at hface
        have hrest : ∑ u ∈ Finset.univ.erase top4V',
            PowerSeries.constantCoeff (g4 u * y (Fin.insertNth 0 true u)) = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          have hu_lt : weight u < 4 := weight_lt_four_of_ne_top4 (Finset.ne_of_mem_erase hu)
          have hwt : weight (Fin.insertNth 0 true u) ≤ 4 := by
            rw [weight_insertNth_true]; omega
          rw [map_mul]
          by_cases h4 : weight (Fin.insertNth 0 true u) = 4
          · rw [heq4 _ h4, mul_zero]
          · rw [hlt4 _ (by omega), mul_zero]
        have hins : Fin.insertNth 0 true top4V' = top5V := by
          funext j; refine Fin.cases ?_ ?_ j <;> simp
        rw [hrest, add_zero, g4_top, one_mul, hins] at hface
        exact hface
  -- Define `x v = ψ_κ(y v)`
  let x : Cube.Vertex 5 → PowerSeries K := fun v ↦ (psiSeries κ).subst (y v)
  have hx_const : ∀ v, PowerSeries.constantCoeff (x v) = 0 := fun v ↦
    PowerSeries.constantCoeff_subst_eq_zero (hy_const v) _ (constantCoeff_psiSeries κ)
  have hx_init : ∀ v : Cube.InitialVertex 4, x v.val = a v := by
    intro v
    dsimp [x]
    rw [hy_init v]
    dsimp [b0]
    have ha' : HasSubst (a v) := HasSubst.of_constantCoeff_zero' (ha v)
    have hθ' : HasSubst (thetaSeries κ) := HasSubst.of_constantCoeff_zero' (constantCoeff_thetaSeries κ)
    rw [← PowerSeries.subst_comp_subst_apply hθ' ha', subst_psi_theta, PowerSeries.subst_X ha']
  have hθ_x : ∀ v : Cube.Vertex 5, (thetaSeries κ).subst (x v) = y v := by
    intro v
    dsimp [x]
    have hy' : HasSubst (y v) := HasSubst.of_constantCoeff_zero' (hy_const v)
    have hψ' : HasSubst (psiSeries κ) := HasSubst.of_constantCoeff_zero' (constantCoeff_psiSeries κ)
    rw [← PowerSeries.subst_comp_subst_apply hψ' hy', subst_theta_psi, PowerSeries.subst_X hy']
  refine ⟨x, hx_init, hx_const, fun i b ↦ ?_⟩
  let f : Cube.Vertex 4 → PowerSeries K := fun v ↦ x (Fin.insertNth i b v)
  let z : Cube.Vertex 4 → PowerSeries K := fun v ↦ y (Fin.insertNth i b v)
  let F : Cube.Vertex 4 → PowerSeries (QuadExt K κ) := fun v ↦ (f v).map (QuadExt.ofR (κ := κ))
  let Z : Cube.Vertex 4 → PowerSeries (QuadExt K κ) := fun v ↦ (z v).map (QuadExt.ofR (κ := κ))
  have hF0 : ∀ v, PowerSeries.constantCoeff (F v) = 0 := fun v ↦ by
    dsimp [F, f]; rw [constantCoeff_map_eq, hx_const, map_zero]
  have hZ0 : ∀ v, PowerSeries.constantCoeff (Z v) = 0 := fun v ↦ by
    dsimp [Z, z]; rw [constantCoeff_map_eq, hy_const, map_zero]
  have hθ_odd : ∀ v : Cube.Vertex 4,
      (thetaSeries κ).subst (PowerSeries.C (g4 v) * f v) = PowerSeries.C (g4 v) * z v := by
    intro v
    have hfv : HasSubst (f v) := HasSubst.of_constantCoeff_zero' (hx_const _)
    have hcases : g4 (R := K) v = 1 ∨ g4 (R := K) v = -1 := by
      unfold g4 altSign
      rcases Nat.even_or_odd (weight v) with he | ho
      · exact Or.inl he.neg_one_pow
      · exact Or.inr ho.neg_one_pow
    rcases hcases with h1 | hneg
    · rw [h1, map_one, one_mul, one_mul]; exact hθ_x _
    · rw [hneg, map_neg, map_one, neg_one_mul, neg_one_mul]
      have hnegX : HasSubst (-PowerSeries.X : PowerSeries K) :=
        HasSubst.of_constantCoeff_zero' (by simp)
      have hsub_neg : ∀ p : PowerSeries K, PowerSeries.subst (f v) (-p) = -PowerSeries.subst (f v) p :=
        fun p ↦ by rw [← PowerSeries.coe_substAlgHom hfv, map_neg]
      have hnegf : -(f v) = PowerSeries.subst (f v) (-PowerSeries.X : PowerSeries K) := by
        rw [hsub_neg, PowerSeries.subst_X hfv]
      have hsub : PowerSeries.subst (-(f v)) (thetaSeries κ) =
          PowerSeries.subst (f v) (PowerSeries.subst (-PowerSeries.X : PowerSeries K) (thetaSeries κ)) := by
        rw [hnegf, ← PowerSeries.subst_comp_subst_apply hnegX hfv]
      rw [hsub, subst_neg_X_thetaSeries, hsub_neg, hθ_x]
  have hθQ0 : PowerSeries.constantCoeff ((thetaSeries κ).map (QuadExt.ofR (κ := κ))) = 0 := by
    rw [constantCoeff_map_eq, constantCoeff_thetaSeries, map_zero]
  have hfactor : ∀ v : Cube.Vertex 4,
      (1 + PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * F v :
          PowerSeries (QuadExt K κ)) =
        (1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * F v) *
          (PowerSeries.exp (QuadExt K κ)).subst
            (PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * Z v) := by
    intro v
    set u : PowerSeries (QuadExt K κ) := PowerSeries.C (QuadExt.ofR (g4 v)) * F v
    have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u, hF0 v]
    have hsu : HasSubst u := HasSubst.of_constantCoeff_zero' hu0
    have hsub := congrArg (PowerSeries.subst u) (one_add_s_X_eq κ)
    have hL : PowerSeries.subst u (1 + PowerSeries.C (QuadExt.s (κ := κ)) * PowerSeries.X) =
        1 + PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * F v := by
      rw [PowerSeries.subst_add hsu, ← map_one PowerSeries.C, PowerSeries.subst_C,
        PowerSeries.subst_mul hsu, PowerSeries.subst_C, PowerSeries.subst_X hsu]
      change PowerSeries.C 1 + PowerSeries.C (QuadExt.s (κ := κ)) *
          (PowerSeries.C (QuadExt.ofR (g4 v)) * F v) = _
      rw [map_one, ← mul_assoc, ← map_mul]
    have hR1 : PowerSeries.subst u (1 - PowerSeries.C (QuadExt.s (κ := κ)) * PowerSeries.X) =
        1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * F v := by
      rw [PowerSeries.subst_sub hsu, ← map_one PowerSeries.C, PowerSeries.subst_C,
        PowerSeries.subst_mul hsu, PowerSeries.subst_C, PowerSeries.subst_X hsu]
      change PowerSeries.C 1 - PowerSeries.C (QuadExt.s (κ := κ)) *
          (PowerSeries.C (QuadExt.ofR (g4 v)) * F v) = _
      rw [map_one, ← mul_assoc, ← map_mul]
    have hθu : PowerSeries.subst u ((thetaSeries κ).map (QuadExt.ofR (κ := κ))) =
        PowerSeries.C (QuadExt.ofR (g4 v)) * Z v := by
      have hu_eq : u = (PowerSeries.C (g4 v) * f v).map (QuadExt.ofR (κ := κ)) := by
        simp [u, F, map_mul]
      have hgv_subst : HasSubst (PowerSeries.C (g4 v) * f v) :=
        HasSubst.of_constantCoeff_zero' (by simp [f, hx_const])
      rw [hu_eq, subst_map_eq (QuadExt.ofR (κ := κ)) hgv_subst (thetaSeries κ), hθ_odd v, map_mul]
      simp [Z]
    have harg_subst : HasSubst (PowerSeries.C (2 * QuadExt.s (κ := κ)) *
        (thetaSeries κ).map (QuadExt.ofR (κ := κ))) :=
      HasSubst.of_constantCoeff_zero' (by simp [hθQ0])
    have harg_eq : PowerSeries.subst u (PowerSeries.C (2 * QuadExt.s (κ := κ)) *
          (thetaSeries κ).map (QuadExt.ofR (κ := κ))) =
        PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * Z v := by
      rw [PowerSeries.subst_mul hsu, PowerSeries.subst_C, hθu]
      change PowerSeries.C (2 * QuadExt.s (κ := κ)) * (PowerSeries.C (QuadExt.ofR (g4 v)) * Z v) = _
      rw [← mul_assoc, ← map_mul]
    have hR2 : PowerSeries.subst u (PowerSeries.subst
          (PowerSeries.C (2 * QuadExt.s (κ := κ)) *
            (thetaSeries κ).map (QuadExt.ofR (κ := κ)))
          (PowerSeries.exp (QuadExt K κ))) =
        PowerSeries.subst
          (PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * Z v)
          (PowerSeries.exp (QuadExt K κ)) := by
      rw [PowerSeries.subst_comp_subst_apply harg_subst hsu, harg_eq]
    rw [PowerSeries.subst_mul hsu, hL, hR1, hR2] at hsub
    exact hsub
  have hsumZ : ∑ v : Cube.Vertex 4,
      PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * Z v = 0 := by
    have hface : ∑ v : Cube.Vertex 4, PowerSeries.C (g4 v) * z v = 0 := by
      have h := hy_faces i b
      simpa only [g4, altSign, map_pow, map_neg, map_one] using h
    have hmap := congrArg (PowerSeries.map (QuadExt.ofR (κ := κ))) hface
    rw [map_sum, map_zero] at hmap
    have hrew : (∑ v : Cube.Vertex 4,
        PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * Z v) =
        PowerSeries.C (2 * QuadExt.s (κ := κ)) *
          ∑ v : Cube.Vertex 4, (PowerSeries.C (g4 v) * z v).map (QuadExt.ofR (κ := κ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [Z, map_mul, mul_assoc]
    rw [hrew, hmap, mul_zero]
  have hprod_eq :
      (∏ v : Cube.Vertex 4,
        (1 + PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * F v :
          PowerSeries (QuadExt K κ))) =
      ∏ v : Cube.Vertex 4,
        (1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * F v) := by
    calc (∏ v : Cube.Vertex 4,
            (1 + PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * F v))
        = ∏ v : Cube.Vertex 4,
            ((1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * F v) *
              (PowerSeries.exp (QuadExt K κ)).subst
                (PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * Z v)) :=
          Finset.prod_congr rfl fun v _ ↦ hfactor v
      _ = (∏ v : Cube.Vertex 4,
            (1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * F v)) *
          (∏ v : Cube.Vertex 4,
            (PowerSeries.exp (QuadExt K κ)).subst
              (PowerSeries.C (2 * QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * Z v)) :=
          Finset.prod_mul_distrib
      _ = (∏ v : Cube.Vertex 4,
            (1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * F v)) * 1 := by
          rw [prod_subst_exp _ _ (fun v _ ↦ by simp [hZ0 v]), hsumZ,
            PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp,
            map_one, map_one]
      _ = _ := mul_one _
  have hQeq := congrArg QuadExt.ofPowerSeries hprod_eq
  rw [map_prod, map_prod] at hQeq
  have hgC : ∀ v : Cube.Vertex 4, altSign (PowerSeries K) v = PowerSeries.C (g4 v) := fun v ↦ by
    simp [altSign, g4]
  have hterm_plus : ∀ v : Cube.Vertex 4,
      QuadExt.ofPowerSeries (1 + PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * F v) =
        1 + QuadExt.s (κ := PowerSeries.C κ) * QuadExt.ofR (altSign (PowerSeries K) v * f v) := by
    intro v
    rw [map_add, map_one, map_mul, QuadExt.ofPowerSeries_C, QuadExt.ofPowerSeries_map_ofR, hgC v]
    apply QuadExt.ext <;> simp [mul_comm]
  have hterm_minus : ∀ v : Cube.Vertex 4,
      QuadExt.ofPowerSeries (1 - PowerSeries.C (QuadExt.s (κ := κ) * QuadExt.ofR (g4 v)) * F v) =
        QuadExt.conj
          (1 + QuadExt.s (κ := PowerSeries.C κ) * QuadExt.ofR (altSign (PowerSeries K) v * f v)) := by
    intro v
    rw [map_sub, map_one, map_mul, QuadExt.ofPowerSeries_C, QuadExt.ofPowerSeries_map_ofR, hgC v]
    apply QuadExt.ext <;> simp [mul_comm]
  rw [Finset.prod_congr rfl fun v _ ↦ hterm_plus v,
    Finset.prod_congr rfl fun v _ ↦ hterm_minus v, ← map_prod] at hQeq
  set P : QuadExt (PowerSeries K) (PowerSeries.C κ) :=
    ∏ v : Cube.Vertex 4,
      (1 + QuadExt.s (κ := PowerSeries.C κ) * QuadExt.ofR (altSign (PowerSeries K) v * f v))
  have hsnd : P.snd = -P.snd := congrArg QuadExt.snd hQeq
  have h2 : (2 : PowerSeries K) * P.snd = 0 := by linear_combination hsnd
  have hP0 : P.snd = 0 := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) h2
    have h2c : (2 : PowerSeries K) = PowerSeries.C (2 : K) := (map_ofNat PowerSeries.C 2).symm
    rw [h2c, PowerSeries.coeff_C_mul, map_zero] at hn
    exact (mul_eq_zero.mp hn).resolve_left (by norm_num)
  have hPsnd : P.snd = MvPolynomial.eval₂ PowerSeries.C f (Qκ κ) := by
    rw [eval₂_C_Qκ_eq_eval,
      ← QuadExt.prod_one_add_s_snd_4 (R := PowerSeries K) (κ := PowerSeries.C κ) f]
  exact hPsnd.symm.trans hP0

/-! ## Formal 5-cube consistency under Möbius transformation -/

/-- If a multiaffine polynomial `P` has zero-constant-term formal 5-cube completions, then so does
`mobiusTransform t P`. -/
theorem exists_series_completion_mobius {K : Type*} [Field K]
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1) (t : K)
    (hcomp : ∀ a : Cube.InitialData 4 (PowerSeries K),
      (∀ v, PowerSeries.constantCoeff (a v) = 0) →
      ∃ x : Cube.Vertex 5 → PowerSeries K,
        (∀ v : Cube.InitialVertex 4, x v.val = a v) ∧
        (∀ v, PowerSeries.constantCoeff (x v) = 0) ∧
        ∀ (i : Fin 5) (b : Bool),
          MvPolynomial.eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0)
    (b : Cube.InitialData 4 (PowerSeries K))
    (hb : ∀ v, PowerSeries.constantCoeff (b v) = 0) :
    ∃ y : Cube.Vertex 5 → PowerSeries K,
      (∀ v : Cube.InitialVertex 4, y v.val = b v) ∧
      (∀ v, PowerSeries.constantCoeff (y v) = 0) ∧
      ∀ (i : Fin 5) (c : Bool),
        MvPolynomial.eval₂ PowerSeries.C (fun v ↦ y (Fin.insertNth i c v))
          (mobiusTransform t P) = 0 := by
  let a : Cube.InitialData 4 (PowerSeries K) :=
    fun v ↦ b v * (1 + PowerSeries.C t * b v)⁻¹
  have ha : ∀ v, PowerSeries.constantCoeff (a v) = 0 := fun v ↦ by
    simp [a, hb v]
  obtain ⟨x, hx_init, hx_const, hx_faces⟩ := hcomp a ha
  let y : Cube.Vertex 5 → PowerSeries K :=
    fun v ↦ x v * (1 - PowerSeries.C t * x v)⁻¹
  have h1mx : ∀ v, PowerSeries.constantCoeff (1 - PowerSeries.C t * x v) ≠ 0 := fun v ↦ by
    simp [hx_const v]
  have hmul_cancel : ∀ v, (1 - PowerSeries.C t * x v) * (1 - PowerSeries.C t * x v)⁻¹ = 1 :=
    fun v ↦ PowerSeries.mul_inv_cancel _ (h1mx v)
  have h1py_inv : ∀ v, (1 + PowerSeries.C t * y v) * (1 - PowerSeries.C t * x v) = 1 := by
    intro v
    dsimp [y]
    calc (1 + PowerSeries.C t * (x v * (1 - PowerSeries.C t * x v)⁻¹)) *
            (1 - PowerSeries.C t * x v)
        = (1 - PowerSeries.C t * x v) +
            PowerSeries.C t * x v *
              ((1 - PowerSeries.C t * x v) * (1 - PowerSeries.C t * x v)⁻¹) := by ring
      _ = (1 - PowerSeries.C t * x v) + PowerSeries.C t * x v * 1 := by rw [hmul_cancel v]
      _ = 1 := by ring
  have hy_prod : ∀ v, y v * (1 - PowerSeries.C t * x v) = x v := by
    intro v
    dsimp [y]
    calc x v * (1 - PowerSeries.C t * x v)⁻¹ * (1 - PowerSeries.C t * x v)
        = x v * ((1 - PowerSeries.C t * x v) * (1 - PowerSeries.C t * x v)⁻¹) := by ring
      _ = x v * 1 := by rw [hmul_cancel v]
      _ = x v := mul_one _
  refine ⟨y, ?_, ?_, ?_⟩
  · intro v
    dsimp [y]
    rw [hx_init v]
    dsimp [a]
    have h1pb : PowerSeries.constantCoeff (1 + PowerSeries.C t * b v) ≠ 0 := by
      simp [hb v]
    have hcancel_b : (1 + PowerSeries.C t * b v) * (1 + PowerSeries.C t * b v)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ h1pb
    have hrel : (1 - PowerSeries.C t * (b v * (1 + PowerSeries.C t * b v)⁻¹)) *
        (1 + PowerSeries.C t * b v) = 1 := by
      calc (1 - PowerSeries.C t * (b v * (1 + PowerSeries.C t * b v)⁻¹)) *
              (1 + PowerSeries.C t * b v)
          = (1 + PowerSeries.C t * b v) -
              PowerSeries.C t * b v *
                ((1 + PowerSeries.C t * b v) * (1 + PowerSeries.C t * b v)⁻¹) := by ring
        _ = (1 + PowerSeries.C t * b v) - PowerSeries.C t * b v * 1 := by rw [hcancel_b]
        _ = 1 := by ring
    have hinv_eq : (1 - PowerSeries.C t * (b v * (1 + PowerSeries.C t * b v)⁻¹))⁻¹ =
        1 + PowerSeries.C t * b v := by
      rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [hb v])]
      rw [mul_comm]
      exact hrel
    rw [hinv_eq]
    calc b v * (1 + PowerSeries.C t * b v)⁻¹ * (1 + PowerSeries.C t * b v)
        = b v * ((1 + PowerSeries.C t * b v) * (1 + PowerSeries.C t * b v)⁻¹) := by ring
      _ = b v * 1 := by rw [hcancel_b]
      _ = b v := mul_one _
  · intro v
    simp [y, hx_const v]
  · intro i c
    rw [eval₂_mobiusTransform PowerSeries.C t hP
      (fun v ↦ y (Fin.insertNth i c v))
      (fun v ↦ 1 - PowerSeries.C t * x (Fin.insertNth i c v))
      (fun v ↦ h1py_inv _)]
    have hfun : (fun v ↦ y (Fin.insertNth i c v) *
        (1 - PowerSeries.C t * x (Fin.insertNth i c v))) =
        fun v ↦ x (Fin.insertNth i c v) := funext fun v ↦ hy_prod _
    rw [hfun, hx_faces i c, mul_zero]

end IntegrableSystems.BHCC.AllMinusAllDeg
