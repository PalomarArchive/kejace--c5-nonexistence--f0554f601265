/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0N01Step0
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapIntersection
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Theorem N01, Case (i): Rational Specialization Engines and Exclusion of `F_b ≠ 0`

Provides the reusable algebraic engines shared by Cases (i), (ii-a), and (ii-b) of Theorem N01:
1. `LocalHom σ`: localization of `K[X_n]` at `{ f | σ f ≠ 0 }` for any specialization `σ : K[X_n] →ₐ[K] R`
   into a field `R`, giving a clean simultaneous embedding into `K(n)` and specialization into `R`.
2. `liftAlgHomOfAlgIndep` & `fracDeriv_lift_eq_of_exclusive`: pulling back `fracDeriv` along an
   algebraically independent rational substitution when a coordinate appears exclusively in one slot.
3. `univariate_sub_mul_ne_zero_of_algIndep` & `isAlgebraic_slot_of_rational_eq`: deducing
   algebraicity of one slot in `R(a) = z * S(a)` from `fracDeriv i (R / S) ≠ 0` and algebraic
   independence of the remaining slots.
4. `exists_algClosure_lift` & `fracDeriv_eq_zero_of_isAlgebraic_coordinateField`: lifting
   a rational parametrization into `AlgebraicClosure (K(n))` and descending F3 algebraicity to
   a zero `fracDeriv`.
5. `face0_param_vanish`: generic upper-face vanishing on any rational parameter space containing
   the layered point `baseInit x` where `A₁₅(Ψ₀) = B₁₅(Ψ₀) = 0`.
6. **Case (i) (`false_of_van01_Fb_ne_zero`):** excludes `fracDeriv 0 (RF / SF) ≠ 0` via the
   24-parameter pullback `Z_V`, component preservation `ker(Ψ₁|Z_V) = ker(paramV)`, F3 on
   `S₂ ∩ S₃ ∩ S₄ = {ye, y0, y1, y01}`, and `(F1)` at `l₃` (`y013`).
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01

open MvPolynomial Matrix
open IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open UnitLinks Bootstrap
open Function hiding eval

variable {K : Type*} [Field K]

/-! ## Section 1: Reusable Localization, Differentiation, and Algebraic-Closure Engines -/

section Engines

/-- Shorthand for the coordinate `X j` inside `FractionRing (MvPolynomial (Fin n) K)`. -/
def Xfrac {n : ℕ} (j : Fin n) : FractionRing (MvPolynomial (Fin n) K) :=
  algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (X j)

/-- Helper: `algebraMap (rename f P) = aeval (Xfrac ∘ f) P`. -/
theorem algebraMap_rename_eq_aeval {α : Type*} {n : ℕ} (f : α → Fin n) (P : MvPolynomial α K) :
    algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (rename f P) =
      aeval (fun a ↦ Xfrac (K := K) (f a)) P := by
  change ((IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
    (FractionRing (MvPolynomial (Fin n) K))).comp (rename f)) P = aeval _ P
  congr 1; apply MvPolynomial.algHom_ext; intro a; simp [Xfrac]

theorem comp_rename_eq_aeval {α β R : Type*} [CommRing R] [Algebra K R]
    (φ : MvPolynomial β K →ₐ[K] R) (f : α → β) :
    φ.comp (rename f) = aeval (fun a ↦ φ (X (f a))) := by
  apply MvPolynomial.algHom_ext; intro a; simp

private theorem eval_eq_of_deg0' {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K} {v : σ}
    (h0 : P.degreeOf v = 0) {f g : σ → K} (h : ∀ w ≠ v, f w = g w) :
    eval f P = eval g P :=
  eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) h0 h

/-- Multiplicative submonoid of polynomials not killed by a `K`-algebra hom `σ : K[X_n] →ₐ[K] R`
into a field `R`. -/
def nonvanHom {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) : Submonoid (MvPolynomial (Fin n) K) where
  carrier := { f | σ f ≠ 0 }
  mul_mem' {a b} ha hb := by change σ (a * b) ≠ 0; rw [map_mul]; exact mul_ne_zero ha hb
  one_mem' := by change σ 1 ≠ 0; rw [map_one]; exact one_ne_zero

/-- The subring of rational functions in `K(n)` regular along `σ`. -/
abbrev LocalHom {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) :=
  Localization (nonvanHom σ)

/-- Canonical `K`-algebra embedding `LocalHom σ ↪ FractionRing (MvPolynomial (Fin n) K)`. -/
def toFracHom {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) :
    LocalHom σ →ₐ[K] FractionRing (MvPolynomial (Fin n) K) :=
  IsLocalization.liftAlgHom (M := nonvanHom σ) (S := LocalHom σ)
    (f := IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))
    (fun ⟨y, hy⟩ ↦ by
      have hy0 : y ≠ 0 := fun h0 ↦ hy (by rw [h0, map_zero])
      exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hy0)).isUnit)

/-- Specialization `K`-algebra hom `LocalHom σ →ₐ[K] R`. -/
def specHom {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) : LocalHom σ →ₐ[K] R :=
  IsLocalization.liftAlgHom (M := nonvanHom σ) (S := LocalHom σ) (f := σ)
    (fun ⟨_, hy⟩ ↦ hy.isUnit)

@[simp] theorem toFracHom_algebraMap {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) (P : MvPolynomial (Fin n) K) :
    toFracHom σ (algebraMap (MvPolynomial (Fin n) K) (LocalHom σ) P) =
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) P :=
  IsLocalization.lift_eq _ P

@[simp] theorem specHom_algebraMap {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) (P : MvPolynomial (Fin n) K) :
    specHom σ (algebraMap (MvPolynomial (Fin n) K) (LocalHom σ) P) = σ P :=
  IsLocalization.lift_eq _ P

theorem toFracHom_injective {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) : Function.Injective (toFracHom σ) := by
  have hle : nonvanHom σ ≤ nonZeroDivisors (MvPolynomial (Fin n) K) := fun y hy ↦
    mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ hy (by rw [h0, map_zero]))
  intro a b hab
  obtain ⟨⟨pa, qa⟩, rfl⟩ := IsLocalization.mk'_surjective (nonvanHom σ) a
  obtain ⟨⟨pb, qb⟩, rfl⟩ := IsLocalization.mk'_surjective (nonvanHom σ) b
  have hmk : ∀ (p : MvPolynomial (Fin n) K) (q : nonvanHom σ),
      toFracHom σ (IsLocalization.mk' (LocalHom σ) p q) =
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) p /
          algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) q.1 := by
    intro p q
    have hq0 : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) q.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hle q.2)
    apply eq_div_of_mul_eq hq0
    have h1 := congrArg (toFracHom σ) (IsLocalization.mk'_spec' (LocalHom σ) p q)
    rw [map_mul] at h1
    rw [mul_comm]
    simpa only [toFracHom, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IsScalarTower.coe_toAlgHom'] using h1
  rw [hmk, hmk] at hab
  have hqa : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) qa.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hle qa.2)
  have hqb : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) qb.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hle qb.2)
  rw [div_eq_div_iff hqa hqb, ← map_mul, ← map_mul] at hab
  have heq : pa * qb.1 = pb * qa.1 :=
    IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) hab
  rw [IsLocalization.mk'_eq_iff_eq]
  congr 1; linear_combination heq

/-- Construct an element `P / Q` in `LocalHom σ` when `σ Q ≠ 0`. -/
def mkLocal {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) (P Q : MvPolynomial (Fin n) K) (hQ : σ Q ≠ 0) :
    LocalHom σ :=
  IsLocalization.mk' (LocalHom σ) P (⟨Q, hQ⟩ : nonvanHom σ)

theorem toFracHom_mkLocal {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) (P Q : MvPolynomial (Fin n) K) (hQ : σ Q ≠ 0) :
    toFracHom σ (mkLocal σ P Q hQ) =
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) P /
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q := by
  have hQ0 : Q ≠ 0 := fun h0 ↦ hQ (by rw [h0, map_zero])
  have hmQ : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hQ0)
  apply eq_div_of_mul_eq hmQ
  have h1 := congrArg (toFracHom σ) (IsLocalization.mk'_spec' (LocalHom σ) P (⟨Q, hQ⟩ : nonvanHom σ))
  rw [map_mul] at h1
  rw [mul_comm]
  simpa only [mkLocal, toFracHom, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IsScalarTower.coe_toAlgHom'] using h1

theorem specHom_mkLocal {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) (P Q : MvPolynomial (Fin n) K) (hQ : σ Q ≠ 0) :
    specHom σ (mkLocal σ P Q hQ) = σ P / σ Q := by
  apply eq_div_of_mul_eq hQ
  have h1 := congrArg (specHom σ) (IsLocalization.mk'_spec' (LocalHom σ) P (⟨Q, hQ⟩ : nonvanHom σ))
  rw [map_mul] at h1
  rw [mul_comm]
  simpa only [mkLocal, specHom, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h1

theorem isUnit_of_specHom_ne_zero {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) {b : LocalHom σ} (hb : specHom σ b ≠ 0) : IsUnit b := by
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective (nonvanHom σ) b
  have hp : σ p ≠ 0 := by
    intro hp0
    apply hb
    have h1 := specHom_mkLocal σ p q.1 q.2
    simp only [mkLocal] at h1
    rw [h1, hp0, zero_div]
  let p' : nonvanHom σ := ⟨p, hp⟩
  refine ⟨⟨IsLocalization.mk' (LocalHom σ) p q,
    IsLocalization.mk' (LocalHom σ) q.1 p', ?_, ?_⟩, rfl⟩
  · rw [← IsLocalization.mk'_mul, show p * q.1 = (q * p').1 by simp [p', mul_comm],
      IsLocalization.mk'_self']
  · rw [← IsLocalization.mk'_mul, show q.1 * p = (p' * q).1 by simp [p', mul_comm],
      IsLocalization.mk'_self']

/-- Divide two elements of `LocalHom σ` when `specHom σ b ≠ 0`! -/
def divLocal {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) (a b : LocalHom σ) (hb : specHom σ b ≠ 0) :
    LocalHom σ :=
  a * ↑((isUnit_of_specHom_ne_zero σ hb).unit⁻¹)

theorem toFracHom_divLocal {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) (a b : LocalHom σ) (hb : specHom σ b ≠ 0) :
    toFracHom σ (divLocal σ a b hb) = toFracHom σ a / toFracHom σ b := by
  have hb0 : toFracHom σ b ≠ 0 := fun h0 ↦ hb (by
    have : b = 0 := toFracHom_injective σ (h0.trans (map_zero _).symm)
    rw [this, map_zero])
  apply eq_div_of_mul_eq hb0
  unfold divLocal
  have hinv : (↑((isUnit_of_specHom_ne_zero σ hb).unit⁻¹) : LocalHom σ) * b = 1 := by
    simpa only [IsUnit.unit_spec] using Units.inv_mul (isUnit_of_specHom_ne_zero σ hb).unit
  rw [map_mul, mul_assoc, ← map_mul, hinv, map_one, mul_one]

theorem specHom_divLocal {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) (a b : LocalHom σ) (hb : specHom σ b ≠ 0) :
    specHom σ (divLocal σ a b hb) = specHom σ a / specHom σ b := by
  apply eq_div_of_mul_eq hb
  unfold divLocal
  have hinv : (↑((isUnit_of_specHom_ne_zero σ hb).unit⁻¹) : LocalHom σ) * b = 1 := by
    simpa only [IsUnit.unit_spec] using Units.inv_mul (isUnit_of_specHom_ne_zero σ hb).unit
  rw [map_mul, mul_assoc, ← map_mul, hinv, map_one, mul_one]

theorem toFracHom_ne_zero_of_specHom_ne_zero {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) {u : LocalHom σ} (hu : specHom σ u ≠ 0) :
    toFracHom σ u ≠ 0 := fun h0 ↦ hu (by
  have : u = 0 := toFracHom_injective σ (h0.trans (map_zero _).symm)
  rw [this, map_zero])

theorem ker_le_of_specHom {α : Type*} {n : ℕ} {R : Type*} [Field R] [Algebra K R]
    (σ : MvPolynomial (Fin n) K →ₐ[K] R) (φ : MvPolynomial α K →ₐ[K] LocalHom σ) :
    RingHom.ker ((toFracHom σ).comp φ).toRingHom ≤ RingHom.ker ((specHom σ).comp φ).toRingHom := by
  intro P hP
  change specHom σ (φ P) = 0
  have h0 : φ P = 0 := toFracHom_injective σ (hP.trans (map_zero _).symm)
  rw [h0, map_zero]

/-- Lift an algebraically independent `K`-algebra hom `aeval u : K[k] →ₐ[K] E` (into any field `E`)
to the rational function field `K(k) →ₐ[K] E`. -/
def liftAlgHomOfAlgIndep {k : ℕ} {E : Type*} [Field E] [Algebra K E]
    (u : Fin k → E) (hinj : ∀ F : MvPolynomial (Fin k) K, aeval u F = 0 → F = 0) :
    FractionRing (MvPolynomial (Fin k) K) →ₐ[K] E :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors (MvPolynomial (Fin k) K))
    (S := FractionRing (MvPolynomial (Fin k) K)) (f := aeval u)
    (fun ⟨y, hy⟩ ↦ by
      have hy0 : aeval u y ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hy (hinj y h0)
      exact hy0.isUnit)

theorem liftAlgHomOfAlgIndep_algebraMap {k : ℕ} {E : Type*} [Field E] [Algebra K E]
    (u : Fin k → E) (hinj : ∀ F : MvPolynomial (Fin k) K, aeval u F = 0 → F = 0)
    (P : MvPolynomial (Fin k) K) :
    liftAlgHomOfAlgIndep u hinj (algebraMap (MvPolynomial (Fin k) K) _ P) = aeval u P := by
  simp [liftAlgHomOfAlgIndep]

/-- If `emb : K(k) →ₐ[K] K(n)` lifts `aeval u` and coordinate `c` appears ONLY in `u r = X c`,
then `fracDeriv c (emb f) = emb (fracDeriv r f)`! -/
theorem fracDeriv_lift_eq_of_exclusive {k n : ℕ}
    (u : Fin k → FractionRing (MvPolynomial (Fin n) K))
    (hinj : ∀ F : MvPolynomial (Fin k) K, aeval u F = 0 → F = 0)
    (r : Fin k) (c : Fin n)
    (hur : u r = algebraMap (MvPolynomial (Fin n) K) _ (X c))
    (hother : ∀ r' : Fin k, r' ≠ r → fracDeriv c (u r') = 0)
    (f : FractionRing (MvPolynomial (Fin k) K)) :
    fracDeriv c (liftAlgHomOfAlgIndep u hinj f) =
      liftAlgHomOfAlgIndep u hinj (fracDeriv r f) := by
  have hpoly (P : MvPolynomial (Fin k) K) :
      fracDeriv c (aeval u P) = aeval u (pderiv r P) := by
    rw [fracDeriv_aeval]
    rw [Finset.sum_eq_single r]
    · rw [hur, fracDeriv_algebraMap, pderiv_X, Pi.single_eq_same, map_one, mul_one]
    · intro r' _ hr'
      rw [hother r' hr', mul_zero]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  obtain ⟨P, D, hDmem, hEq⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin k) K) f
  rw [← hEq]
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hDmem
  have huD : aeval u D ≠ 0 := fun h0 ↦ hD0 (hinj D h0)
  rw [map_div₀, liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap,
    fracDeriv_div r P D hD0, map_div₀, map_pow, liftAlgHomOfAlgIndep_algebraMap,
    liftAlgHomOfAlgIndep_algebraMap, map_sub, map_mul, map_mul]
  -- Now compute `fracDeriv c (aeval u P / aeval u D)` via `fracDeriv_mul`:
  have hquot (a b : FractionRing (MvPolynomial (Fin n) K)) (hb : b ≠ 0) :
      fracDeriv c (a / b) = (fracDeriv c a * b - a * fracDeriv c b) / b ^ 2 := by
    have h1 := congrArg (fracDeriv c) (div_mul_cancel₀ a hb)
    rw [fracDeriv_mul] at h1
    have h2 : fracDeriv c (a / b) * b = fracDeriv c a - (a / b) * fracDeriv c b := by
      linear_combination h1
    apply eq_div_of_mul_eq (pow_ne_zero 2 hb)
    calc fracDeriv c (a / b) * b ^ 2
        = (fracDeriv c (a / b) * b) * b := by ring
      _ = (fracDeriv c a - (a / b) * fracDeriv c b) * b := by rw [h2]
      _ = fracDeriv c a * b - ((a / b) * b) * fracDeriv c b := by ring
      _ = fracDeriv c a * b - a * fracDeriv c b := by rw [div_mul_cancel₀ a hb]
  rw [hquot _ _ huD, hpoly P, hpoly D]

/-- **Univariate nonvanishing lemma:** if `fracDeriv i (R / S) ≠ 0` and the other `d - 1`
coordinates `u : {j : Fin d // j ≠ i} → E` are algebraically independent over `K`, then for
EVERY `z : E`, the univariate polynomial `R(u, T) - z * S(u, T) ∈ E[T]` is nonzero! -/
theorem univariate_sub_mul_ne_zero_of_algIndep {d : ℕ} {E : Type*} [Field E] [Algebra K E]
    (R S : MvPolynomial (Fin d) K) (hS : S ≠ 0) (i : Fin d)
    (hderiv : fracDeriv i
      (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) R /
       algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) S) ≠ 0)
    (u : {j : Fin d // j ≠ i} → E)
    (hindep : ∀ F : MvPolynomial {j : Fin d // j ≠ i} K, aeval u F = 0 → F = 0)
    (z : E) :
    let sub : Fin d → Polynomial E := fun j ↦
      if hj : j = i then Polynomial.X else Polynomial.C (u ⟨j, hj⟩)
    aeval sub R - Polynomial.C z * aeval sub S ≠ 0 := by
  intro sub hz
  have hEq : aeval sub R = Polynomial.C z * aeval sub S := sub_eq_zero.mp hz
  -- Polynomial derivative of `aeval sub P` equals `aeval sub (pderiv i P)`!
  have hder (P : MvPolynomial (Fin d) K) :
      (aeval sub P).derivative = aeval sub (pderiv i P) := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, pderiv_C, map_zero]
      change (Polynomial.C (algebraMap K E a)).derivative = 0
      exact Polynomial.derivative_C
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, pderiv_mul, pderiv_X, ih]
      by_cases hj : j = i
      · subst hj
        simp only [sub, ↓reduceDIte, Polynomial.derivative_X, Pi.single_eq_same, mul_one,
          map_add, map_mul, aeval_X]
      · simp only [sub, hj, ↓reduceDIte, Polynomial.derivative_C, Pi.single_eq_of_ne hj,
          mul_zero, map_mul, aeval_X, add_zero]
  have hEq' := congrArg Polynomial.derivative hEq
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    hder R, hder S] at hEq'
  have hW : aeval sub (pderiv i R * S - R * pderiv i S) = 0 := by
    rw [map_sub, map_mul, map_mul, hEq, hEq']; ring
  -- `aeval sub : MvPolynomial (Fin d) K → Polynomial E` is INJECTIVE because `u` is alg indep!
  have hsub_inj : ∀ P : MvPolynomial (Fin d) K, aeval sub P = 0 → P = 0 := by
    intro P hP
    -- Express `P` as a univariate polynomial in `X i` with coefficients in `K[{j // j ≠ i}]`:
    let e1 : Fin d ≃ Option {j : Fin d // j ≠ i} :=
      { toFun := fun j ↦ if hj : j = i then none else some ⟨j, hj⟩
        invFun := fun o ↦ o.elim i Subtype.val
        left_inv := fun j ↦ by by_cases hj : j = i <;> simp [hj]
        right_inv := fun o ↦ by cases o with | none => simp | some v => simp [v.2] }
    let φ : MvPolynomial (Fin d) K ≃ₐ[K] Polynomial (MvPolynomial {j : Fin d // j ≠ i} K) :=
      (renameEquiv K e1).trans (optionEquivLeft K {j : Fin d // j ≠ i})
    have hcomm : ∀ Q : MvPolynomial (Fin d) K,
        aeval sub Q = (φ Q).map (aeval u).toRingHom := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a =>
        simp only [φ, AlgEquiv.trans_apply, renameEquiv_apply, rename_C,
          optionEquivLeft_C, Polynomial.map_C, aeval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [IsScalarTower.algebraMap_apply K E (Polynomial E), Polynomial.algebraMap_eq]
      | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
      | mul_X p j ih =>
        simp only [map_mul, Polynomial.map_mul, ih]
        congr 1
        by_cases hj : j = i
        · subst hj
          simp [φ, e1, sub]
        · simp [φ, e1, sub, hj]
    rw [hcomm P] at hP
    have hφ0 : φ P = 0 := by
      apply Polynomial.ext
      intro k
      have hk := congrArg (fun q : Polynomial E ↦ q.coeff k) hP
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe] at hk
      rw [Polynomial.coeff_zero]
      exact hindep _ hk
    exact φ.injective (hφ0.trans (map_zero φ).symm)
  have hnum0 : pderiv i R * S - R * pderiv i S = 0 := hsub_inj _ hW
  apply hderiv
  rw [fracDeriv_div i R S hS, hnum0, map_zero, zero_div]

/-- Corollary: if `aeval a R = z * aeval a S` in `E`, `∀ j ≠ i, a j ∈ H`, `z ∈ H`, and
`(a j)_{j ≠ i}` is algebraically independent over `K`, then `IsAlgebraic H (a i)`. -/
theorem isAlgebraic_slot_of_rational_eq {d : ℕ} {E : Type*} [Field E] [Algebra K E]
    (H : IntermediateField K E)
    (R S : MvPolynomial (Fin d) K) (hS : S ≠ 0) (i : Fin d)
    (hderiv : fracDeriv i
      (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) R /
       algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) S) ≠ 0)
    (a : Fin d → E) (z : E)
    (haH : ∀ j : Fin d, j ≠ i → a j ∈ H) (hzH : z ∈ H)
    (heq : aeval a R = z * aeval a S)
    (hindep : ∀ F : MvPolynomial {j : Fin d // j ≠ i} K,
      aeval (fun v : {j : Fin d // j ≠ i} ↦ a v.1) F = 0 → F = 0) :
    IsAlgebraic H (a i) := by
  let subH : Fin d → Polynomial H := fun j ↦
    if hj : j = i then Polynomial.X else Polynomial.C ⟨a j, haH j hj⟩
  let P : Polynomial H := aeval subH R - Polynomial.C ⟨z, hzH⟩ * aeval subH S
  have hmap : P.map (algebraMap H E) =
      aeval (fun j ↦ if hj : j = i then Polynomial.X else Polynomial.C (a j)) R -
        Polynomial.C z *
          aeval (fun j ↦ if hj : j = i then Polynomial.X else Polynomial.C (a j)) S := by
    have hcomp (Q : MvPolynomial (Fin d) K) :
        (aeval subH Q).map (algebraMap H E) =
          aeval (fun j ↦ if hj : j = i then Polynomial.X else Polynomial.C (a j)) Q := by
      let hm : MvPolynomial (Fin d) K →ₐ[K] Polynomial E :=
        (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K H E)).comp (aeval subH)
      change hm Q = _
      congr 1
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i <;> simp [hm, subH, hj]
    simp only [P, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, hcomp]
    rfl
  have hP0 : P ≠ 0 := fun hz ↦
    univariate_sub_mul_ne_zero_of_algIndep R S hS i hderiv (fun v ↦ a v.1) hindep z
      (by rw [← hmap, hz, Polynomial.map_zero])
  have hroot : Polynomial.aeval (a i) P = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap]
    have hev (Q : MvPolynomial (Fin d) K) :
        Polynomial.eval (a i)
          (aeval (fun j ↦ if hj : j = i then Polynomial.X else Polynomial.C (a j)) Q) =
          aeval a Q := by
      change (Polynomial.aeval (a i)).restrictScalars K (aeval _ Q) = aeval a Q
      rw [← AlgHom.comp_apply]
      congr 1
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hev, heq, sub_self]
  exact ⟨P, hP0, hroot⟩

/-- Lift a rational parametrization `f : K[15] →ₐ[K] K(m)` over a matching prime `ker f = ker g`
into `AlgebraicClosure (K(n))`, given that every generator `X j` of `K(m)` is algebraic over
the image subfield `im(f)`. -/
theorem exists_algClosure_lift {m n : ℕ}
    (f : MvPolynomial (Fin 15) K →ₐ[K] FractionRing (MvPolynomial (Fin m) K))
    (g : MvPolynomial (Fin 15) K →ₐ[K] FractionRing (MvPolynomial (Fin n) K))
    (hker : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom)
    (halg : ∀ j : Fin m,
      IsAlgebraic (IntermediateField.adjoin K (Set.range fun r : Fin 15 ↦ f (X r)))
        (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) (X j))) :
    ∃ ι : FractionRing (MvPolynomial (Fin m) K) →ₐ[K]
        AlgebraicClosure (FractionRing (MvPolynomial (Fin n) K)),
      ∀ P : MvPolynomial (Fin 15) K,
        ι (f P) = algebraMap (FractionRing (MvPolynomial (Fin n) K)) _ (g P) := by
  let p : Ideal (MvPolynomial (Fin 15) K) := RingHom.ker f.toRingHom
  have : p.IsPrime := RingHom.ker_isPrime f.toRingHom
  let R := MvPolynomial (Fin 15) K ⧸ p
  have : IsDomain R := Ideal.Quotient.isDomain p
  let F_R := FractionRing R
  let _ : Field F_R := inferInstance
  let fbar : R →+* FractionRing (MvPolynomial (Fin m) K) :=
    Ideal.Quotient.lift p f.toRingHom fun _ h ↦ h
  have hfbar_inj : Function.Injective fbar := by
    intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq.mpr
    change f (a - b) = 0
    rw [map_sub, sub_eq_zero]
    exact hab
  let gbar : R →+* FractionRing (MvPolynomial (Fin n) K) :=
    Ideal.Quotient.lift p g.toRingHom fun x hx ↦ by
      have : x ∈ RingHom.ker g.toRingHom := (SetLike.ext_iff.mp hker x).mp hx
      exact this
  have hgbar_inj : Function.Injective gbar := by
    intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq.mpr
    change a - b ∈ RingHom.ker f.toRingHom
    rw [hker]
    change g (a - b) = 0
    rw [map_sub, sub_eq_zero]
    exact hab
  let embF : F_R →+* FractionRing (MvPolynomial (Fin m) K) := IsFractionRing.lift hfbar_inj
  let embG : F_R →+* FractionRing (MvPolynomial (Fin n) K) := IsFractionRing.lift hgbar_inj
  let _ : Algebra F_R (FractionRing (MvPolynomial (Fin m) K)) := embF.toAlgebra
  let E := AlgebraicClosure (FractionRing (MvPolynomial (Fin n) K))
  let _ : Algebra F_R E := ((algebraMap (FractionRing (MvPolynomial (Fin n) K)) E).comp embG).toAlgebra
  have hembF_mk (P : MvPolynomial (Fin 15) K) :
      embF (algebraMap R F_R (Ideal.Quotient.mk p P)) = f P := by
    rw [IsFractionRing.lift_algebraMap]; rfl
  have hembG_mk (P : MvPolynomial (Fin 15) K) :
      embG (algebraMap R F_R (Ideal.Quotient.mk p P)) = g P := by
    rw [IsFractionRing.lift_algebraMap]; rfl
  -- Show `IntermediateField.adjoin K (Set.range (f ∘ X))` embeds into `embF.range`:
  let Hf := IntermediateField.adjoin K (Set.range fun r : Fin 15 ↦ f (X r))
  have hHf_sub : ∀ z : Hf, ∃ q : F_R, embF q = z.1 := by
    intro ⟨z, hz⟩
    refine IntermediateField.adjoin_induction (F := K)
      (motive := fun w _ ↦ ∃ q : F_R, embF q = w) ?_ ?_ ?_ ?_ ?_ hz
    · rintro w ⟨r, rfl⟩
      exact ⟨algebraMap R F_R (Ideal.Quotient.mk p (X r)), hembF_mk (X r)⟩
    · intro c
      refine ⟨algebraMap R F_R (Ideal.Quotient.mk p (C c)), ?_⟩
      rw [hembF_mk, ← MvPolynomial.algebraMap_eq, f.commutes]
    · rintro x y _ _ ⟨qx, rfl⟩ ⟨qy, rfl⟩
      exact ⟨qx + qy, map_add embF qx qy⟩
    · rintro x _ ⟨qx, rfl⟩
      exact ⟨qx⁻¹, map_inv₀ embF qx⟩
    · rintro x y _ _ ⟨qx, rfl⟩ ⟨qy, rfl⟩
      exact ⟨qx * qy, map_mul embF qx qy⟩
  have hHf_to_FR : ∀ {w : FractionRing (MvPolynomial (Fin m) K)},
      IsAlgebraic Hf w → IsAlgebraic F_R w := by
    intro w ⟨P, hP0, hPw⟩
    let liftCoeff : Hf → F_R := fun z ↦ Classical.choose (hHf_sub z)
    have hlc : ∀ z : Hf, embF (liftCoeff z) = z.1 := fun z ↦ Classical.choose_spec (hHf_sub z)
    let lh : Hf →+* F_R :=
      { toFun := liftCoeff
        map_one' := embF.injective (by rw [hlc, map_one]; rfl)
        map_mul' := fun a b ↦ embF.injective (by rw [hlc, map_mul, hlc, hlc]; rfl)
        map_zero' := embF.injective (by rw [hlc, map_zero]; rfl)
        map_add' := fun a b ↦ embF.injective (by rw [hlc, map_add, hlc, hlc]; rfl) }
    have hcomp : (algebraMap F_R (FractionRing (MvPolynomial (Fin m) K))).comp lh = Hf.val.toRingHom := by
      ext z; exact hlc z
    refine ⟨P.map lh, Polynomial.map_ne_zero hP0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hPw
  -- Every polynomial, hence every fraction in `K(m)`, is algebraic over `F_R`!
  have : Algebra.IsAlgebraic F_R (FractionRing (MvPolynomial (Fin m) K)) := by
    constructor
    intro w
    obtain ⟨P, D, _, hEq⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin m) K) w
    rw [← hEq]
    have hpoly : ∀ Q : MvPolynomial (Fin m) K,
        IsIntegral F_R (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m) K)]
        obtain ⟨q, hq⟩ := hHf_sub ⟨algebraMap K _ a, Hf.algebraMap_mem a⟩
        change embF q = algebraMap K _ a at hq
        rw [← hq]; exact isIntegral_algebraMap
      | add p q hp hq => rw [map_add]; exact hp.add hq
      | mul_X p j ih => rw [map_mul]; exact ih.mul (hHf_to_FR (halg j)).isIntegral
    have hP := hpoly P
    have hD := hpoly D
    rw [div_eq_mul_inv]
    exact (hP.mul (isAlgebraic_iff_isIntegral.mp (hD.isAlgebraic.inv))).isAlgebraic
  have : Module.IsTorsionFree F_R E :=
    Module.IsTorsionFree.of_smul_eq_zero fun {c x} h ↦ by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp_left fun hc ↦ (algebraMap F_R E).injective (hc.trans (map_zero _).symm)
  let ιF : FractionRing (MvPolynomial (Fin m) K) →ₐ[F_R] E := IsAlgClosed.lift
  let ι : FractionRing (MvPolynomial (Fin m) K) →ₐ[K] E :=
    { toRingHom := ιF.toRingHom
      commutes' := fun c ↦ by
        let q : F_R := algebraMap R F_R (Ideal.Quotient.mk p (C c))
        have h1 : algebraMap K (FractionRing (MvPolynomial (Fin m) K)) c = embF q := by
          rw [hembF_mk, ← MvPolynomial.algebraMap_eq, f.commutes]
        have h2 : algebraMap K E c = algebraMap F_R E q := by
          change algebraMap K E c = algebraMap (FractionRing (MvPolynomial (Fin n) K)) E (embG q)
          rw [hembG_mk, ← MvPolynomial.algebraMap_eq, g.commutes,
            IsScalarTower.algebraMap_apply K (FractionRing (MvPolynomial (Fin n) K)) E]
        rw [h1, h2]
        exact ιF.commutes q }
  refine ⟨ι, fun P ↦ ?_⟩
  let q : F_R := algebraMap R F_R (Ideal.Quotient.mk p P)
  have h1 : f P = algebraMap F_R (FractionRing (MvPolynomial (Fin m) K)) q := (hembF_mk P).symm
  have h2 : algebraMap (FractionRing (MvPolynomial (Fin n) K)) E (g P) = algebraMap F_R E q := by
    change _ = algebraMap (FractionRing (MvPolynomial (Fin n) K)) E (embG q)
    rw [hembG_mk P]
  rw [h1, h2]
  exact ιF.commutes q

/-- Descending F3 algebraicity in `AlgebraicClosure (RF)` to `fracDeriv v u = 0` for any `v ∉ S`! -/
theorem fracDeriv_eq_zero_of_isAlgebraic_coordinateField [CharZero K] {n : ℕ}
    (S : Set (Fin n)) {v : Fin n} (hv : v ∉ S)
    (u : RF (K := K) (σ := Fin n))
    (halg : IsAlgebraic (coordinateField (K := K) S)
      (algebraMap (RF (K := K) (σ := Fin n)) (AlgebraicClosure (RF (K := K) (σ := Fin n))) u)) :
    fracDeriv v u = 0 := by
  have hu : IsAlgebraic (coordinateField (K := K) S) u :=
    (isAlgebraic_algHom_iff
      (IsScalarTower.toAlgHom (coordinateField (K := K) S) (RF (K := K) (σ := Fin n))
        (AlgebraicClosure (RF (K := K) (σ := Fin n))))
      (algebraMap (RF (K := K) (σ := Fin n)) _).injective).mp halg
  let _ : Algebra ℤ (RF (K := K) (σ := Fin n)) := Ring.toIntAlgebra _
  let _ : Differential (RF (K := K) (σ := Fin n)) :=
    ⟨(rationalDerivation (K := K) v).restrictScalars ℤ⟩
  let H := coordinateField (K := K) S
  let _ : Differential H := ⟨0⟩
  let _ : DifferentialAlgebra H (RF (K := K) (σ := Fin n)) := by
    constructor
    intro z
    change fracDeriv v z.1 = algebraMap H (RF (K := K) (σ := Fin n)) 0
    rw [map_zero]
    exact fracDeriv_eq_zero_of_mem_coordinateField S hv z.2
  exact deriv_eq_zero_of_algebraic_constants (F := H) (fun _ ↦ rfl) hu

/-- Any `n` algebraically independent elements in `FractionRing (MvPolynomial (Fin n) K)` form a
transcendence basis, so EVERY element of `K(n)` is algebraic over `IntermediateField.adjoin K (range w)`! -/
theorem isAlgebraic_of_algIndep_fin {n : ℕ}
    (w : Fin n → FractionRing (MvPolynomial (Fin n) K))
    (hw : ∀ F : MvPolynomial (Fin n) K, aeval w F = 0 → F = 0)
    (y : FractionRing (MvPolynomial (Fin n) K)) :
    IsAlgebraic (IntermediateField.adjoin K (Set.range w)) y := by
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) := by
    constructor
    intro z
    obtain ⟨P, D, hDmem, hEq⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) z
    have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hDmem
    refine ⟨Polynomial.C D * Polynomial.X - Polynomial.C P, ?_, ?_⟩
    · intro h0
      have h1 := congrArg (fun p : Polynomial (MvPolynomial (Fin n) K) ↦ p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
      exact hD0 h1
    · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C, ← hEq]
      have hDmap : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) D ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hDmem
      rw [mul_div_cancel₀ _ hDmap, sub_self]
  have htbX : IsTranscendenceBasis K
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin n) K).algebraMap_comp
  have htr := htbX.lift_cardinalMk_eq_trdeg
  have hind : AlgebraicIndependent K w := by
    rw [algebraicIndependent_iff]
    exact hw
  have htbw : IsTranscendenceBasis K w :=
    hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite htr.symm.le
  exact htbw.isAlgebraic_field.isAlgebraic y

end Engines

/-! ## Section 2: Reverse-Root Equation, Layered Nonvanishing, and Generic Face-0 Vanishing -/

section Face0Vanishing

/-- Fundamental linear equation of the single-slot reverse root `Λ_p`: in ANY field `E` over `K`,
if `d := aeval (update u p t) (revRootDen Q p) ≠ 0`, setting `λ := aeval (update u p t) (revRootNum Q p) / d`
satisfies `aeval (update u p λ) (n01A15 Q) * t + aeval (update u p λ) (n01B15 Q) = 0`. -/
theorem revRoot_linear_eq {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (p : Fin 15) {E : Type*} [Field E] [Algebra K E] (u : Fin 15 → E) (t : E)
    (hd : aeval (update u p t) (revRootDen Q p) ≠ 0) :
    let lam := aeval (update u p t) (revRootNum Q p) / aeval (update u p t) (revRootDen Q p)
    aeval (update u p lam) (n01A15 Q) * t + aeval (update u p lam) (n01B15 Q) = 0 := by
  intro lam
  have hA := congrArg (aeval (update u p lam)) (eq_killVarBT_add_X_mul_pderiv (v := p) (n01A15_degreeOf_le_one hMA p))
  have hB := congrArg (aeval (update u p lam)) (eq_killVarBT_add_X_mul_pderiv (v := p) (n01B15_degreeOf_le_one hMA p))
  rw [map_add, map_mul, aeval_X, update_self] at hA hB
  have hdrop (P : MvPolynomial (Fin 15) K) (h0 : P.degreeOf p = 0) (v₁ v₂ : E) :
      aeval (update u p v₁) P = aeval (update u p v₂) P :=
    eval₂_eq_of_degreeOf_zero_bt (algebraMap K E) h0 (fun j hj ↦ by rw [update_of_ne hj, update_of_ne hj])
  rw [hdrop _ (degreeOf_killVarBT_self p _) lam t,
    hdrop _ (degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA p)) lam t] at hA
  rw [hdrop _ (degreeOf_killVarBT_self p _) lam t,
    hdrop _ (degreeOf_pderiv_self_eq_zero_bt (n01B15_degreeOf_le_one hMA p)) lam t] at hB
  have hnum : aeval (update u p t) (revRootNum Q p) =
      -(aeval (update u p t) (killVarBT p (n01A15 Q)) * t +
        aeval (update u p t) (killVarBT p (n01B15 Q))) := by
    simp [revRootNum]
  have hden : aeval (update u p t) (revRootDen Q p) =
      aeval (update u p t) (pderiv p (n01A15 Q)) * t +
        aeval (update u p t) (pderiv p (n01B15 Q)) := by
    simp [revRootDen]
  rw [hA, hB]
  calc (aeval (update u p t) (killVarBT p (n01A15 Q)) +
          lam * aeval (update u p t) (pderiv p (n01A15 Q))) * t +
        (aeval (update u p t) (killVarBT p (n01B15 Q)) +
          lam * aeval (update u p t) (pderiv p (n01B15 Q)))
      = lam * aeval (update u p t) (revRootDen Q p) -
          aeval (update u p t) (revRootNum Q p) := by rw [hnum, hden]; ring
    _ = 0 := by rw [div_mul_cancel₀ _ hd, sub_self]

/-- Uniqueness of the single-slot reverse root: if `A₁₅(u[p:=λ]) * t + B₁₅(u[p:=λ]) = 0` and
`revRootDen Q p (u[p:=t]) ≠ 0`, then `λ = revRootNum / revRootDen`. -/
theorem revRoot_unique_eq {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (p : Fin 15) {E : Type*} [Field E] [Algebra K E] (u : Fin 15 → E) (t lam : E)
    (hd : aeval (update u p t) (revRootDen Q p) ≠ 0)
    (heq : aeval (update u p lam) (n01A15 Q) * t + aeval (update u p lam) (n01B15 Q) = 0) :
    lam = aeval (update u p t) (revRootNum Q p) / aeval (update u p t) (revRootDen Q p) := by
  have hA := congrArg (aeval (update u p lam)) (eq_killVarBT_add_X_mul_pderiv (v := p) (n01A15_degreeOf_le_one hMA p))
  have hB := congrArg (aeval (update u p lam)) (eq_killVarBT_add_X_mul_pderiv (v := p) (n01B15_degreeOf_le_one hMA p))
  rw [map_add, map_mul, aeval_X, update_self] at hA hB
  have hdrop (P : MvPolynomial (Fin 15) K) (h0 : P.degreeOf p = 0) :
      aeval (update u p lam) P = aeval (update u p t) P :=
    eval₂_eq_of_degreeOf_zero_bt (algebraMap K E) h0 (fun j hj ↦ by rw [update_of_ne hj, update_of_ne hj])
  rw [hdrop _ (degreeOf_killVarBT_self p _),
    hdrop _ (degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA p))] at hA
  rw [hdrop _ (degreeOf_killVarBT_self p _),
    hdrop _ (degreeOf_pderiv_self_eq_zero_bt (n01B15_degreeOf_le_one hMA p))] at hB
  have hnum : aeval (update u p t) (revRootNum Q p) =
      -(aeval (update u p t) (killVarBT p (n01A15 Q)) * t +
        aeval (update u p t) (killVarBT p (n01B15 Q))) := by simp [revRootNum]
  have hden : aeval (update u p t) (revRootDen Q p) =
      aeval (update u p t) (pderiv p (n01A15 Q)) * t +
        aeval (update u p t) (pderiv p (n01B15 Q)) := by simp [revRootDen]
  rw [hA, hB] at heq
  apply eq_div_of_mul_eq hd
  linear_combination heq - (by rw [hnum, hden]; ring :
    (aeval (update u p t) (killVarBT p (n01A15 Q)) + lam * aeval (update u p t) (pderiv p (n01A15 Q))) * t +
    (aeval (update u p t) (killVarBT p (n01B15 Q)) + lam * aeval (update u p t) (pderiv p (n01B15 Q))) -
    (lam * aeval (update u p t) (revRootDen Q p) - aeval (update u p t) (revRootNum Q p)) = 0)

/-- Lower face `m : Fin 5` coordinate index in `Fin 26` for each slot `r : Fin 15` (direct lookup table). -/
def low26Col : Fin 5 → Fin 15 → Fin 26
  | 0 => ![0, 2, 3, 4, 5, 15, 14, 13, 12, 11, 10, 25, 24, 23, 22]
  | 1 => ![0, 1, 3, 4, 5, 15, 14, 13, 9, 8, 7, 25, 21, 20, 19]
  | 2 => ![0, 1, 2, 4, 5, 15, 12, 11, 9, 8, 6, 24, 21, 18, 17]
  | 3 => ![0, 1, 2, 3, 5, 14, 12, 10, 9, 7, 6, 23, 20, 18, 16]
  | 4 => ![0, 1, 2, 3, 4, 13, 11, 10, 8, 7, 6, 22, 19, 17, 16]

/-- Upper face `f : Fin 5` direct coordinate index in `Fin 26` for each slot `r : Fin 11` (direct lookup table). -/
def upper26Direct : Fin 5 → Fin 11 → Fin 26
  | 0 => ![1, 6, 7, 8, 9, 21, 20, 19, 18, 17, 16]
  | 1 => ![2, 6, 10, 11, 12, 24, 23, 22, 18, 17, 16]
  | 2 => ![3, 7, 10, 13, 14, 25, 23, 22, 20, 19, 16]
  | 3 => ![4, 8, 11, 13, 15, 25, 24, 22, 21, 19, 17]
  | 4 => ![5, 9, 12, 14, 15, 25, 24, 23, 21, 20, 18]

theorem low26Col_eq_v5InitIdx : ∀ (m : Fin 5) (r : Fin 15),
    low26Col m r = (v5InitIdx (Fin.insertNth m false (v4Low r))).getD 0 := by decide

theorem upper26Direct_eq_v5InitIdx : ∀ (f : Fin 5) (r : Fin 11),
    upper26Direct f r = (v5InitIdx (Fin.insertNth f true (v4Low ⟨r.1, by omega⟩))).getD 0 := by decide

private theorem weight_insertNth_false_v4Low_lt4 :
    ∀ (m : Fin 5) (r : Fin 15), weight (Fin.insertNth m false (v4Low r) : Vertex 5) < 4 := by decide

private theorem weight_insertNth_true_v4Low_lt4' :
    ∀ (f : Fin 5) (r : Fin 11), weight (Fin.insertNth f true (v4Low ⟨r.1, by omega⟩) : Vertex 5) < 4 := by decide

private theorem weight_insertNth_true_lagW3_eq4' :
    ∀ (f : Fin 5) (q : Fin 4), weight (Fin.insertNth f true (lagW3 q) : Vertex 5) = 4 := by decide

private theorem missCoord_insertNth_true_lagW3' :
    ∀ (f : Fin 5) (q : Fin 4), missCoord (Fin.insertNth f true (lagW3 q)) = f.succAbove q := by decide

private theorem v4Low_eq_lagW3' :
    ∀ (r : Fin 15) (hr : ¬ r.val < 11), v4Low r = lagW3 ⟨r.val - 11, by omega⟩ := by decide

/-- Pullback of `InitRing K` along a `Fin 26`-tuple `y : Fin 26 → R`. -/
def initPull {R : Type*} [CommRing R] [Algebra K R] (y : Fin 26 → R) : InitRing K →ₐ[K] R :=
  aeval fun M : InitialVertex 4 ↦ y ((v5InitIdx M.val).getD 0)

theorem initPull_lowerA4 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {R : Type*} [CommRing R] [Algebra K R] (y : Fin 26 → R) (m : Fin 5) :
    initPull (K := K) y (lowerA4 (polyFn Q) m) = aeval (fun r : Fin 15 ↦ y (low26Col m r)) (n01A15 Q) := by
  rw [lowerA4_eq_aeval hMA, n01A15, regPsi]
  rw [← AlgHom.comp_apply, comp_aeval, ← AlgHom.comp_apply, comp_aeval]
  have hnt : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  refine eval₂_eq_of_degreeOf_zero_bt (algebraMap K R) hnt fun v hv ↦ ?_
  obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
  have hw := weight_insertNth_false_v4Low_lt4 m r
  obtain ⟨col, hcol⟩ := v5Init_of_wt_lt4 _ hw
  have hidx : v5InitIdx (Fin.insertNth m false (v4Low r)) = some col := by rw [← hcol, v5InitIdx_v5Init]
  simp [lowerVec4_zero_code, initPull, low26Col_eq_v5InitIdx, hidx, initialColumn, v5InitIdx_v5Init,
    regG15, v4LowIdx_v4Low]

theorem initPull_lowerB4 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {R : Type*} [CommRing R] [Algebra K R] (y : Fin 26 → R) (m : Fin 5) :
    initPull (K := K) y (lowerB4 (polyFn Q) m) = aeval (fun r : Fin 15 ↦ y (low26Col m r)) (n01B15 Q) := by
  rw [lowerB4_eq_aeval hMA, n01B15, regPsi]
  rw [← AlgHom.comp_apply, comp_aeval, ← AlgHom.comp_apply, comp_aeval]
  have hnt : (killVarBT top4V Q).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V Q
  refine eval₂_eq_of_degreeOf_zero_bt (algebraMap K R) hnt fun v hv ↦ ?_
  obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
  have hw := weight_insertNth_false_v4Low_lt4 m r
  obtain ⟨col, hcol⟩ := v5Init_of_wt_lt4 _ hw
  have hidx : v5InitIdx (Fin.insertNth m false (v4Low r)) = some col := by rw [← hcol, v5InitIdx_v5Init]
  simp [lowerVec4_zero_code, initPull, low26Col_eq_v5InitIdx, hidx, initialColumn, v5InitIdx_v5Init,
    regG15, v4LowIdx_v4Low]

/-- Upper face `f : Fin 5` coordinates in any field `E` from `y : Fin 26 → E`. -/
def upperFaceCoord {E : Type*} [Field E] [Algebra K E] (Q : MvPolynomial (Vertex 4) K)
    (y : Fin 26 → E) (f : Fin 5) (r : Fin 15) : E :=
  if hr : r.val < 11 then y (upper26Direct f ⟨r.val, hr⟩)
  else
    let m := f.succAbove ⟨r.val - 11, by omega⟩
    (-initPull (K := K) y (lowerB4 (polyFn Q) m)) / initPull (K := K) y (lowerA4 (polyFn Q) m)

/-- Generic upper clearing over ANY field `E` when all four companion lower slopes are nonzero! -/
theorem initPull_upper_clearing [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {E : Type*} [Field E] [Algebra K E] (y : Fin 26 → E) (f : Fin 5)
    (hA : ∀ m ∈ Finset.univ.erase f, initPull (K := K) y (lowerA4 (polyFn Q) m) ≠ 0) :
    initPull (K := K) y (hatA Q f) =
      (∏ m ∈ Finset.univ.erase f, initPull (K := K) y (lowerA4 (polyFn Q) m)) *
        aeval (upperFaceCoord (K := K) Q y f) (n01A15 Q) ∧
    initPull (K := K) y (hatB Q f) =
      (∏ m ∈ Finset.univ.erase f, initPull (K := K) y (lowerA4 (polyFn Q) m)) *
        aeval (upperFaceCoord (K := K) Q y f) (n01B15 Q) := by
  let φ := initPull (K := K) y
  let V : Vertex 4 → E := fun v ↦ (v4LowIdx v).elim 0 (upperFaceCoord (K := K) Q y f)
  have hVtop : V top4V = 0 := by simp [V, v4LowIdx_top4V]
  have hscale : ∀ v : Vertex 4,
      φ (upperN4 (polyFn Q) (0 : InitRing K) f v) =
        φ (upperD4 (polyFn Q) (1 : InitRing K) f v) * V v := by
    intro v
    by_cases hv : v = top4V
    · subst hv; rw [hVtop, mul_zero]
      have hwt : weight (Fin.insertNth f true top4V : Vertex 5) = 5 :=
        (show ∀ f' : Fin 5, weight (Fin.insertNth f' true top4V : Vertex 5) = 5 by decide) f
      simp [upperN4, hwt]
    · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      by_cases hr : r.val < 11
      · have hw := weight_insertNth_true_v4Low_lt4' f ⟨r.val, hr⟩
        have hvw : v4Low ⟨(⟨r.val, hr⟩ : Fin 11).1, by omega⟩ = v4Low r := rfl
        rw [hvw] at hw
        obtain ⟨col, hcol⟩ := v5Init_of_wt_lt4 _ hw
        have hidx : v5InitIdx (Fin.insertNth f true (v4Low r)) = some col := by rw [← hcol, v5InitIdx_v5Init]
        simp [upperN4, upperD4, hw, V, v4LowIdx_v4Low, upperFaceCoord, hr, φ, initPull,
          upper26Direct_eq_v5InitIdx, hidx]
      · have hq : r.val - 11 < 4 := by omega
        have hrv : v4Low r = lagW3 ⟨r.val - 11, hq⟩ := v4Low_eq_lagW3' r hr
        have hw4 := weight_insertNth_true_lagW3_eq4' f ⟨r.val - 11, hq⟩
        have hm := missCoord_insertNth_true_lagW3' f ⟨r.val - 11, hq⟩
        have hAm : φ (lowerA4 (polyFn Q) (f.succAbove ⟨r.val - 11, hq⟩)) ≠ 0 :=
          hA _ (Finset.mem_erase.mpr ⟨Fin.succAbove_ne f _, Finset.mem_univ _⟩)
        have hnotlt4 : ¬ (4 < 4) := by omega
        have hVr : V (v4Low r) = upperFaceCoord (K := K) Q y f r := by simp [V, v4LowIdx_v4Low]
        rw [hVr]
        simp only [upperN4, upperD4, hrv, hw4, hnotlt4, ↓reduceDIte, ↓reduceIte, hm,
          upperFaceCoord, hr, map_neg, φ]
        rw [mul_div_cancel₀ _ hAm]
  have hcl := regular_upper_clearing hMA φ f V hVtop hscale
  have hAeq : aeval V (pderiv top4V Q) = aeval (upperFaceCoord (K := K) Q y f) (n01A15 Q) := by
    rw [n01A15, regPsi, ← AlgHom.comp_apply, comp_aeval]
    apply congrArg (fun g ↦ (aeval (R := K)) g (pderiv top4V Q))
    funext v; simp only [V, regG15, Pi.zero_apply, map_zero, add_zero]
    cases v4LowIdx v <;> simp
  have hBeq : aeval V (killVarBT top4V Q) = aeval (upperFaceCoord (K := K) Q y f) (n01B15 Q) := by
    rw [n01B15, regPsi, ← AlgHom.comp_apply, comp_aeval]
    apply congrArg (fun g ↦ (aeval (R := K)) g (killVarBT top4V Q))
    funext v; simp only [V, regG15, Pi.zero_apply, map_zero, add_zero]
    cases v4LowIdx v <;> simp
  simpa only [hAeq, hBeq] using hcl

/-- Value of `baseInit x` at column `c : Fin 26`: depends only on `weight (v5Init c)`. -/
def baseInit26 (x : Fin 4 → K) (c : Fin 26) : K :=
  baseInit x (initialColumn c)

theorem initPull_baseInit26 (x : Fin 4 → K) :
    initPull (K := K) (baseInit26 x) = aeval (R := K) (baseInit x) := by
  apply MvPolynomial.algHom_ext
  intro M
  simp only [initPull, aeval_X, baseInit26]
  congr 1
  have h : ∀ M : InitialVertex 4, initialColumn ((v5InitIdx M.val).getD 0) = M := by decide
  exact h M

theorem eval_baseInit_eq_initPull (x : Fin 4 → K) (P : InitRing K) :
    eval (baseInit x) P = initPull (K := K) (baseInit26 x) P := by
  rw [initPull_baseInit26]; rfl

theorem baseInit26_eq_wt (x : Fin 4 → K) (c : Fin 26) :
    baseInit26 x c = x ⟨weight (v5Init c), by
      have h : ∀ c' : Fin 26, weight (v5Init c') < 4 := by decide
      exact h c⟩ := by
  fin_cases c <;> simp [baseInit26, baseInit, layB, w3PerturbInit, initialColumn, v5Init] <;> rfl

/-- At the layered point `baseInit x`, every lower slope `lowerA4 m` equals `eval x (allDegA Q)`. -/
theorem eval_baseInit_lowerA4 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (m : Fin 5) :
    eval (baseInit x) (lowerA4 (polyFn Q) m) = eval x (allDegA Q) := by
  rw [lowerA4_eq_aeval hMA]
  have hcomp : eval (baseInit x) (aeval (lowerVec4 (0 : InitRing K) m) (pderiv top4V Q)) =
      eval (lower4 (baseInit x) m) (pderiv top4V Q) := by
    change ((aeval (R := K) (baseInit x)).comp (aeval (lowerVec4 (0 : InitRing K) m))) (pderiv top4V Q) = _
    rw [comp_aeval]
    change eval _ (pderiv top4V Q) = eval _ (pderiv top4V Q)
    congr 2; funext v
    by_cases hv : v = top4V
    · subst hv
      have hw : weight (Fin.insertNth m false top4V : Vertex 5) = 4 :=
        (show ∀ m' : Fin 5, weight (Fin.insertNth m' false top4V : Vertex 5) = 4 by decide) m
      have hnone : v5InitIdx (Fin.insertNth m false top4V : Vertex 5) = none :=
        (show ∀ m' : Fin 5, v5InitIdx (Fin.insertNth m' false top4V : Vertex 5) = none by decide) m
      simp [lowerVec4_zero_code, lower4, ext0, hw, hnone]
    · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      have hw := weight_insertNth_false_v4Low_lt4 m r
      obtain ⟨col, hcol⟩ := v5Init_of_wt_lt4 _ hw
      have hidx : v5InitIdx (Fin.insertNth m false (v4Low r)) = some col := by rw [← hcol, v5InitIdx_v5Init]
      simp [lowerVec4_zero_code, lower4, ext0, hw, hidx, initialColumn, hcol]
  rw [hcomp]
  exact (eval_layB_A_B hMA x m).1

theorem eval_baseInit_lowerB4 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (m : Fin 5) :
    eval (baseInit x) (lowerB4 (polyFn Q) m) = eval x (allDegB Q) := by
  rw [lowerB4_eq_aeval hMA]
  have hcomp : eval (baseInit x) (aeval (lowerVec4 (0 : InitRing K) m) (killVarBT top4V Q)) =
      eval (lower4 (baseInit x) m) (killVarBT top4V Q) := by
    change ((aeval (R := K) (baseInit x)).comp (aeval (lowerVec4 (0 : InitRing K) m))) (killVarBT top4V Q) = _
    rw [comp_aeval]
    change eval _ (killVarBT top4V Q) = eval _ (killVarBT top4V Q)
    congr 2; funext v
    by_cases hv : v = top4V
    · subst hv
      have hw : weight (Fin.insertNth m false top4V : Vertex 5) = 4 :=
        (show ∀ m' : Fin 5, weight (Fin.insertNth m' false top4V : Vertex 5) = 4 by decide) m
      have hnone : v5InitIdx (Fin.insertNth m false top4V : Vertex 5) = none :=
        (show ∀ m' : Fin 5, v5InitIdx (Fin.insertNth m' false top4V : Vertex 5) = none by decide) m
      simp [lowerVec4_zero_code, lower4, ext0, hw, hnone]
    · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      have hw := weight_insertNth_false_v4Low_lt4 m r
      obtain ⟨col, hcol⟩ := v5Init_of_wt_lt4 _ hw
      have hidx : v5InitIdx (Fin.insertNth m false (v4Low r)) = some col := by rw [← hcol, v5InitIdx_v5Init]
      simp [lowerVec4_zero_code, lower4, ext0, hw, hidx, initialColumn, hcol]
  rw [hcomp]
  exact (eval_layB_A_B hMA x m).2

/-- At the layered point `baseInit x`, `revRootDen Q 11` evaluated at `(X^(m)', x4Val Q x)` equals
`-eval x (allDegA Q) * normG Q x 0`! -/
theorem eval_revRootDen11_layered {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (m : Fin 5) :
    eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col m r)) 11 (x4Val Q x))
      (revRootDen Q 11) = -eval x (allDegA Q) * normG Q x 0 := by
  rw [revRootDen, map_add, map_mul, eval_X, update_self, pderiv_n01A15, pderiv_n01B15,
    eval_regPsi, eval_regPsi]
  simp only [add_zero]
  have harg : embedV4 (update (fun r : Fin 15 ↦ baseInit26 x (low26Col m r)) 11 (x4Val Q x)) =
      update (update (splitProfX Q x) top4V 0) (lagW3 0) (x4Val Q x) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [embedV4, v4LowIdx_top4V, show top4V ≠ lagW3 0 by decide]
    · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      simp only [embedV4, v4LowIdx_v4Low, Option.elim_some]
      by_cases hr : r = 11
      · subst hr
        rw [update_self, show v4Low 11 = lagW3 0 by decide, update_self]
      · have hne : v4Low r ≠ lagW3 0 := by
          intro he; apply hr; exact v4Low_injective (he.trans (show lagW3 0 = v4Low 11 by decide))
        rw [update_of_ne hr, update_of_ne hne, update_of_ne hv, splitProfX_eq_weightFin5,
          baseInit26_eq_wt]
        have hwt : ∀ (m' : Fin 5) (r' : Fin 15),
            weight (v5Init (low26Col m' r')) = weight (v4Low r') := by decide
        have hw := hwt m r
        have hfin : (⟨weight (v5Init (low26Col m r)),
            (show ∀ c' : Fin 26, weight (v5Init c') < 4 by decide) _⟩ : Fin 4) =
            ⟨weight (v4Low r), (show ∀ r' : Fin 15, weight (v4Low r') < 4 by decide) r⟩ :=
          Fin.ext hw
        rw [hfin]
        fin_cases r <;> rfl
  rw [harg, show v4Low 11 = lagW3 0 by decide]
  have hdrop (P : MvPolynomial (Vertex 4) K) (hnt : P.degreeOf top4V = 0)
      (hnl : P.degreeOf (lagW3 0) = 0) :
      eval (update (update (splitProfX Q x) top4V 0) (lagW3 0) (x4Val Q x)) P =
        eval (splitProfX Q x) P :=
    (eval_eq_of_deg0' hnl (fun v hv ↦ update_of_ne hv _ _)).trans
      (eval_eq_of_deg0' hnt (fun v hv ↦ update_of_ne hv _ _))
  rw [hdrop (pderiv (lagW3 0) (pderiv top4V Q))
      (Nat.le_zero.mp ((pderiv_degreeOf_le_bt _ top4V _).trans
        (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)).le))
      (degreeOf_pderiv_self_eq_zero_bt ((pderiv_degreeOf_le_bt top4V _ Q).trans (hMA _))),
    hdrop (pderiv (lagW3 0) (killVarBT top4V Q))
      (Nat.le_zero.mp ((pderiv_degreeOf_le_bt _ top4V _).trans
        (degreeOf_killVarBT_self top4V Q).le))
      (degreeOf_pderiv_self_eq_zero_bt ((GlobalO1Branch2.degreeOf_killVarBT_le top4V _ Q).trans (hMA _)))]
  have hpdQ : eval (splitProfX Q x) (pderiv (lagW3 0) Q) =
      eval (splitProfX Q x) (pderiv (lagW3 0) (killVarBT top4V Q)) +
      x4Val Q x * eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv top4V Q)) := by
    have he := congrArg (eval (splitProfX Q x))
      (congrArg (pderiv (lagW3 0)) (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)))
    have hne : top4V ≠ lagW3 0 := by decide
    have htop : splitProfX Q x top4V = x4Val Q x := by rw [splitProfX_eq_weightFin5]; rfl
    rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_of_ne hne, zero_mul, zero_add,
      map_add, map_mul, eval_X, htop] at he
    exact he
  unfold normG
  field_simp [hA]
  linear_combination -hpdQ

/-- At the layered point `baseInit x`, `revRootNum / revRootDen = baseInit26 x (low26Col m 11) = x 3`! -/
theorem eval_revRoot_layered_eq [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0) (m : Fin 5) :
    eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col m r)) 11 (x4Val Q x)) (revRootNum Q 11) /
      eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col m r)) 11 (x4Val Q x)) (revRootDen Q 11) =
      baseInit26 x (low26Col m 11) := by
  have hd : eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col m r)) 11 (x4Val Q x))
      (revRootDen Q 11) ≠ 0 := by
    rw [eval_revRootDen11_layered hMA hA m]
    exact mul_ne_zero (neg_ne_zero.mpr hA) hg0
  symm
  refine revRoot_unique_eq (E := K) hMA 11 (fun r ↦ baseInit26 x (low26Col m r)) (x4Val Q x)
    (baseInit26 x (low26Col m 11)) hd ?_
  rw [update_eq_self]
  rw [← initPull_lowerA4 hMA (baseInit26 x) m, ← initPull_lowerB4 hMA (baseInit26 x) m,
    ← eval_baseInit_eq_initPull, ← eval_baseInit_eq_initPull,
    eval_baseInit_lowerA4 hMA x m, eval_baseInit_lowerB4 hMA x m]
  have hroot := eval_splitProfX_eq_zero hMA hΔ hα
  have hexp := congrArg (eval (splitProfX Q x)) (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V))
  rw [hroot, map_add, map_mul, eval_X, show splitProfX Q x top4V = x4Val Q x by rw [splitProfX_eq_weightFin5]; rfl] at hexp
  have h1' : eval (splitProfX Q x) (pderiv top4V Q) = eval x (allDegA Q) := by
    have hnt : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    have he := eval_eq_of_deg0' hnt
      (f := splitProfX Q x) (g := topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) fun v hv ↦ by
        obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
        rw [splitProfX_eq_weightFin5]; unfold topProfile; fin_cases r <;> rfl
    have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
    rw [he, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, hx]
  have h2' : eval (splitProfX Q x) (killVarBT top4V Q) = eval x (allDegB Q) := by
    have hnt : (killVarBT top4V Q).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V Q
    have he := eval_eq_of_deg0' hnt
      (f := splitProfX Q x) (g := topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) fun v hv ↦ by
        obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
        rw [splitProfX_eq_weightFin5]; unfold topProfile; fin_cases r <;> rfl
    have hq0 : eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (killVarBT top4V Q) =
        eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) Q := by
      have h := congrArg (eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0))
        (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V))
      rw [map_add, map_mul, eval_X, show topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 top4V = 0 by rfl,
        zero_mul, add_zero] at h
      exact h.symm
    have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
    rw [he, hq0, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).2, hx]
  linear_combination -hexp - x4Val Q x * h1' - h2'

/-- **Generic face-0 parameter vanishing (`face0_param_vanish`):**
On ANY rational parameter space `K(n)` carrying a regular 26-tuple `yL : Fin 26 → LocalHom (aeval pt)`
evaluating at `pt` to `baseInit26 x`, if `A₁₅(Ψ₀(y)) = B₁₅(Ψ₀(y)) = 0`, then:
1. every lower slope `lowerA4 m` is nonzero on `y`;
2. `G 0` is nonzero on `y` (by `anchor_unit_zero`);
3. `N` and `D` vanish on `y`;
4. `A₁₅(Ψ_f(y)) = B₁₅(Ψ_f(y)) = 0` for ALL `f : Fin 5`! -/
theorem face0_param_vanish [Infinite K] {n : ℕ}
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (pt : Fin n → K) (yL : Fin 26 → LocalHom (aeval (R := K) pt))
    (hspec : ∀ c : Fin 26, specHom (aeval (R := K) pt) (yL c) = baseInit26 x c)
    (hvan0 : aeval (upperFaceCoord (K := K) Q (fun c ↦ toFracHom _ (yL c)) 0) (n01A15 Q) = 0 ∧
             aeval (upperFaceCoord (K := K) Q (fun c ↦ toFracHom _ (yL c)) 0) (n01B15 Q) = 0) :
    let y : Fin 26 → FractionRing (MvPolynomial (Fin n) K) := fun c ↦ toFracHom _ (yL c)
    (∀ m : Fin 5, initPull (K := K) y (lowerA4 (polyFn Q) m) ≠ 0) ∧
    initPull (K := K) y N = 0 ∧ initPull (K := K) y D = 0 ∧
    (∀ f : Fin 5,
      aeval (upperFaceCoord (K := K) Q y f) (n01A15 Q) = 0 ∧
      aeval (upperFaceCoord (K := K) Q y f) (n01B15 Q) = 0) := by
  intro y
  have hpull_toFrac (P : InitRing K) :
      initPull (K := K) y P = toFracHom (aeval (R := K) pt) (initPull (K := K) yL P) := by
    change initPull (K := K) y P = ((toFracHom (aeval (R := K) pt)).comp (initPull (K := K) yL)) P
    congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, y]
  have hpull_spec (P : InitRing K) :
      specHom (aeval (R := K) pt) (initPull (K := K) yL P) = eval (baseInit x) P := by
    rw [eval_baseInit_eq_initPull]
    change ((specHom (aeval (R := K) pt)).comp (initPull (K := K) yL)) P = _
    congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, hspec]
  have hAm : ∀ m : Fin 5, initPull (K := K) y (lowerA4 (polyFn Q) m) ≠ 0 := by
    intro m
    rw [hpull_toFrac]
    apply toFracHom_ne_zero_of_specHom_ne_zero
    rw [hpull_spec, eval_baseInit_lowerA4 hMA x m]
    exact hA
  have hG0 : initPull (K := K) y (G 0) ≠ 0 := by
    rw [hpull_toFrac]
    apply toFracHom_ne_zero_of_specHom_ne_zero
    rw [hpull_spec]
    exact anchor_unit_zero hMA hI hΔ hα hA hg0 (hfacA 0) (hfacB 0)
  obtain ⟨hclA0, hclB0⟩ := initPull_upper_clearing hMA y 0 (fun m _ ↦ hAm m)
  rw [hvan0.1, mul_zero, hfacA 0, map_mul] at hclA0
  rw [hvan0.2, mul_zero, hfacB 0, map_mul, map_neg] at hclB0
  have hD0 : initPull (K := K) y D = 0 := (mul_eq_zero.mp hclA0).resolve_left hG0
  have hN0 : initPull (K := K) y N = 0 := (mul_eq_zero.mp hclB0).resolve_left (neg_ne_zero.mpr hG0)
  refine ⟨hAm, hN0, hD0, fun f ↦ ?_⟩
  obtain ⟨hclA, hclB⟩ := initPull_upper_clearing hMA y f (fun m _ ↦ hAm m)
  have hμ : (∏ m ∈ Finset.univ.erase f, initPull (K := K) y (lowerA4 (polyFn Q) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAm m
  rw [hfacA f, map_mul, hD0, mul_zero] at hclA
  rw [hfacB f, map_mul, hN0, mul_zero] at hclB
  exact ⟨(mul_eq_zero.mp hclA.symm).resolve_left hμ,
    (mul_eq_zero.mp hclB.symm).resolve_left hμ⟩

end Face0Vanishing

/-! ## Section 3: Case (i) (`F_b ≠ 0 → False`) -/

section CaseI

/-- Evaluation of `RF / SF` in a field `E` at a 4-tuple `(a0, a1, a2, a3)`. -/
def evalF4 {E : Type*} [Field E] [Algebra K E] (RF SF : MvPolynomial (Fin 4) K)
    (a0 a1 a2 a3 : E) : E :=
  aeval ![a0, a1, a2, a3] RF / aeval ![a0, a1, a2, a3] SF

/-- The 13-parameter rational map `paramV : K[15] →ₐ[K] K(13)` for `V = cl(Ψ₀(Δ₀₁))`
with parameters `(0..10 = direct, 11 = β, 12 = l₀)`. -/
def paramVCoord (RF SF : MvPolynomial (Fin 4) K) (r : Fin 15) :
    FractionRing (MvPolynomial (Fin 13) K) :=
  let Xf : Fin 13 → FractionRing (MvPolynomial (Fin 13) K) := Xfrac (K := K)
  if hr : r.val < 11 then Xf ⟨r.val, by omega⟩
  else if r.val = 11 then Xf 12
  else if r.val = 12 then evalF4 RF SF (Xf 11) (Xf 0) (Xf 1) (Xf 5)
  else if r.val = 13 then evalF4 RF SF (Xf 11) (Xf 0) (Xf 1) (Xf 6)
  else evalF4 RF SF (Xf 11) (Xf 0) (Xf 1) (Xf 7)

/-- The `K`-algebra hom `paramV : K[15] →ₐ[K] K(13)`. -/
def paramV (RF SF : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 15) K →ₐ[K] FractionRing (MvPolynomial (Fin 13) K) :=
  aeval (paramVCoord RF SF)

/-- Helper: `eval x RF / eval x SF = x4Val Q x` at the layered point `x`! -/
theorem eval_F4_layered [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {RF SF : MvPolynomial (Fin 4) K}
    (hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q)
    (hSF_eval : eval x SF ≠ 0) :
    eval x RF / eval x SF = x4Val Q x := by
  let s11 : Fin 11 → K := fun s ↦ x ((![0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3] : Fin 11 → Fin 4) s)
  have hs11_comp : s11 ∘ sigma4To11 = x := by funext i; fin_cases i <;> rfl
  have hs11_A : eval s11 (sigma01A Q) = eval x (allDegA Q) := by
    rw [sigma01A, eval_rename, eval_n01A15]
    have h1 : embedV4 (s11 ∘ sigmaProject 0) = update (splitProfX Q x) top4V 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [embedV4, v4LowIdx_top4V]
      · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
        rw [update_of_ne hv, splitProfX_eq_weightFin5]
        simp only [embedV4, v4LowIdx_v4Low, Option.elim_some, Function.comp_apply, s11]
        fin_cases r <;> rfl
    rw [h1]
    have hnt : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    rw [eval_eq_of_deg0' hnt (fun v hv ↦ update_of_ne hv _ _)]
    have h1' : eval (splitProfX Q x) (pderiv top4V Q) =
        eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv top4V Q) :=
      eval_eq_of_deg0' hnt fun v hv ↦ by
        obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
        rw [splitProfX_eq_weightFin5]; unfold topProfile; fin_cases r <;> rfl
    have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
    rw [h1', ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, hx]
  have hs11_B : eval s11 (-sigma01B Q) = x4Val Q x * eval x (allDegA Q) := by
    have hroot := eval_splitProfX_eq_zero hMA hΔ hα
    have hexp := congrArg (eval (splitProfX Q x)) (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V))
    rw [hroot, map_add, map_mul, eval_X, show splitProfX Q x top4V = x4Val Q x by rw [splitProfX_eq_weightFin5]; rfl] at hexp
    have hA_eq : eval (splitProfX Q x) (pderiv top4V Q) = eval x (allDegA Q) := by
      have hnt : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
      have h1' : eval (splitProfX Q x) (pderiv top4V Q) =
          eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv top4V Q) :=
        eval_eq_of_deg0' hnt fun v hv ↦ by
          obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
          rw [splitProfX_eq_weightFin5]; unfold topProfile; fin_cases r <;> rfl
      have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
      rw [h1', ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, hx]
    have hB_eq : eval s11 (sigma01B Q) = eval (splitProfX Q x) (killVarBT top4V Q) := by
      rw [sigma01B, eval_rename, eval_n01B15]
      have h1 : embedV4 (s11 ∘ sigmaProject 0) = update (splitProfX Q x) top4V 0 := by
        funext v
        by_cases hv : v = top4V
        · subst hv; simp [embedV4, v4LowIdx_top4V]
        · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
          rw [update_of_ne hv, splitProfX_eq_weightFin5]
          simp only [embedV4, v4LowIdx_v4Low, Option.elim_some, Function.comp_apply, s11]
          fin_cases r <;> rfl
      rw [h1]
      exact eval_eq_of_deg0' (degreeOf_killVarBT_self top4V Q)
        (fun v hv ↦ update_of_ne hv _ _)
    rw [map_neg, hB_eq]; linear_combination hexp + x4Val Q x * hA_eq
  have he := congrArg (eval s11) hcross
  rw [map_mul, map_mul, eval_rename, eval_rename, hs11_comp, hs11_A, hs11_B] at he
  apply div_eq_of_eq_mul hSF_eval
  apply mul_right_cancel₀ hA
  linear_combination -he

/-- Helper: `F(a0, a1, a2, a3)` in `Delta01Frac K` equals `delta01Lag Q m` for `m = 2, 3, 4`! -/
theorem delta01Lag_eq_evalF4 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    {RF SF : MvPolynomial (Fin 4) K}
    (hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q)
    (hSF_eval : eval x SF ≠ 0) (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) :
    let Xd : Fin 19 → Delta01Frac K := fun c ↦ algebraMap (Delta01Ring K) (Delta01Frac K) (X c)
    delta01Lag Q m = evalF4 RF SF (Xd 0) (Xd 1) (Xd 5) (Xd (lowSigma01Col m 8)) ∧
    aeval ![Xd 0, Xd 1, Xd 5, Xd (lowSigma01Col m 8)] SF ≠ 0 := by
  intro Xd
  have hcol : ∀ i : Fin 4, lowSigma01Col m (sigma4To11 i) =
      ![0, 1, 5, lowSigma01Col m 8] i := by
    rcases hm with rfl | rfl | rfl <;> (intro i; fin_cases i <;> decide)
  have hren (P : MvPolynomial (Fin 4) K) :
      aeval ![Xd 0, Xd 1, Xd 5, Xd (lowSigma01Col m 8)] P =
        algebraMap (Delta01Ring K) (Delta01Frac K) (rename (lowSigma01Col m) (rename sigma4To11 P)) := by
    rw [rename_rename]
    change aeval _ P = ((IsScalarTower.toAlgHom K (Delta01Ring K) (Delta01Frac K)).comp
      (rename (lowSigma01Col m ∘ sigma4To11))) P
    rw [comp_rename_eq_aeval]
    congr 2; funext i; fin_cases i <;> simp [Xd, hcol]
  have hSF_ne : rename (lowSigma01Col m) (rename sigma4To11 SF) ≠ 0 := by
    intro hz
    have h1 := rename_injective (lowSigma01Col m) (lowSigma01Col_injective m hm)
      (hz.trans (map_zero _).symm)
    have h2 := rename_injective sigma4To11 sigma4To11_injective (h1.trans (map_zero _).symm)
    exact hSF_eval (by rw [h2, map_zero])
  have hSF_map : algebraMap (Delta01Ring K) (Delta01Frac K)
      (rename (lowSigma01Col m) (rename sigma4To11 SF)) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSF_ne)
  have hSA_ne : rename (lowSigma01Col m) (sigma01A Q) ≠ 0 := by
    have h0 := delta01InitHom_lowerA4_ne_zero hMA hA m
    rw [delta01InitHom_lowerA4 hMA m] at h0
    have hcomp : lowDelta01Col m = lowSigma01Col m ∘ sigmaProject 0 :=
      funext fun r ↦ lowDelta01Col_eq_sigma01 m hm r
    rw [hcomp, ← rename_rename] at h0
    exact h0
  have hSA_map : algebraMap (Delta01Ring K) (Delta01Frac K)
      (rename (lowSigma01Col m) (sigma01A Q)) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSA_ne)
  refine ⟨?_, by rw [hren SF]; exact hSF_map⟩
  rw [delta01Lag_eq_rename_sigma01 hMA m hm, evalF4, hren RF, hren SF, div_eq_div_iff hSA_map hSF_map,
    ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  congr 1; exact congrArg (rename (lowSigma01Col m)) hcross

/-- Face-0 chart direct columns (11), private columns (4), and fibre columns (11) in `Fin 26`. -/
def f0Direct : Fin 11 → Fin 26 := ![1, 6, 7, 8, 9, 21, 20, 19, 18, 17, 16]
def f0Private : Fin 4 → Fin 26 := ![25, 24, 23, 22]
def f0Fibre : Fin 11 → Fin 26 := ![0, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15]

/-- Partition index of `Fin 26` into `f0Direct` (0..10), `f0Fibre` (11..21), `f0Private` (22..25). -/
def f0PartIdx : Fin 26 → Fin 26 :=
  ![11, 0, 12, 13, 14, 15, 1, 2, 3, 4, 16, 17, 18, 19, 20, 21, 10, 9, 8, 7, 6, 5, 25, 24, 23, 22]

theorem f0Part_direct : ∀ r : Fin 11, f0PartIdx (f0Direct r) = ⟨r.1, by omega⟩ := by decide
theorem f0Part_fibre : ∀ r : Fin 11, f0PartIdx (f0Fibre r) = ⟨r.1 + 11, by omega⟩ := by decide
theorem f0Part_private : ∀ q : Fin 4, f0PartIdx (f0Private q) = ⟨q.1 + 22, by omega⟩ := by decide
theorem f0Direct_eq_upper0 : ∀ r : Fin 11, f0Direct r = upper26Direct 0 r := by decide
theorem f0Private_eq_low11 : ∀ q : Fin 4, f0Private q = low26Col ((0 : Fin 5).succAbove q) 11 := by decide

/-- Map each non-private column `c ∈ Fin 26` (`f0PartIdx c < 22`) to its free variable in `Fin 24`
(`0..10 = direct0`, `11 = β`, `12 = z₁`, `13..23 = fibre0`). -/
def zVFreeIdx (c : Fin 26) : Fin 24 :=
  let k := (f0PartIdx c).1
  if hk : k < 11 then ⟨k, by omega⟩
  else if hk2 : k < 22 then ⟨k + 2, by omega⟩
  else 0

theorem f0Part_direct_lt : ∀ r : Fin 11, (f0PartIdx (f0Direct r)).1 < 22 := by decide
theorem f0Part_fibre_lt : ∀ r : Fin 11, (f0PartIdx (f0Fibre r)).1 < 22 := by decide
theorem f0Part_private_not_lt : ∀ q : Fin 4, ¬ (f0PartIdx (f0Private q)).1 < 22 := by decide
theorem f0Part_private_sub : ∀ q : Fin 4, (⟨(f0PartIdx (f0Private q)).1 - 22, by omega⟩ : Fin 4) = q := by decide
theorem zVFreeIdx_f0Direct : ∀ r : Fin 11, zVFreeIdx (f0Direct r) = ⟨r.1, by omega⟩ := by decide
theorem f0Part_lt22_cases : ∀ c : Fin 26, (f0PartIdx c).1 < 22 →
    (∃ r : Fin 11, c = f0Direct r ∧ zVFreeIdx c = ⟨r.1, by omega⟩) ∨
    (∃ r : Fin 11, c = f0Fibre r ∧ zVFreeIdx c = ⟨r.1 + 13, by omega⟩) := by decide
theorem f0Part_ge22_eq_private : ∀ c : Fin 26, ¬ (f0PartIdx c).1 < 22 →
    c = f0Private ⟨(f0PartIdx c).1 - 22, by omega⟩ := by decide
theorem f0Part_ge22_eq_low11 : ∀ c : Fin 26, ¬ (f0PartIdx c).1 < 22 →
    c = low26Col ((0 : Fin 5).succAbove ⟨(f0PartIdx c).1 - 22, by omega⟩) 11 := by decide
theorem f0Part_lt22_delta01_cases : ∀ c : Fin 26, (f0PartIdx c).1 < 22 →
    (∃ r : Fin 11, c = f0Direct r ∧ zVFreeIdx c = ⟨r.1, by omega⟩ ∧
      upperDelta01Direct 0 r = delta01Index (f0Direct r)) ∨
    (∃ r : Fin 11, c = f0Fibre r ∧ zVFreeIdx c = ⟨r.1 + 13, by omega⟩) := by decide

theorem zV_low_nonpriv : ∀ (q : Fin 4) (r : Fin 15), r ≠ 11 →
    (f0PartIdx (low26Col ((0 : Fin 5).succAbove q) r)).1 < 22 := by decide

theorem zV_low_inj : ∀ q : Fin 4,
    Function.Injective (fun r : {r : Fin 15 // r ≠ 11} ↦ zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r.1)) := by
  decide

theorem zV_low_ne_11_12 : ∀ (q : Fin 4) (r : Fin 15), r ≠ 11 →
    zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r) ≠ 11 ∧
    zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r) ≠ 12 := by decide

/-- Helper: `fracDeriv 0 (RF / SF) ≠ 0` transfers to `fracDeriv 11 (evalF4 RF SF (X 11) (X 0) (X 1) (X c)) ≠ 0`
for any `c ∈ Fin n` distinct from `0, 1, 11`! -/
private theorem fracDeriv_evalF4_slot0_ne_zero {n : ℕ} (hn : 11 < n)
    (RF SF : MvPolynomial (Fin 4) K) (hSF : SF ≠ 0)
    (hFb : fracDeriv 0
      (algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) RF /
       algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF) ≠ 0)
    (c : Fin n) (hc0 : c.1 ≠ 0) (hc1 : c.1 ≠ 1) (hc11 : c.1 ≠ 11) :
    let Xf : Fin n → FractionRing (MvPolynomial (Fin n) K) := Xfrac (K := K)
    fracDeriv ⟨11, hn⟩ (evalF4 RF SF (Xf ⟨11, hn⟩) (Xf ⟨0, by omega⟩) (Xf ⟨1, by omega⟩) (Xf c)) ≠ 0 := by
  intro Xf
  let ι : Fin 4 → Fin n := ![⟨11, hn⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, c]
  have hι : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; have := congrArg Fin.val hab; simp [ι] at this; try omega)
  have heq : evalF4 RF SF (Xf ⟨11, hn⟩) (Xf ⟨0, by omega⟩) (Xf ⟨1, by omega⟩) (Xf c) =
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (rename ι RF) /
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (rename ι SF) := by
    have hr (P : MvPolynomial (Fin 4) K) :
        aeval ![Xf ⟨11, hn⟩, Xf ⟨0, by omega⟩, Xf ⟨1, by omega⟩, Xf c] P =
          algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (rename ι P) := by
      rw [algebraMap_rename_eq_aeval]; congr 2; funext i; fin_cases i <;> rfl
    rw [evalF4, hr RF, hr SF]
  rw [heq]
  intro hz
  exact hFb ((fracDeriv_rename_frac_eq_zero_iff ι hι hSF 0).mp hz)

/-- Helper: `fracDeriv t (evalF4 RF SF (X a0) (X a1) (X a2) (X a3)) = 0` when `t` is not among `a0, a1, a2, a3`. -/
private theorem fracDeriv_evalF4_eq_zero_of_notMem {n : ℕ}
    (RF SF : MvPolynomial (Fin 4) K) (a : Fin 4 → Fin n)
    (hSF : rename a SF ≠ 0) (t : Fin n) (ht : ∀ i : Fin 4, a i ≠ t) :
    let Xf : Fin n → FractionRing (MvPolynomial (Fin n) K) := Xfrac (K := K)
    fracDeriv t (evalF4 RF SF (Xf (a 0)) (Xf (a 1)) (Xf (a 2)) (Xf (a 3))) = 0 := by
  intro Xf
  have hr (P : MvPolynomial (Fin 4) K) :
      aeval ![Xf (a 0), Xf (a 1), Xf (a 2), Xf (a 3)] P =
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (rename a P) := by
    rw [algebraMap_rename_eq_aeval]; congr 2; funext i; fin_cases i <;> rfl
  rw [evalF4, hr RF, hr SF]
  exact fracDeriv_rename_frac_eq_zero_of_notMem a hSF t ht

/-- Build the 26-tuple of `Z_V` inside `LocalHom σ` given local lag targets `zL : Fin 4 → LocalHom σ`! -/
private def buildZVLocal {R : Type*} [Field R] [Algebra K R]
    (Q : MvPolynomial (Vertex 4) K)
    (σ : MvPolynomial (Fin 24) K →ₐ[K] R)
    (zL : Fin 4 → LocalHom σ)
    (hden : ∀ q : Fin 4,
      specHom σ (aeval (update (fun r : Fin 15 ↦
        algebraMap (MvPolynomial (Fin 24) K) (LocalHom σ)
          (X (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL q))
        (revRootDen Q 11)) ≠ 0) :
    Fin 26 → LocalHom σ := fun c ↦
  let k := (f0PartIdx c).1
  if hk : k < 22 then algebraMap (MvPolynomial (Fin 24) K) (LocalHom σ) (X (zVFreeIdx c))
  else
    let q : Fin 4 := ⟨k - 22, by omega⟩
    let uq : Fin 15 → LocalHom σ := update (fun r : Fin 15 ↦
      algebraMap (MvPolynomial (Fin 24) K) (LocalHom σ)
        (X (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL q)
    divLocal σ (aeval uq (revRootNum Q 11)) (aeval uq (revRootDen Q 11)) (hden q)

/-- The four lag targets on `Z_V` (`Fin 24`). -/
def zVLagDef (RF SF : MvPolynomial (Fin 4) K) (q : Fin 4) : FractionRing (MvPolynomial (Fin 24) K) :=
  let X24 : Fin 24 → FractionRing (MvPolynomial (Fin 24) K) := Xfrac (K := K)
  if hq : q.1 = 0 then X24 12
  else evalF4 RF SF (X24 11) (X24 0) (X24 1) (X24 ⟨q.1 + 4, by omega⟩)

/-- The 26 initial coordinates on `Z_V` (`Fin 24`). -/
def zVCoord (Q : MvPolynomial (Vertex 4) K) (RF SF : MvPolynomial (Fin 4) K) (c : Fin 26) :
    FractionRing (MvPolynomial (Fin 24) K) :=
  let X24 : Fin 24 → FractionRing (MvPolynomial (Fin 24) K) := Xfrac (K := K)
  let k := (f0PartIdx c).1
  if hk : k < 22 then X24 (zVFreeIdx c)
  else
    let q : Fin 4 := ⟨k - 22, by omega⟩
    let uq : Fin 15 → FractionRing (MvPolynomial (Fin 24) K) :=
      update (fun r : Fin 15 ↦ X24 (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r))) 11 (zVLagDef RF SF q)
    aeval uq (revRootNum Q 11) / aeval uq (revRootDen Q 11)

/-- Step 1 of Case (i): `ker(paramV) = ker(psi01Delta Q 0)`, contains `(A₁₅, B₁₅)`, and has height 2. -/
private theorem psi01DeltaCoord_lag_eq_caseI (Q : MvPolynomial (Vertex 4) K) (r : Fin 15) (hr : ¬ r.1 < 11)
    (m : Fin 5) (hm : (0 : Fin 5).succAbove ⟨r.1 - 11, by omega⟩ = m) :
    psi01DeltaCoord Q 0 r = delta01Lag Q m := by
  unfold psi01DeltaCoord
  simp only [hr, ↓reduceDIte]
  exact congrArg (delta01Lag Q) hm

private theorem caseI_paramV_ker_height [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hvan : deltaMap 0 N = 0 ∧ deltaMap 0 D = 0)
    {RF SF : MvPolynomial (Fin 4) K} (hSF0 : SF ≠ 0)
    (hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q)
    (hSF_eval : eval x SF ≠ 0)
    (hFb : fracDeriv 0
      (algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) RF /
       algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF) ≠ 0) :
    RingHom.ker (paramV RF SF).toRingHom = RingHom.ker (psi01Delta Q 0).toRingHom ∧
    n01A15 Q ∈ RingHom.ker (paramV RF SF).toRingHom ∧
    n01B15 Q ∈ RingHom.ker (paramV RF SF).toRingHom ∧
    (RingHom.ker (paramV RF SF).toRingHom).height = 2 := by
  have ht : top4V ∈ Q.vars := by rw [mem_vars_iff_degreeOf_ne_zero, hFull top4V]; exact one_ne_zero
  have hvan0 := psi01Delta_vanish_AB hMA hA hfacA hfacB hvan 0
  -- ==========================================================================
  -- Step 1: `ker(paramV) = ker(psi01Delta Q 0)`, contains `(A₁₅, B₁₅)`, height 2
  -- ==========================================================================
  let uV : Fin 13 → Delta01Frac K := fun j ↦
    if hj : j.1 < 11 then algebraMap (Delta01Ring K) (Delta01Frac K) (X (upperDelta01Direct 0 ⟨j.1, hj⟩))
    else if j.1 = 11 then algebraMap (Delta01Ring K) (Delta01Frac K) (X 0)
    else delta01Lag Q 1
  have huV_indep : ∀ P : MvPolynomial (Fin 13) K, aeval uV P = 0 → P = 0 := by
    let cols13 : Fin 13 → Fin 19 := fun j ↦
      if hj : j.1 < 11 then upperDelta01Direct 0 ⟨j.1, hj⟩
      else if j.1 = 11 then 0
      else 18
    have hcols_inj : Function.Injective cols13 := by decide
    apply algIndep_of_jacobian_det_ne_zero uV cols13
    let J := Matrix.of fun i j : Fin 13 ↦ fracDeriv (cols13 j) (uV i)
    have htri : J.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      have hi12 : i.1 < 12 := by have := j.isLt; omega
      have hrow : uV i = algebraMap (Delta01Ring K) (Delta01Frac K) (X (cols13 i)) := by
        by_cases hi : i.1 < 11
        · simp [uV, cols13, hi]
        · have hi11 : i.1 = 11 := by omega
          simp [uV, cols13, hi11]
      simp only [J, Matrix.of_apply, hrow, fracDeriv_algebraMap, pderiv_X]
      rw [Pi.single_eq_of_ne (hcols_inj.ne (ne_of_lt hlt)), map_zero]
    rw [Matrix.det_of_isLowerTriangular J htri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    by_cases hi12 : i.1 < 12
    · have hrow : uV i = algebraMap (Delta01Ring K) (Delta01Frac K) (X (cols13 i)) := by
        by_cases hi : i.1 < 11
        · simp [uV, cols13, hi]
        · have hi11 : i.1 = 11 := by omega
          simp [uV, cols13, hi11]
      simp [J, hrow, fracDeriv_algebraMap, pderiv_X]
    · have hi : i = 12 := by ext; omega
      subst hi
      have hrow : uV 12 = delta01Lag Q 1 := by simp [uV]
      have h18 : (18 : Fin 19) = lowDelta01Col 1 11 := by decide
      have hcol : cols13 12 = lowDelta01Col 1 11 := by simp [cols13, h18]
      simp only [J, Matrix.of_apply, hrow, hcol]
      rw [delta01Lag_eq_rename_full hMA 1]
      intro hz
      exact fracDeriv_n01Tau_ne_zero hMA hI hFull 11
        ((fracDeriv_rename_frac_eq_zero_iff (lowDelta01Col 1)
          (lowDelta01Col_injective 1 (Or.inr rfl)) (n01A15_ne_zero hMA ht) 11).mp hz)
  let subVFrac : FractionRing (MvPolynomial (Fin 13) K) →ₐ[K] Delta01Frac K :=
    liftAlgHomOfAlgIndep uV huV_indep
  have hsubV_comp : subVFrac.comp (paramV RF SF) = psi01Delta Q 0 := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply, paramV, psi01Delta, aeval_X]
    have hX (j : Fin 13) : subVFrac (Xfrac (K := K) j) = uV j := by
      rw [Xfrac, liftAlgHomOfAlgIndep_algebraMap, aeval_X]
    have hF (q : Fin 3) :
        subVFrac (evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
          (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 13))) =
          evalF4 RF SF (uV 11) (uV 0) (uV 1) (uV ⟨q.1 + 5, by omega⟩) := by
      have hcomp (P : MvPolynomial (Fin 4) K) :
          subVFrac (aeval ![Xfrac (K := K) (11 : Fin 13), Xfrac (K := K) (0 : Fin 13),
            Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 13)] P) =
            aeval ![uV 11, uV 0, uV 1, uV ⟨q.1 + 5, by omega⟩] P := by
        rw [← AlgHom.comp_apply, comp_aeval]
        congr 2; funext i; fin_cases i <;> simp [hX]
      rw [evalF4, map_div₀, hcomp RF, hcomp SF, evalF4]
    by_cases hr : r.1 < 11
    · simp [paramVCoord, psi01DeltaCoord, hr, hX, uV]
    · have hrc : r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
      rcases hrc with rfl | rfl | rfl | rfl
      · have hp : paramVCoord RF SF (11 : Fin 15) = Xfrac (K := K) (12 : Fin 13) := by
          simp [paramVCoord]
        have hu12 : uV (12 : Fin 13) = delta01Lag Q 1 := by simp [uV]
        rw [hp, hX, hu12, psi01DeltaCoord_lag_eq_caseI Q 11 (by decide) 1 (by decide)]
      · rw [psi01DeltaCoord_lag_eq_caseI Q 12 (by decide) 2 (by decide)]
        have hp : paramVCoord RF SF (12 : Fin 15) =
            evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
              (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (5 : Fin 13)) := by
          simp [paramVCoord]
        rw [hp]
        have hF0 := hF 0
        change subVFrac (evalF4 RF SF (Xfrac 11) (Xfrac 0) (Xfrac 1) (Xfrac 5)) =
          evalF4 RF SF (uV 11) (uV 0) (uV 1) (uV 5) at hF0
        rw [hF0]
        have hd2 := (delta01Lag_eq_evalF4 hMA hA hcross hSF_eval 2 (Or.inl rfl)).1
        have hu0 : uV 0 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 1) := by simp [uV]; rfl
        have hu1 : uV 1 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 5) := by simp [uV]; rfl
        have hu5 : uV 5 = algebraMap (Delta01Ring K) (Delta01Frac K) (X (lowSigma01Col 2 8)) := by
          simp [uV]; rfl
        have hu11 : uV 11 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 0) := by simp [uV]
        rw [hu11, hu0, hu1, hu5, ← hd2]
      · rw [psi01DeltaCoord_lag_eq_caseI Q 13 (by decide) 3 (by decide)]
        have hp : paramVCoord RF SF (13 : Fin 15) =
            evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
              (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (6 : Fin 13)) := by
          simp [paramVCoord]
        rw [hp]
        have hF1 := hF 1
        change subVFrac (evalF4 RF SF (Xfrac 11) (Xfrac 0) (Xfrac 1) (Xfrac 6)) =
          evalF4 RF SF (uV 11) (uV 0) (uV 1) (uV 6) at hF1
        rw [hF1]
        have hd3 := (delta01Lag_eq_evalF4 hMA hA hcross hSF_eval 3 (Or.inr (Or.inl rfl))).1
        have hu0 : uV 0 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 1) := by simp [uV]; rfl
        have hu1 : uV 1 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 5) := by simp [uV]; rfl
        have hu6 : uV 6 = algebraMap (Delta01Ring K) (Delta01Frac K) (X (lowSigma01Col 3 8)) := by
          simp [uV]; rfl
        have hu11 : uV 11 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 0) := by simp [uV]
        rw [hu11, hu0, hu1, hu6, ← hd3]
      · rw [psi01DeltaCoord_lag_eq_caseI Q 14 (by decide) 4 (by decide)]
        have hp : paramVCoord RF SF (14 : Fin 15) =
            evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
              (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (7 : Fin 13)) := by
          simp [paramVCoord]
        rw [hp]
        have hF2 := hF 2
        change subVFrac (evalF4 RF SF (Xfrac 11) (Xfrac 0) (Xfrac 1) (Xfrac 7)) =
          evalF4 RF SF (uV 11) (uV 0) (uV 1) (uV 7) at hF2
        rw [hF2]
        have hd4 := (delta01Lag_eq_evalF4 hMA hA hcross hSF_eval 4 (Or.inr (Or.inr rfl))).1
        have hu0 : uV 0 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 1) := by simp [uV]; rfl
        have hu1 : uV 1 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 5) := by simp [uV]; rfl
        have hu7 : uV 7 = algebraMap (Delta01Ring K) (Delta01Frac K) (X (lowSigma01Col 4 8)) := by
          simp [uV]; rfl
        have hu11 : uV 11 = algebraMap (Delta01Ring K) (Delta01Frac K) (X 0) := by simp [uV]
        rw [hu11, hu0, hu1, hu7, ← hd4]
  let pV : Ideal (MvPolynomial (Fin 15) K) := RingHom.ker (paramV RF SF).toRingHom
  have : pV.IsPrime := RingHom.ker_isPrime _
  have hpV_eq_delta : pV = RingHom.ker (psi01Delta Q 0).toRingHom := by
    ext P
    change paramV RF SF P = 0 ↔ psi01Delta Q 0 P = 0
    rw [← hsubV_comp, AlgHom.comp_apply]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ subVFrac.toRingHom.injective (h.trans (map_zero _).symm)⟩
  have hAV : n01A15 Q ∈ pV := by rw [hpV_eq_delta]; exact hvan0.1
  have hBV : n01B15 Q ∈ pV := by rw [hpV_eq_delta]; exact hvan0.2
  have hpV_ht : pV.height = 2 := by
    apply le_antisymm
    · let S13 : Finset (Fin 15) := Finset.univ.filter (fun r : Fin 15 ↦ r.1 < 13)
      have hS13_card : S13.card = 13 := by decide
      have hle := height_le_card_compl_of_disjoint_subring S13 pV (fun F hFp ↦ by
        let e13 : Fin 13 ≃ S13 :=
          { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
            invFun := fun r ↦ ⟨r.1.1, (Finset.mem_filter.mp r.2).2⟩
            left_inv := fun i ↦ rfl
            right_inv := fun r ↦ rfl }
        let F13 : MvPolynomial (Fin 13) K := rename e13.symm F
        have hF13_zero : aeval (fun i : Fin 13 ↦ paramVCoord RF SF ⟨i.1, by omega⟩) F13 = 0 := by
          have h1 : rename (fun i : Fin 13 ↦ (⟨i.1, by omega⟩ : Fin 15)) F13 = rename Subtype.val F := by
            dsimp only [F13]; rw [rename_rename]; congr 1
          have h0 : paramV RF SF (rename (fun i : Fin 13 ↦ (⟨i.1, by omega⟩ : Fin 15)) F13) = 0 := by
            rw [h1]; exact hFp
          rw [paramV, aeval_rename] at h0; exact h0
        let cols13 : Fin 13 → Fin 13 := fun j ↦
          if hj : j.1 < 11 then j else if j.1 = 11 then 12 else 11
        have hcols_inj : Function.Injective cols13 := by decide
        have hdet : (Matrix.of fun i j : Fin 13 ↦
            fracDeriv (cols13 j) (paramVCoord RF SF ⟨i.1, by omega⟩)).det ≠ 0 := by
          let J := Matrix.of fun i j : Fin 13 ↦
            fracDeriv (cols13 j) (paramVCoord RF SF ⟨i.1, by omega⟩)
          have htri : J.BlockTriangular OrderDual.toDual := by
            intro i j hij
            have hlt : i < j := hij
            have hi12 : i.1 < 12 := by have := j.isLt; omega
            have hrow : paramVCoord RF SF ⟨i.1, by omega⟩ = Xfrac (K := K) (cols13 i) := by
              by_cases hi : i.1 < 11
              · simp [paramVCoord, cols13, hi]
              · have hi11 : i.1 = 11 := by omega
                simp [paramVCoord, cols13, hi11]
            simp only [J, Matrix.of_apply, hrow, Xfrac, fracDeriv_algebraMap, pderiv_X]
            rw [Pi.single_eq_of_ne (hcols_inj.ne (ne_of_lt hlt)), map_zero]
          rw [Matrix.det_of_isLowerTriangular J htri]
          refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
          by_cases hi12 : i.1 < 12
          · have hrow : paramVCoord RF SF ⟨i.1, by omega⟩ = Xfrac (K := K) (cols13 i) := by
              by_cases hi : i.1 < 11
              · simp [paramVCoord, cols13, hi]
              · have hi11 : i.1 = 11 := by omega
                simp [paramVCoord, cols13, hi11]
            simp [J, hrow, Xfrac, fracDeriv_algebraMap, pderiv_X]
          · have hi : i = 12 := by ext; omega
            subst hi
            have hrow : paramVCoord RF SF ⟨12, by omega⟩ =
                evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
                  (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (5 : Fin 13)) := by simp [paramVCoord]
            have hcol : cols13 12 = 11 := by decide
            simp only [J, Matrix.of_apply, hcol]
            exact fracDeriv_evalF4_slot0_ne_zero (by omega) RF SF hSF0 hFb 5
              (by decide) (by decide) (by decide)
        have hF13_eq0 := algIndep_of_jacobian_det_ne_zero
          (fun i : Fin 13 ↦ paramVCoord RF SF ⟨i.1, by omega⟩) cols13 hdet F13 hF13_zero
        exact rename_injective e13.symm e13.symm.injective (hF13_eq0.trans (map_zero _).symm))
      rw [Fintype.card_fin, hS13_card] at hle
      exact hle
    · exact two_le_height_of_coprime_mem (n01A15_ne_zero hMA ht)
        (isRelPrime_n01A15_n01B15 hMA hI ht) pV hAV hBV
  exact ⟨hpV_eq_delta, hAV, hBV, hpV_ht⟩

/-- Step 2a of Case (i): `zVCoord` satisfies face-0 clearing and `(A₁₅, B₁₅)` vanish on `Ψ₁(Z_V)`. -/
private theorem caseI_ZV_vanish [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    {RF SF : MvPolynomial (Fin 4) K}
    (hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q)
    (hSF_eval : eval x SF ≠ 0)
    (hAV : paramV RF SF (n01A15 Q) = 0) (hBV : paramV RF SF (n01B15 Q) = 0) :
    let X24 : Fin 24 → FractionRing (MvPolynomial (Fin 24) K) := Xfrac (K := K)
    (∀ q : Fin 3, rename (![11, 0, 1, ⟨q.1 + 5, by omega⟩] : Fin 4 → Fin 24) SF ≠ 0) ∧
    (∀ q : Fin 4,
      let uq : Fin 15 → FractionRing (MvPolynomial (Fin 24) K) :=
        update (fun r : Fin 15 ↦ X24 (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r))) 11 (zVLagDef RF SF q)
      aeval uq (revRootDen Q 11) ≠ 0) ∧
    (∀ q : Fin 4, upperFaceCoord (K := K) Q (zVCoord Q RF SF) 0 ⟨q.1 + 11, by omega⟩ = zVLagDef RF SF q) ∧
    aeval (upperFaceCoord (K := K) Q (zVCoord Q RF SF) 1) (n01A15 Q) = 0 ∧
    aeval (upperFaceCoord (K := K) Q (zVCoord Q RF SF) 1) (n01B15 Q) = 0 := by
  -- 2a. Layered specialization `ptZV : Fin 24 → K`:
  let ptZV : Fin 24 → K := fun j ↦
    if hj : j.1 < 11 then baseInit26 x (f0Direct ⟨j.1, hj⟩)
    else if j.1 = 11 then x 0
    else if j.1 = 12 then x4Val Q x
    else baseInit26 x (f0Fibre ⟨j.1 - 13, by omega⟩)
  let σpt : MvPolynomial (Fin 24) K →ₐ[K] K := aeval (R := K) ptZV
  have hptZV_free : ∀ c : Fin 26, (f0PartIdx c).1 < 22 → ptZV (zVFreeIdx c) = baseInit26 x c := by
    intro c hc
    rcases f0Part_lt22_cases c hc with ⟨r, rfl, hz⟩ | ⟨r, rfl, hz⟩
    · rw [hz]; simp [ptZV, r.isLt]
    · rw [hz]; simp [ptZV, show ¬ (r.1 + 13 < 11) by omega, show r.1 + 13 ≠ 11 by omega,
        show r.1 + 13 ≠ 12 by omega]
  have hptZV_F_arg (q : Fin 3) :
      ptZV ∘ ![11, 0, 1, ⟨q.1 + 5, by omega⟩] = x := by
    funext i
    fin_cases i
    · simp [ptZV]
    · simp [ptZV, f0Direct, baseInit26_eq_wt]; rfl
    · simp [ptZV, f0Direct, baseInit26_eq_wt]; rfl
    · fin_cases q <;> (simp [ptZV, f0Direct, baseInit26_eq_wt]; rfl)
  have hptZV_SF (q : Fin 3) : σpt (rename ![11, 0, 1, ⟨q.1 + 5, by omega⟩] SF) ≠ 0 := by
    change eval ptZV (rename _ SF) ≠ 0
    rw [eval_rename, hptZV_F_arg q]; exact hSF_eval
  let zL_pt : Fin 4 → LocalHom σpt := fun q ↦
    if hq : q.1 = 0 then algebraMap (MvPolynomial (Fin 24) K) (LocalHom σpt) (X 12)
    else mkLocal σpt (rename ![11, 0, 1, ⟨(⟨q.1 - 1, by omega⟩ : Fin 3).1 + 5, by omega⟩] RF)
           (rename ![11, 0, 1, ⟨(⟨q.1 - 1, by omega⟩ : Fin 3).1 + 5, by omega⟩] SF)
           (hptZV_SF ⟨q.1 - 1, by omega⟩)
  have hzL_pt_spec (q : Fin 4) : specHom σpt (zL_pt q) = x4Val Q x := by
    by_cases hq : q.1 = 0
    · simp only [zL_pt, hq, ↓reduceDIte, specHom_algebraMap, σpt, aeval_X]; simp [ptZV]
    · simp only [zL_pt, hq, ↓reduceDIte, specHom_mkLocal]
      change eval ptZV (rename _ RF) / eval ptZV (rename _ SF) = x4Val Q x
      rw [eval_rename, eval_rename, hptZV_F_arg ⟨q.1 - 1, by omega⟩]
      exact eval_F4_layered hMA hΔ hα hA hcross hSF_eval
  have hzL_pt_toFrac (q : Fin 4) : toFracHom σpt (zL_pt q) = zVLagDef RF SF q := by
    by_cases hq : q.1 = 0
    · simp only [zL_pt, hq, ↓reduceDIte, toFracHom_algebraMap, zVLagDef, Xfrac]
    · simp only [zL_pt, hq, ↓reduceDIte, toFracHom_mkLocal, zVLagDef, evalF4]
      have hidx : (⟨(⟨q.1 - 1, by omega⟩ : Fin 3).1 + 5, by omega⟩ : Fin 24) = ⟨q.1 + 4, by omega⟩ := by
        ext; simp; omega
      rw [hidx, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
      congr 1 <;> (congr 2; funext i; fin_cases i <;> rfl)
  have hptZV_den (q : Fin 4) :
      specHom σpt (aeval (update (fun r : Fin 15 ↦
        algebraMap (MvPolynomial (Fin 24) K) (LocalHom σpt)
          (X (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL_pt q))
        (revRootDen Q 11)) ≠ 0 := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have hvec : (specHom σpt ∘ update (fun r : Fin 15 ↦
          algebraMap (MvPolynomial (Fin 24) K) (LocalHom σpt)
            (X (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL_pt q)) =
        update (fun r : Fin 15 ↦ baseInit26 x (low26Col ((0 : Fin 5).succAbove q) r)) 11 (x4Val Q x) := by
      funext r
      by_cases hr : r = 11
      · subst hr; simp [hzL_pt_spec]
      · simp only [Function.comp_apply, update_of_ne hr, specHom_algebraMap]
        dsimp only [σpt]; rw [aeval_X]; exact hptZV_free _ (zV_low_nonpriv q r hr)
    change aeval (specHom σpt ∘ _) (revRootDen Q 11) ≠ 0
    rw [hvec]
    change eval _ (revRootDen Q 11) ≠ 0
    rw [eval_revRootDen11_layered hMA hA]
    exact mul_ne_zero (neg_ne_zero.mpr hA) hg0
  let yL_pt : Fin 26 → LocalHom σpt := buildZVLocal Q σpt zL_pt hptZV_den
  have hyL_pt_spec : ∀ c : Fin 26, specHom σpt (yL_pt c) = baseInit26 x c := by
    intro c
    by_cases hc : (f0PartIdx c).1 < 22
    · simp only [yL_pt, buildZVLocal, hc, ↓reduceDIte, specHom_algebraMap, σpt, aeval_X]
      exact hptZV_free c hc
    · simp only [yL_pt, buildZVLocal, hc, ↓reduceDIte, specHom_divLocal]
      let q : Fin 4 := ⟨(f0PartIdx c).1 - 22, by omega⟩
      have hc_eq : c = low26Col ((0 : Fin 5).succAbove q) 11 := f0Part_ge22_eq_low11 c hc
      have harg_eq (P : MvPolynomial (Fin 15) K) :
          specHom σpt (aeval (update (fun r : Fin 15 ↦
            algebraMap (MvPolynomial (Fin 24) K) (LocalHom σpt)
              (X (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL_pt q)) P) =
            eval (update (fun r : Fin 15 ↦ baseInit26 x (low26Col ((0 : Fin 5).succAbove q) r)) 11 (x4Val Q x)) P := by
        rw [← AlgHom.comp_apply, comp_aeval]
        change eval _ P = eval _ P
        congr 2; funext r
        by_cases hr : r = 11
        · subst hr; simp [hzL_pt_spec]
        · simp only [update_of_ne hr, specHom_algebraMap, σpt, aeval_X]
          exact hptZV_free _ (zV_low_nonpriv q r hr)
      rw [harg_eq (revRootNum Q 11), harg_eq (revRootDen Q 11),
        eval_revRoot_layered_eq hMA hΔ hα hA hg0, ← hc_eq]
  -- Define `yZV : Fin 26 → K(24)` via `toFracHom`!
  let yZV : Fin 26 → FractionRing (MvPolynomial (Fin 24) K) :=
    fun c ↦ toFracHom σpt (yL_pt c)
  let X24 : Fin 24 → FractionRing (MvPolynomial (Fin 24) K) := Xfrac (K := K)
  let zVLag := zVLagDef RF SF
  have hyZV_free : ∀ c : Fin 26, (f0PartIdx c).1 < 22 → yZV c = X24 (zVFreeIdx c) := by
    intro c hc
    simp only [yZV, yL_pt, buildZVLocal, hc, ↓reduceDIte, toFracHom, IsLocalization.liftAlgHom_apply,
      IsLocalization.lift_eq, X24, Xfrac]
    rfl
  have hyZV_priv (q : Fin 4) :
      let uq : Fin 15 → FractionRing (MvPolynomial (Fin 24) K) :=
        update (fun r : Fin 15 ↦ X24 (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r))) 11 (zVLag q)
      yZV (f0Private q) = aeval uq (revRootNum Q 11) / aeval uq (revRootDen Q 11) ∧
      aeval uq (revRootDen Q 11) ≠ 0 := by
    intro uq
    have hnot : ¬ (f0PartIdx (f0Private q)).1 < 22 := f0Part_private_not_lt q
    have hq_eq : (⟨(f0PartIdx (f0Private q)).1 - 22, by omega⟩ : Fin 4) = q := f0Part_private_sub q
    have hu_eq (P : MvPolynomial (Fin 15) K) :
        toFracHom σpt (aeval (update (fun r : Fin 15 ↦
          algebraMap (MvPolynomial (Fin 24) K) (LocalHom σpt)
            (X (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL_pt q)) P) = aeval uq P := by
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2; funext r
      by_cases hr : r = 11
      · subst hr; simp [uq, zVLag, hzL_pt_toFrac]
      · simp only [update_of_ne hr, uq, toFracHom,
          IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq, X24, Xfrac]
        rfl
    refine ⟨?_, ?_⟩
    · simp only [yZV, yL_pt, buildZVLocal, hnot, ↓reduceDIte, hq_eq, toFracHom_divLocal]
      rw [hu_eq, hu_eq]
    · rw [← hu_eq]
      exact toFracHom_ne_zero_of_specHom_ne_zero _ (hptZV_den q)
  -- Check that `upperFaceCoord Q yZV 0` equals `paramVCoord RF SF` lifted to `Fin 24`!
  let emb13To24 : FractionRing (MvPolynomial (Fin 13) K) →ₐ[K] FractionRing (MvPolynomial (Fin 24) K) :=
    liftAlgHomOfAlgIndep (fun j : Fin 13 ↦ X24 ⟨j.1, by omega⟩) (fun F hF ↦ by
      have h1 : aeval (fun j : Fin 13 ↦ X24 ⟨j.1, by omega⟩) F =
          algebraMap (MvPolynomial (Fin 24) K) _ (rename (fun j : Fin 13 ↦ (⟨j.1, by omega⟩ : Fin 24)) F) :=
        (algebraMap_rename_eq_aeval _ F).symm
      rw [h1] at hF
      have h2 := IsFractionRing.injective (MvPolynomial (Fin 24) K) (FractionRing (MvPolynomial (Fin 24) K))
        (hF.trans (map_zero _).symm)
      exact rename_injective (fun j : Fin 13 ↦ (⟨j.1, by omega⟩ : Fin 24))
        (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)) (by rw [map_zero]; exact h2))
  have hAm_zv : ∀ m : Fin 5, initPull (K := K) yZV (lowerA4 (polyFn Q) m) ≠ 0 := by
    intro m
    have hpull_toFrac : initPull (K := K) yZV (lowerA4 (polyFn Q) m) =
        toFracHom σpt (initPull (K := K) yL_pt (lowerA4 (polyFn Q) m)) := by
      change initPull (K := K) yZV _ = ((toFracHom _).comp (initPull (K := K) yL_pt)) _
      congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, yZV]
    rw [hpull_toFrac]
    apply toFracHom_ne_zero_of_specHom_ne_zero
    have hpull_spec : specHom σpt (initPull (K := K) yL_pt (lowerA4 (polyFn Q) m)) =
        eval (baseInit x) (lowerA4 (polyFn Q) m) := by
      rw [eval_baseInit_eq_initPull]
      change ((specHom _).comp (initPull (K := K) yL_pt)) _ = _
      congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, hyL_pt_spec]
    rw [hpull_spec, eval_baseInit_lowerA4 hMA x m]; exact hA
  have hpsi0_zv_eq : upperFaceCoord (K := K) Q yZV 0 = fun r ↦ emb13To24 (paramVCoord RF SF r) := by
    funext r
    have hX13 (j : Fin 13) : emb13To24 (algebraMap (MvPolynomial (Fin 13) K) _ (X j)) = X24 ⟨j.1, by omega⟩ := by
      rw [liftAlgHomOfAlgIndep_algebraMap, aeval_X]
    by_cases hr : r.1 < 11
    · simp only [upperFaceCoord, paramVCoord, hr, ↓reduceDIte, Xfrac, hX13]
      rw [← f0Direct_eq_upper0 ⟨r.1, hr⟩, hyZV_free _ (f0Part_direct_lt _), zVFreeIdx_f0Direct]
    · have hq : r.1 - 11 < 4 := by omega
      let q : Fin 4 := ⟨r.1 - 11, hq⟩
      have hlag : upperFaceCoord (K := K) Q yZV 0 r = zVLag q := by
        simp only [upperFaceCoord, hr, ↓reduceDIte]
        have hmA : initPull (K := K) yZV (lowerA4 (polyFn Q) ((0 : Fin 5).succAbove q)) ≠ 0 := hAm_zv _
        rw [div_eq_iff hmA]
        rw [initPull_lowerA4 hMA, initPull_lowerB4 hMA]
        have hvec : (fun r' : Fin 15 ↦ yZV (low26Col ((0 : Fin 5).succAbove q) r')) =
            update (fun r' : Fin 15 ↦ X24 (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r'))) 11
              (yZV (f0Private q)) := by
          funext r'
          by_cases hr' : r' = 11
          · subst hr'; rw [update_self, f0Private_eq_low11]
          · rw [update_of_ne hr', hyZV_free _ (zV_low_nonpriv q r' hr')]
        rw [hvec]
        obtain ⟨hlam, hden⟩ := hyZV_priv q
        have hlin := revRoot_linear_eq hMA 11
          (fun r' : Fin 15 ↦ X24 (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r'))) (zVLag q) hden
        rw [← hlam] at hlin
        linear_combination -hlin
      rw [hlag]
      have hF (q3 : Fin 3) :
          emb13To24 (evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
            (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (⟨q3.1 + 5, by omega⟩ : Fin 13))) =
            evalF4 RF SF (X24 11) (X24 0) (X24 1) (X24 ⟨q3.1 + 5, by omega⟩) := by
        have hc (P : MvPolynomial (Fin 4) K) :
            emb13To24 (aeval ![Xfrac (K := K) (11 : Fin 13), Xfrac (K := K) (0 : Fin 13),
              Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (⟨q3.1 + 5, by omega⟩ : Fin 13)] P) =
              aeval ![X24 11, X24 0, X24 1, X24 ⟨q3.1 + 5, by omega⟩] P := by
          rw [← AlgHom.comp_apply, comp_aeval]
          congr 2; funext i; fin_cases i <;> simp [Xfrac, hX13]
        rw [evalF4, map_div₀, hc RF, hc SF, evalF4]
      have hrc : r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
      rcases hrc with rfl | rfl | rfl | rfl
      · simp [q, zVLag, zVLagDef, paramVCoord, X24, Xfrac, hX13]
      · have hF0 := hF 0
        change emb13To24 (evalF4 RF SF (Xfrac 11) (Xfrac 0) (Xfrac 1) (Xfrac 5)) =
          evalF4 RF SF (X24 11) (X24 0) (X24 1) (X24 5) at hF0
        simp [q, zVLag, zVLagDef, paramVCoord, hF0, X24]
      · have hF1 := hF 1
        change emb13To24 (evalF4 RF SF (Xfrac 11) (Xfrac 0) (Xfrac 1) (Xfrac 6)) =
          evalF4 RF SF (X24 11) (X24 0) (X24 1) (X24 6) at hF1
        simp [q, zVLag, zVLagDef, paramVCoord, hF1, X24]
      · have hF2 := hF 2
        change emb13To24 (evalF4 RF SF (Xfrac 11) (Xfrac 0) (Xfrac 1) (Xfrac 7)) =
          evalF4 RF SF (X24 11) (X24 0) (X24 1) (X24 7) at hF2
        simp [q, zVLag, zVLagDef, paramVCoord, hF2, X24]
  have hvan0_zv :
      aeval (upperFaceCoord (K := K) Q yZV 0) (n01A15 Q) = 0 ∧
      aeval (upperFaceCoord (K := K) Q yZV 0) (n01B15 Q) = 0 := by
    have hcomp : aeval (upperFaceCoord (K := K) Q yZV 0) = emb13To24.comp (paramV RF SF) := by
      apply MvPolynomial.algHom_ext; intro r; simp [paramV, hpsi0_zv_eq]
    rw [hcomp, AlgHom.comp_apply, AlgHom.comp_apply]
    exact ⟨by rw [show paramV RF SF (n01A15 Q) = 0 from hAV, map_zero],
           by rw [show paramV RF SF (n01B15 Q) = 0 from hBV, map_zero]⟩
  have hface0_zv := face0_param_vanish hMA hI hΔ hα hA hg0 hfacA hfacB ptZV yL_pt hyL_pt_spec hvan0_zv
  have hyZV_eq : yZV = zVCoord Q RF SF := by
    funext c
    by_cases hc : (f0PartIdx c).1 < 22
    · rw [hyZV_free c hc]; simp [zVCoord, hc, X24]
    · let q : Fin 4 := ⟨(f0PartIdx c).1 - 22, by omega⟩
      have hc_eq : c = f0Private q := f0Part_ge22_eq_private c hc
      rw [hc_eq, (hyZV_priv q).1]
      have hnot : ¬ (f0PartIdx (f0Private q)).1 < 22 := f0Part_private_not_lt q
      have hq_eq : (⟨(f0PartIdx (f0Private q)).1 - 22, by omega⟩ : Fin 4) = q := f0Part_private_sub q
      simp only [zVCoord, hnot, ↓reduceDIte, hq_eq, zVLag, X24]
  refine ⟨fun q hz ↦ hptZV_SF q (by rw [hz, map_zero]), fun q ↦ (hyZV_priv q).2, fun q ↦ ?_,
    by rw [← hyZV_eq]; exact (hface0_zv.2.2.2 1).1,
    by rw [← hyZV_eq]; exact (hface0_zv.2.2.2 1).2⟩
  rw [← hyZV_eq, hpsi0_zv_eq]
  have hX13 (j : Fin 13) : emb13To24 (Xfrac (K := K) j) = Xfrac (K := K) ⟨j.1, by omega⟩ := by
    rw [Xfrac, liftAlgHomOfAlgIndep_algebraMap, aeval_X]
  fin_cases q
  · simp [paramVCoord, zVLagDef, hX13]
  · simp only [paramVCoord, zVLagDef, evalF4, show ¬ (1 + 11 < 11) by omega,
      show 1 + 11 ≠ 11 by omega, show 1 + 11 = 12 by rfl, ↓reduceDIte, ↓reduceIte, one_ne_zero]
    rw [map_div₀]; congr 1 <;>
      (rw [← AlgHom.comp_apply, comp_aeval]; congr 2; funext i; fin_cases i <;> simp [hX13])
  · simp only [paramVCoord, zVLagDef, evalF4, show ¬ (2 + 11 < 11) by omega,
      show 2 + 11 ≠ 11 by omega, show 2 + 11 ≠ 12 by omega, show 2 + 11 = 13 by rfl,
      ↓reduceDIte, ↓reduceIte, OfNat.ofNat_ne_zero]
    rw [map_div₀]; congr 1 <;>
      (rw [← AlgHom.comp_apply, comp_aeval]; congr 2; funext i; fin_cases i <;> simp [hX13])
  · simp only [paramVCoord, zVLagDef, evalF4,
      show ¬ (3 + 11 < 11) by omega, show 3 + 11 ≠ 11 by omega, show 3 + 11 ≠ 12 by omega,
      show 3 + 11 ≠ 13 by omega, ↓reduceDIte, ↓reduceIte, OfNat.ofNat_ne_zero]
    rw [map_div₀]; congr 1 <;>
      (rw [← AlgHom.comp_apply, comp_aeval]; congr 2; funext i; fin_cases i <;> simp [hX13])

/-- Step 2b of Case (i): specializing `Z_V` to `Δ₀₁` proves `ker(Ψ₁|Z_V) = ker(paramV)`. -/
private theorem caseI_ZV_ker_eq [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {RF SF : MvPolynomial (Fin 4) K}
    (hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q)
    (hSF_eval : eval x SF ≠ 0)
    (hpV_eq_delta : RingHom.ker (paramV RF SF).toRingHom = RingHom.ker (psi01Delta Q 0).toRingHom)
    (hpV_ht : (RingHom.ker (paramV RF SF).toRingHom).height = 2)
    (hA1_zv : aeval (upperFaceCoord (K := K) Q (zVCoord Q RF SF) 1) (n01A15 Q) = 0)
    (hB1_zv : aeval (upperFaceCoord (K := K) Q (zVCoord Q RF SF) 1) (n01B15 Q) = 0) :
    RingHom.ker (aeval (upperFaceCoord (K := K) Q (zVCoord Q RF SF) 1)).toRingHom =
      RingHom.ker (paramV RF SF).toRingHom := by
  have ht : top4V ∈ Q.vars := by rw [mem_vars_iff_degreeOf_ne_zero, hFull top4V]; exact one_ne_zero
  let pV : Ideal (MvPolynomial (Fin 15) K) := RingHom.ker (paramV RF SF).toRingHom
  have : pV.IsPrime := RingHom.ker_isPrime _
  let yZV := zVCoord Q RF SF
  let X24 : Fin 24 → FractionRing (MvPolynomial (Fin 24) K) := Xfrac (K := K)
  let zVLag := zVLagDef RF SF
  let psi1ZV : MvPolynomial (Fin 15) K →ₐ[K] FractionRing (MvPolynomial (Fin 24) K) :=
    aeval (upperFaceCoord (K := K) Q yZV 1)
  have hyZV_free : ∀ c : Fin 26, (f0PartIdx c).1 < 22 → yZV c = X24 (zVFreeIdx c) := by
    intro c hc; simp [yZV, zVCoord, hc, X24]
  have hyZV_priv_eq (q : Fin 4) :
      yZV (f0Private q) =
        aeval (update (fun r : Fin 15 ↦ X24 (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r))) 11 (zVLag q)) (revRootNum Q 11) /
        aeval (update (fun r : Fin 15 ↦ X24 (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r))) 11 (zVLag q)) (revRootDen Q 11) := by
    have hnot : ¬ (f0PartIdx (f0Private q)).1 < 22 := f0Part_private_not_lt q
    have hq_eq : (⟨(f0PartIdx (f0Private q)).1 - 22, by omega⟩ : Fin 4) = q := f0Part_private_sub q
    simp [yZV, zVCoord, hnot, hq_eq, zVLag, X24]
  -- 2b. Specialize `Z_V` to `Δ₀₁` via `specΔ : K[24] →ₐ[K] Delta01Frac K` to prove `ker(psi1ZV) = pV`!
  let uΔ24 : Fin 24 → Delta01Frac K := fun j ↦
    if hj : j.1 < 11 then algebraMap (Delta01Ring K) (Delta01Frac K) (X (upperDelta01Direct 0 ⟨j.1, hj⟩))
    else if j.1 = 11 then algebraMap (Delta01Ring K) (Delta01Frac K) (X 0)
    else if j.1 = 12 then delta01Lag Q 1
    else algebraMap (Delta01Ring K) (Delta01Frac K) (X (delta01Index (f0Fibre ⟨j.1 - 13, by omega⟩)))
  let specΔ : MvPolynomial (Fin 24) K →ₐ[K] Delta01Frac K := aeval uΔ24
  have huΔ_free : ∀ c : Fin 26, (f0PartIdx c).1 < 22 →
      uΔ24 (zVFreeIdx c) = algebraMap (Delta01Ring K) (Delta01Frac K) (X (delta01Index c)) := by
    intro c hc
    rcases f0Part_lt22_delta01_cases c hc with ⟨r, rfl, hz, hd⟩ | ⟨r, rfl, hz⟩
    · rw [hz]; simp [uΔ24, r.isLt, hd]
    · rw [hz]; simp [uΔ24, show ¬ (r.1 + 13 < 11) by omega, show r.1 + 13 ≠ 11 by omega,
        show r.1 + 13 ≠ 12 by omega]
  have hspecΔ_SF (q : Fin 3) : specΔ (rename ![11, 0, 1, ⟨q.1 + 5, by omega⟩] SF) ≠ 0 := by
    rw [show specΔ = aeval uΔ24 from rfl, aeval_rename]
    fin_cases q
    · have h2 := (delta01Lag_eq_evalF4 hMA hA hcross hSF_eval 2 (Or.inl rfl)).2
      convert h2 using 3; funext i; fin_cases i <;> simp [uΔ24] <;> rfl
    · have h3 := (delta01Lag_eq_evalF4 hMA hA hcross hSF_eval 3 (Or.inr (Or.inl rfl))).2
      convert h3 using 3; funext i; fin_cases i <;> simp [uΔ24] <;> rfl
    · have h4 := (delta01Lag_eq_evalF4 hMA hA hcross hSF_eval 4 (Or.inr (Or.inr rfl))).2
      convert h4 using 3; funext i; fin_cases i <;> simp [uΔ24] <;> rfl
  let zL_Δ : Fin 4 → LocalHom specΔ := fun q ↦
    if hq : q.1 = 0 then algebraMap (MvPolynomial (Fin 24) K) (LocalHom specΔ) (X 12)
    else mkLocal specΔ (rename ![11, 0, 1, ⟨(⟨q.1 - 1, by omega⟩ : Fin 3).1 + 5, by omega⟩] RF)
           (rename ![11, 0, 1, ⟨(⟨q.1 - 1, by omega⟩ : Fin 3).1 + 5, by omega⟩] SF)
           (hspecΔ_SF ⟨q.1 - 1, by omega⟩)
  have hzL_Δ_spec (q : Fin 4) : specHom specΔ (zL_Δ q) = delta01Lag Q ((0 : Fin 5).succAbove q) := by
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
    · rw [show (0 : Fin 5).succAbove 0 = 1 by decide]
      simp [zL_Δ, specΔ, uΔ24]
    · rw [show (0 : Fin 5).succAbove 1 = 2 by decide]
      simp only [zL_Δ, Fin.val_one, one_ne_zero, ↓reduceDIte, specHom_mkLocal]
      rw [(delta01Lag_eq_evalF4 hMA hA hcross hSF_eval 2 (Or.inl rfl)).1, evalF4]
      simp only [specΔ, aeval_rename]
      congr 1 <;> (congr 2; funext i; fin_cases i <;> simp [uΔ24] <;> rfl)
    · rw [show (0 : Fin 5).succAbove 2 = 3 by decide]
      simp only [zL_Δ, Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceDIte, specHom_mkLocal]
      rw [(delta01Lag_eq_evalF4 hMA hA hcross hSF_eval 3 (Or.inr (Or.inl rfl))).1, evalF4]
      simp only [specΔ, aeval_rename]
      congr 1 <;> (congr 2; funext i; fin_cases i <;> simp [uΔ24] <;> rfl)
    · rw [show (0 : Fin 5).succAbove 3 = 4 by decide]
      simp only [zL_Δ, show (3 : Fin 4).1 = 3 from rfl, OfNat.ofNat_ne_zero, ↓reduceDIte, specHom_mkLocal]
      rw [(delta01Lag_eq_evalF4 hMA hA hcross hSF_eval 4 (Or.inr (Or.inr rfl))).1, evalF4]
      simp only [specΔ, aeval_rename]
      congr 1 <;> (congr 2; funext i; fin_cases i <;> simp [uΔ24] <;> rfl)
  have hzL_Δ_toFrac (q : Fin 4) : toFracHom specΔ (zL_Δ q) = zVLag q := by
    by_cases hq : q.1 = 0
    · simp only [zL_Δ, hq, ↓reduceDIte, toFracHom_algebraMap, zVLag, zVLagDef, Xfrac]
    · simp only [zL_Δ, hq, ↓reduceDIte, toFracHom_mkLocal, zVLag, zVLagDef, evalF4]
      have hidx : (⟨(⟨q.1 - 1, by omega⟩ : Fin 3).1 + 5, by omega⟩ : Fin 24) = ⟨q.1 + 4, by omega⟩ := by
        ext; simp; omega
      rw [hidx, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
      congr 1 <;> (congr 2; funext i; fin_cases i <;> rfl)
  -- Check `specΔ` avoids `revRootDen Q 11` on `Δ₀₁` by evaluating `Delta01Ring` at `ptΔ` (`baseInit x`)!
  let ptΔ : Fin 19 → K := fun j ↦ baseInit26 x (delta01Rep j)
  let σΔ : Delta01Ring K →ₐ[K] K := aeval (R := K) ptΔ
  have hptΔ_idx : ∀ c : Fin 26, ptΔ (delta01Index c) = baseInit26 x c := by
    intro c
    simp only [ptΔ, baseInit26_eq_wt]
    have hwt := weight_delta01Rep_index c
    congr 1; exact Fin.ext hwt
  have hdelta01_den_ne (q : Fin 4) :
      aeval (update (fun r : Fin 15 ↦ algebraMap (Delta01Ring K) (Delta01Frac K)
        (X (lowDelta01Col ((0 : Fin 5).succAbove q) r))) 11
        (delta01Lag Q ((0 : Fin 5).succAbove q))) (revRootDen Q 11) ≠ 0 := by
    let m := (0 : Fin 5).succAbove q
    have hAm_pt : σΔ (delta01InitHom (lowerA4 (polyFn Q) m)) ≠ 0 := by
      have hev : σΔ (delta01InitHom (lowerA4 (polyFn Q) m)) = eval (baseInit x) (lowerA4 (polyFn Q) m) := by
        rw [eval_baseInit_eq_initPull]
        change (σΔ.comp delta01InitHom) _ = _
        congr 1; apply MvPolynomial.algHom_ext; intro M
        simp [σΔ, delta01InitHom, initPull, hptΔ_idx]
      rw [hev, eval_baseInit_lowerA4 hMA x m]; exact hA
    let lagL : LocalHom σΔ :=
      mkLocal σΔ (-delta01InitHom (lowerB4 (polyFn Q) m))
        (delta01InitHom (lowerA4 (polyFn Q) m)) hAm_pt
    let uL : Fin 15 → LocalHom σΔ :=
      update (fun r : Fin 15 ↦ algebraMap (Delta01Ring K) (LocalHom σΔ)
        (X (lowDelta01Col m r))) 11 lagL
    have htoFrac : toFracHom σΔ (aeval uL (revRootDen Q 11)) =
        aeval (update (fun r : Fin 15 ↦ algebraMap (Delta01Ring K) (Delta01Frac K)
          (X (lowDelta01Col m r))) 11 (delta01Lag Q m)) (revRootDen Q 11) := by
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2; funext r
      by_cases hr : r = 11
      · subst hr; simp [uL, lagL, toFracHom_mkLocal, delta01Lag]
      · simp [uL, hr, toFracHom, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    rw [← htoFrac]
    apply toFracHom_ne_zero_of_specHom_ne_zero
    rw [← AlgHom.comp_apply, comp_aeval]
    have hspec_lag : specHom σΔ lagL = x4Val Q x := by
      simp only [lagL, specHom_mkLocal, map_neg]
      have hevA : σΔ (delta01InitHom (lowerA4 (polyFn Q) m)) = eval x (allDegA Q) := by
        rw [← eval_baseInit_lowerA4 hMA x m, eval_baseInit_eq_initPull]
        change (σΔ.comp delta01InitHom) _ = _
        congr 1; apply MvPolynomial.algHom_ext; intro M; simp [σΔ, delta01InitHom, initPull, hptΔ_idx]
      have hevB : σΔ (delta01InitHom (lowerB4 (polyFn Q) m)) = eval x (allDegB Q) := by
        rw [← eval_baseInit_lowerB4 hMA x m, eval_baseInit_eq_initPull]
        change (σΔ.comp delta01InitHom) _ = _
        congr 1; apply MvPolynomial.algHom_ext; intro M; simp [σΔ, delta01InitHom, initPull, hptΔ_idx]
      rw [hevA, hevB]
      have hroot := eval_splitProfX_eq_zero hMA hΔ hα
      have hexp := congrArg (eval (splitProfX Q x)) (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V))
      rw [hroot, map_add, map_mul, eval_X, show splitProfX Q x top4V = x4Val Q x by rw [splitProfX_eq_weightFin5]; rfl] at hexp
      have h1' : eval (splitProfX Q x) (pderiv top4V Q) = eval x (allDegA Q) := by
        have hnt : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
        have he := eval_eq_of_deg0' hnt
          (f := splitProfX Q x) (g := topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) fun v hv ↦ by
            obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
            rw [splitProfX_eq_weightFin5]; unfold topProfile; fin_cases r <;> rfl
        have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
        rw [he, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, hx]
      have h2' : eval (splitProfX Q x) (killVarBT top4V Q) = eval x (allDegB Q) := by
        have hnt : (killVarBT top4V Q).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V Q
        have he := eval_eq_of_deg0' hnt
          (f := splitProfX Q x) (g := topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) fun v hv ↦ by
            obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
            rw [splitProfX_eq_weightFin5]; unfold topProfile; fin_cases r <;> rfl
        have hq0 : eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (killVarBT top4V Q) =
            eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) Q := by
          have h := congrArg (eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0))
            (eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V))
          rw [map_add, map_mul, eval_X, show topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 top4V = 0 by rfl,
            zero_mul, add_zero] at h
          exact h.symm
        have hx : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
        rw [he, hq0, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).2, hx]
      apply div_eq_of_eq_mul hA
      linear_combination hexp + x4Val Q x * h1' + h2'
    have hlow_idx : ∀ (m' : Fin 5) (r' : Fin 15), lowDelta01Col m' r' = delta01Index (low26Col m' r') := by decide
    have hvec : (fun r ↦ specHom σΔ (uL r)) =
        update (fun r : Fin 15 ↦ baseInit26 x (low26Col m r)) 11 (x4Val Q x) := by
      funext r
      by_cases hr : r = 11
      · subst hr; simp [uL, hspec_lag]
      · simp only [uL, update_of_ne hr, specHom_algebraMap, σΔ, aeval_X, hlow_idx, hptΔ_idx]
    change aeval (fun r ↦ specHom σΔ (uL r)) (revRootDen Q 11) ≠ 0
    rw [hvec]
    change eval _ (revRootDen Q 11) ≠ 0
    rw [eval_revRootDen11_layered hMA hA m]
    exact mul_ne_zero (neg_ne_zero.mpr hA) hg0
  have hspecΔ_den (q : Fin 4) :
      specHom specΔ (aeval (update (fun r : Fin 15 ↦
        algebraMap (MvPolynomial (Fin 24) K) (LocalHom specΔ)
          (X (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL_Δ q))
        (revRootDen Q 11)) ≠ 0 := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have hlow_idx : ∀ (m' : Fin 5) (r' : Fin 15), lowDelta01Col m' r' = delta01Index (low26Col m' r') := by decide
    have hvec : (fun r ↦ specHom specΔ (update (fun r : Fin 15 ↦
          algebraMap (MvPolynomial (Fin 24) K) (LocalHom specΔ)
            (X (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL_Δ q) r)) =
        update (fun r : Fin 15 ↦ algebraMap (Delta01Ring K) (Delta01Frac K)
          (X (lowDelta01Col ((0 : Fin 5).succAbove q) r))) 11
          (delta01Lag Q ((0 : Fin 5).succAbove q)) := by
      funext r
      by_cases hr : r = 11
      · subst hr; simp [hzL_Δ_spec]
      · simp only [update_of_ne hr, specHom_algebraMap, specΔ, aeval_X]
        rw [huΔ_free _ (zV_low_nonpriv q r hr), ← hlow_idx]
    change aeval (fun r ↦ specHom specΔ _) (revRootDen Q 11) ≠ 0
    rw [hvec]
    exact hdelta01_den_ne q
  let yL_Δ : Fin 26 → LocalHom specΔ := buildZVLocal Q specΔ zL_Δ hspecΔ_den
  have hyL_Δ_toFrac : ∀ c : Fin 26, toFracHom specΔ (yL_Δ c) = yZV c := by
    intro c
    by_cases hc : (f0PartIdx c).1 < 22
    · rw [hyZV_free c hc]
      simp [yL_Δ, buildZVLocal, hc, toFracHom, IsLocalization.liftAlgHom_apply,
        IsLocalization.lift_eq, X24, Xfrac]
    · let q : Fin 4 := ⟨(f0PartIdx c).1 - 22, by omega⟩
      have hc_eq : c = f0Private q := f0Part_ge22_eq_private c hc
      rw [hc_eq, hyZV_priv_eq q]
      have hnot : ¬ (f0PartIdx (f0Private q)).1 < 22 := f0Part_private_not_lt q
      have hq_eq : (⟨(f0PartIdx (f0Private q)).1 - 22, by omega⟩ : Fin 4) = q := f0Part_private_sub q
      simp only [yL_Δ, buildZVLocal, hnot, ↓reduceDIte, hq_eq, toFracHom_divLocal]
      have hu (P : MvPolynomial (Fin 15) K) :
          toFracHom specΔ (aeval (update (fun r : Fin 15 ↦
            algebraMap (MvPolynomial (Fin 24) K) (LocalHom specΔ)
              (X (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r)))) 11 (zL_Δ q)) P) =
            aeval (update (fun r : Fin 15 ↦
              X24 (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r))) 11 (zVLag q)) P := by
        rw [← AlgHom.comp_apply, comp_aeval]
        congr 2; funext r
        by_cases hr : r = 11
        · subst hr; simp [hzL_Δ_toFrac]
        · simp [hr, toFracHom_algebraMap, X24, Xfrac]
      rw [hu, hu]
  have hyL_Δ_spec : ∀ c : Fin 26,
      specHom specΔ (yL_Δ c) = algebraMap (Delta01Ring K) (Delta01Frac K) (X (delta01Index c)) := by
    intro c
    by_cases hc : (f0PartIdx c).1 < 22
    · simp only [yL_Δ, buildZVLocal, hc, ↓reduceDIte, specHom_algebraMap]
      dsimp only [specΔ]; rw [aeval_X]; exact huΔ_free c hc
    · let q : Fin 4 := ⟨(f0PartIdx c).1 - 22, by omega⟩
      let m := (0 : Fin 5).succAbove q
      have hc_eq : c = low26Col m 11 := f0Part_ge22_eq_low11 c hc
      have hlow_idx : ∀ (m' : Fin 5) (r' : Fin 15), lowDelta01Col m' r' = delta01Index (low26Col m' r') := by decide
      simp only [yL_Δ, buildZVLocal, hc, ↓reduceDIte, specHom_divLocal]
      have harg (P : MvPolynomial (Fin 15) K) :
          specHom specΔ (aeval (update (fun r : Fin 15 ↦
            algebraMap (MvPolynomial (Fin 24) K) (LocalHom specΔ)
              (X (zVFreeIdx (low26Col m r)))) 11 (zL_Δ q)) P) =
            aeval (update (fun r : Fin 15 ↦ algebraMap (Delta01Ring K) (Delta01Frac K)
              (X (lowDelta01Col m r))) 11 (delta01Lag Q m)) P := by
        rw [← AlgHom.comp_apply, comp_aeval]
        congr 2; funext r
        by_cases hr : r = 11
        · subst hr; simp [m, hzL_Δ_spec]
        · simp only [update_of_ne hr, specHom_algebraMap]
          dsimp only [specΔ]; rw [aeval_X, huΔ_free _ (zV_low_nonpriv q r hr), ← hlow_idx]
      rw [harg (revRootNum Q 11), harg (revRootDen Q 11), hc_eq, ← hlow_idx m 11]
      symm
      refine revRoot_unique_eq hMA 11
        (fun r : Fin 15 ↦ algebraMap (Delta01Ring K) (Delta01Frac K) (X (lowDelta01Col m r)))
        (delta01Lag Q m) (algebraMap (Delta01Ring K) (Delta01Frac K) (X (lowDelta01Col m 11)))
        (hdelta01_den_ne q) ?_
      rw [update_eq_self]
      have hren (P : MvPolynomial (Fin 15) K) :
          aeval (fun r : Fin 15 ↦ algebraMap (Delta01Ring K) (Delta01Frac K) (X (lowDelta01Col m r))) P =
            algebraMap (Delta01Ring K) (Delta01Frac K) (rename (lowDelta01Col m) P) := by
        change aeval _ P = ((IsScalarTower.toAlgHom K (Delta01Ring K) (Delta01Frac K)).comp (rename _)) P
        rw [comp_rename_eq_aeval]; rfl
      rw [hren (n01A15 Q), hren (n01B15 Q), ← delta01InitHom_lowerA4 hMA m,
        ← delta01InitHom_lowerB4 hMA m, delta01Lag]
      have hAm0 : algebraMap (Delta01Ring K) (Delta01Frac K)
          (delta01InitHom (lowerA4 (polyFn Q) m)) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero (delta01InitHom_lowerA4_ne_zero hMA hA m))
      rw [mul_div_cancel₀ _ hAm0, map_neg, neg_add_cancel]
  -- Lift `upperFaceCoord Q yZV 1` into `LocalHom specΔ` and specialize to `psi01Delta Q 0`!
  have hspecΔ_lowA (m : Fin 5) :
      specHom specΔ (initPull (K := K) yL_Δ (lowerA4 (polyFn Q) m)) ≠ 0 := by
    have heq : specHom specΔ (initPull (K := K) yL_Δ (lowerA4 (polyFn Q) m)) =
        algebraMap (Delta01Ring K) (Delta01Frac K) (delta01InitHom (lowerA4 (polyFn Q) m)) := by
      change ((specHom specΔ).comp (initPull (K := K) yL_Δ)) _ =
        ((IsScalarTower.toAlgHom K (Delta01Ring K) (Delta01Frac K)).comp delta01InitHom) _
      congr 1; apply MvPolynomial.algHom_ext; intro M
      simp [initPull, delta01InitHom, hyL_Δ_spec]
    rw [heq]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (delta01InitHom_lowerA4_ne_zero hMA hA m))
  let psi1L_Δ : MvPolynomial (Fin 15) K →ₐ[K] LocalHom specΔ :=
    aeval fun r : Fin 15 ↦
      if hr : r.1 < 11 then yL_Δ (upper26Direct 1 ⟨r.1, hr⟩)
      else
        let m := (1 : Fin 5).succAbove ⟨r.1 - 11, by omega⟩
        divLocal specΔ (-initPull (K := K) yL_Δ (lowerB4 (polyFn Q) m))
          (initPull (K := K) yL_Δ (lowerA4 (polyFn Q) m)) (hspecΔ_lowA m)
  have hpsi1L_toFrac : (toFracHom specΔ).comp psi1L_Δ = psi1ZV := by
    apply MvPolynomial.algHom_ext; intro r
    simp only [AlgHom.comp_apply, psi1L_Δ, psi1ZV, aeval_X, upperFaceCoord]
    by_cases hr : r.1 < 11
    · simp [hr, hyL_Δ_toFrac]
    · simp only [hr, ↓reduceDIte, toFracHom_divLocal, map_neg]
      have hpull (P : InitRing K) :
          toFracHom specΔ (initPull (K := K) yL_Δ P) = initPull (K := K) yZV P := by
        change ((toFracHom specΔ).comp (initPull (K := K) yL_Δ)) P = _
        congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, hyL_Δ_toFrac]
      rw [hpull, hpull]
  have hpsi1L_spec : (specHom specΔ).comp psi1L_Δ = psi01Delta Q 0 := by
    apply MvPolynomial.algHom_ext; intro r
    simp only [AlgHom.comp_apply, psi1L_Δ, psi01Delta, aeval_X, psi01DeltaCoord]
    by_cases hr : r.1 < 11
    · simp only [hr, ↓reduceDIte, hyL_Δ_spec]
      congr 2
      have h : ∀ r' : Fin 11, delta01Index (upper26Direct 1 r') = upperDelta01Direct 0 r' := by decide
      exact h ⟨r.1, hr⟩
    · simp only [hr, ↓reduceDIte, specHom_divLocal, map_neg]
      have hpull (P : InitRing K) :
          specHom specΔ (initPull (K := K) yL_Δ P) =
            algebraMap (Delta01Ring K) (Delta01Frac K) (delta01InitHom P) := by
        change ((specHom specΔ).comp (initPull (K := K) yL_Δ)) P =
          ((IsScalarTower.toAlgHom K (Delta01Ring K) (Delta01Frac K)).comp delta01InitHom) P
        congr 1; apply MvPolynomial.algHom_ext; intro M; simp [initPull, delta01InitHom, hyL_Δ_spec]
      rw [hpull, hpull]
      have hq : r.1 - 11 < 4 := by omega
      have hlag : delta01Lag Q ((1 : Fin 5).succAbove ⟨r.1 - 11, hq⟩) =
          delta01Lag Q ((0 : Fin 5).succAbove ⟨r.1 - 11, hq⟩) := by
        have hq' : (⟨r.1 - 11, hq⟩ : Fin 4) = 0 ∨ (⟨r.1 - 11, hq⟩ : Fin 4) = 1 ∨
            (⟨r.1 - 11, hq⟩ : Fin 4) = 2 ∨ (⟨r.1 - 11, hq⟩ : Fin 4) = 3 := by omega
        rcases hq' with he | he | he | he <;> rw [he]
        · rw [show (1 : Fin 5).succAbove 0 = 0 by decide, show (0 : Fin 5).succAbove 0 = 1 by decide]
          rw [delta01Lag_eq_rename_full hMA 0, delta01Lag_eq_rename_full hMA 1]
          have h01 : lowDelta01Col 0 = lowDelta01Col 1 := by funext s; revert s; decide
          rw [h01]
        · exact congrArg (delta01Lag Q) (by decide)
        · exact congrArg (delta01Lag Q) (by decide)
        · exact congrArg (delta01Lag Q) (by decide)
      have hneg_alg (p : Delta01Ring K) :
          algebraMap (Delta01Ring K) (Delta01Frac K) (-p) =
            -algebraMap (Delta01Ring K) (Delta01Frac K) p := map_neg _ p
      rw [← hlag, delta01Lag, hneg_alg]
  have hker_eq : RingHom.ker psi1ZV.toRingHom = pV := by
    have hle : RingHom.ker psi1ZV.toRingHom ≤ pV := by
      rw [show pV = RingHom.ker (paramV RF SF).toRingHom from rfl, hpV_eq_delta,
        ← hpsi1L_toFrac, ← hpsi1L_spec]
      exact ker_le_of_specHom specΔ psi1L_Δ
    have : (RingHom.ker psi1ZV.toRingHom).IsPrime := RingHom.ker_isPrime _
    exact same_prime_of_coprime_of_height_two (n01A15_ne_zero hMA ht)
      (isRelPrime_n01A15_n01B15 hMA hI ht) pV (RingHom.ker psi1ZV.toRingHom)
      hpV_ht hle hA1_zv hB1_zv
  exact hker_eq

/-- **Theorem N01, Case (i):** under `VAN(01)` and a layered point `x` with `A(x) ≠ 0` and `g₀ ≠ 0`,
if `F_b ≠ 0` (`fracDeriv 0 (RF / SF) ≠ 0`), we obtain a contradiction! -/
theorem false_of_van01_Fb_ne_zero [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hvan : deltaMap 0 N = 0 ∧ deltaMap 0 D = 0)
    {RF SF : MvPolynomial (Fin 4) K} (hSF0 : SF ≠ 0)
    (hcross : (-sigma01B Q) * rename sigma4To11 SF = rename sigma4To11 RF * sigma01A Q)
    (hSF_eval : eval x SF ≠ 0)
    (hFl0 : fracDeriv 3
      (algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) RF /
       algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF) ≠ 0)
    (hFb : fracDeriv 0
      (algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) RF /
       algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF) ≠ 0) :
    False := by
  obtain ⟨hpV_eq_delta, hAV, hBV, hpV_ht⟩ :=
    caseI_paramV_ker_height hMA hI hFull hA hfacA hfacB hvan hSF0 hcross hSF_eval hFb
  obtain ⟨hSF24_ne, hden24_ne, hpsi0_lag, hA1_zv, hB1_zv⟩ :=
    caseI_ZV_vanish hMA hI hΔ hα hA hg0 hfacA hfacB hcross hSF_eval hAV hBV
  have hker_eq :=
    caseI_ZV_ker_eq hMA hI hFull hΔ hα hA hg0 hcross hSF_eval hpV_eq_delta hpV_ht hA1_zv hB1_zv
  let yZV := zVCoord Q RF SF
  let X24 : Fin 24 → FractionRing (MvPolynomial (Fin 24) K) := Xfrac (K := K)
  let zVLag := zVLagDef RF SF
  let psi1ZV : MvPolynomial (Fin 15) K →ₐ[K] FractionRing (MvPolynomial (Fin 24) K) :=
    aeval (upperFaceCoord (K := K) Q yZV 1)
  have hyZV_free : ∀ c : Fin 26, (f0PartIdx c).1 < 22 → yZV c = X24 (zVFreeIdx c) := by
    intro c hc; simp [yZV, zVCoord, hc, X24]
  have hyZV_priv (q : Fin 4) :
      let uq : Fin 15 → FractionRing (MvPolynomial (Fin 24) K) :=
        update (fun r : Fin 15 ↦ X24 (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q) r))) 11 (zVLag q)
      yZV (f0Private q) = aeval uq (revRootNum Q 11) / aeval uq (revRootDen Q 11) ∧
      aeval uq (revRootDen Q 11) ≠ 0 := by
    refine ⟨?_, hden24_ne q⟩
    have hnot : ¬ (f0PartIdx (f0Private q)).1 < 22 := f0Part_private_not_lt q
    have hq_eq : (⟨(f0PartIdx (f0Private q)).1 - 22, by omega⟩ : Fin 4) = q := f0Part_private_sub q
    simp [yZV, zVCoord, hnot, hq_eq, zVLag, X24]
  -- ==========================================================================
  -- Step 3: Lift `paramV` into `AlgebraicClosure (K(24))`, apply F3, contradict `(F1)`
  -- ==========================================================================
  have halg_paramV : ∀ j : Fin 13,
      IsAlgebraic (IntermediateField.adjoin K (Set.range fun r : Fin 15 ↦ paramV RF SF (X r)))
        (algebraMap (MvPolynomial (Fin 13) K) (FractionRing (MvPolynomial (Fin 13) K)) (X j)) := by
    intro j
    let Hf := IntermediateField.adjoin K (Set.range fun r : Fin 15 ↦ paramV RF SF (X r))
    have hmem (r : Fin 15) : paramVCoord RF SF r ∈ Hf :=
      IntermediateField.subset_adjoin K _ ⟨r, by simp [paramV]⟩
    by_cases hj11 : j.1 < 11
    · have h1 : algebraMap (MvPolynomial (Fin 13) K) _ (X j) ∈ Hf := by
        have := hmem ⟨j.1, by omega⟩; simpa [paramVCoord, Xfrac, hj11] using this
      exact isAlgebraic_algebraMap (R := Hf) (⟨_, h1⟩ : Hf)
    · by_cases hj12 : j = 12
      · subst hj12
        have h1 : algebraMap (MvPolynomial (Fin 13) K) _ (X 12) ∈ Hf := by
          have := hmem 11; simpa [paramVCoord, Xfrac] using this
        exact isAlgebraic_algebraMap (R := Hf) (⟨_, h1⟩ : Hf)
      · have hj : j = 11 := by ext; omega
        subst hj
        let a4 : Fin 4 → FractionRing (MvPolynomial (Fin 13) K) :=
          ![Xfrac (K := K) (11 : Fin 13), Xfrac (K := K) (0 : Fin 13),
            Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (5 : Fin 13)]
        have hS_ne : aeval a4 SF ≠ 0 := by
          have hr : aeval a4 SF = algebraMap (MvPolynomial (Fin 13) K) _ (rename ![11, 0, 1, 5] SF) := by
            rw [algebraMap_rename_eq_aeval]; congr 2; funext i; fin_cases i <;> rfl
          rw [hr]
          have hinj : Function.Injective (![11, 0, 1, 5] : Fin 4 → Fin 13) := by decide
          exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
            (mem_nonZeroDivisors_of_ne_zero fun hz ↦ hSF0 (rename_injective _ hinj (hz.trans (map_zero _).symm)))
        have heq : aeval a4 RF = paramVCoord RF SF 12 * aeval a4 SF := by
          have h12 : paramVCoord RF SF 12 = aeval a4 RF / aeval a4 SF := by simp [paramVCoord, evalF4, a4]
          rw [h12, div_mul_cancel₀ _ hS_ne]
        have haH : ∀ i : Fin 4, i ≠ 0 → a4 i ∈ Hf := by
          intro i hi
          fin_cases i
          · exact (hi rfl).elim
          · have := hmem 0; simpa [paramVCoord, a4] using this
          · have := hmem 1; simpa [paramVCoord, a4] using this
          · have := hmem 5; simpa [paramVCoord, a4] using this
        have hindep : ∀ F : MvPolynomial {i : Fin 4 // i ≠ 0} K,
            aeval (fun v : {i : Fin 4 // i ≠ 0} ↦ a4 v.1) F = 0 → F = 0 := by
          intro F hF
          let ι : {i : Fin 4 // i ≠ 0} → Fin 13 := fun v ↦ (![11, 0, 1, 5] : Fin 4 → Fin 13) v.1
          have hι : Function.Injective ι := by decide
          have hr : aeval (fun v : {i : Fin 4 // i ≠ 0} ↦ a4 v.1) F =
              algebraMap (MvPolynomial (Fin 13) K) _ (rename ι F) := by
            change aeval _ F = ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 13) K) _).comp (rename ι)) F
            rw [comp_rename_eq_aeval]; congr 2; funext ⟨i, hi⟩; fin_cases i
            · exact (hi rfl).elim
            · rfl
            · rfl
            · rfl
          rw [hr] at hF
          exact rename_injective ι hι
            ((IsFractionRing.injective (MvPolynomial (Fin 13) K) _ (hF.trans (map_zero _).symm)).trans
              (map_zero _).symm)
        exact isAlgebraic_slot_of_rational_eq Hf RF SF hSF0 0 hFb a4 (paramVCoord RF SF 12)
          haH (hmem 12) heq hindep
  obtain ⟨ι, hι_comm⟩ := exists_algClosure_lift (paramV RF SF) psi1ZV hker_eq.symm halg_paramV
  let E := AlgebraicClosure (FractionRing (MvPolynomial (Fin 24) K))
  let emb24 : FractionRing (MvPolynomial (Fin 24) K) →ₐ[K] E :=
    IsScalarTower.toAlgHom K (FractionRing (MvPolynomial (Fin 24) K)) E
  let β' : E := ι (algebraMap (MvPolynomial (Fin 13) K) _ (X 11))
  -- Check lower-face embeddings `embLow q : K(15) →ₐ[K] K(24)` for `q = 1, 2, 3` (`m = 2, 3, 4`):
  have hlow_emb (q : Fin 3) :
      let q4 : Fin 4 := q.succ
      let uq : Fin 15 → FractionRing (MvPolynomial (Fin 24) K) :=
        update (fun r : Fin 15 ↦ X24 (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q4) r))) 11 (zVLag q4)
      (∀ F : MvPolynomial (Fin 15) K, aeval uq F = 0 → F = 0) ∧
      (∀ c : Fin 24, (∀ r : Fin 15, r ≠ 11 → zVFreeIdx (low26Col ((0 : Fin 5).succAbove q4) r) ≠ c) →
        c ≠ 11 → fracDeriv c (yZV (f0Private q4)) = 0) := by
    intro q4 uq
    have hindep : ∀ F : MvPolynomial (Fin 15) K, aeval uq F = 0 → F = 0 := by
      -- Permute `Fin 15` so row `14` is `r = 11` (`zVLag q4`), rows `0..13` are `r ≠ 11`:
      let perm : Fin 15 ≃ Fin 15 := Equiv.swap 11 14
      let cols15 : Fin 15 → Fin 24 := fun j ↦
        if hj : perm j = 11 then 11 else zVFreeIdx (low26Col ((0 : Fin 5).succAbove q4) (perm j))
      have hcols_inj : Function.Injective cols15 := by
        fin_cases q <;> decide
      have hdet : (Matrix.of fun i j : Fin 15 ↦ fracDeriv (cols15 j) (uq (perm i))).det ≠ 0 := by
        let J := Matrix.of fun i j : Fin 15 ↦ fracDeriv (cols15 j) (uq (perm i))
        have htri : J.BlockTriangular OrderDual.toDual := by
          intro i j hij
          have hlt : i < j := hij
          have hi14 : i ≠ 14 := by intro he; subst he; exact absurd hlt (not_lt.mpr (Fin.le_last j))
          have hpi : perm i ≠ 11 := by
            intro h11; apply hi14; exact perm.injective (h11.trans (by simp [perm]))
          have hrow : uq (perm i) = X24 (cols15 i) := by simp [uq, cols15, hpi]
          simp only [J, Matrix.of_apply, hrow, X24, Xfrac, fracDeriv_algebraMap, pderiv_X]
          rw [Pi.single_eq_of_ne (hcols_inj.ne (ne_of_lt hlt)), map_zero]
        rw [Matrix.det_of_isLowerTriangular J htri]
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        by_cases hi14 : i = 14
        · subst hi14
          have hp14 : perm 14 = 11 := by simp [perm]
          have hrow : uq (perm 14) = evalF4 RF SF (X24 11) (X24 0) (X24 1) (X24 ⟨q.1 + 5, by omega⟩) := by
            simp only [hp14, uq, update_self, zVLag, zVLagDef, q4, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
            have hq5 : (⟨q.1 + 1 + 4, by omega⟩ : Fin 24) = ⟨q.1 + 5, by omega⟩ := by ext; simp
            rw [hq5]
          have hcol : cols15 14 = 11 := by simp [cols15, hp14]
          simp only [J, Matrix.of_apply, hrow, hcol]
          exact fracDeriv_evalF4_slot0_ne_zero (by omega) RF SF hSF0 hFb ⟨q.1 + 5, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        · have hpi : perm i ≠ 11 := by
            intro h11; apply hi14; exact perm.injective (h11.trans (by simp [perm]))
          have hrow : uq (perm i) = X24 (cols15 i) := by simp [uq, cols15, hpi]
          simp [J, hrow, X24, Xfrac, fracDeriv_algebraMap, pderiv_X]
      intro F hF
      have hF' : aeval (uq ∘ perm) (rename perm.symm F) = 0 := by
        rw [aeval_rename]
        have hc : (uq ∘ perm) ∘ perm.symm = uq := by ext r; simp
        rw [hc]; exact hF
      have h0 := algIndep_of_jacobian_det_ne_zero (uq ∘ perm) cols15 hdet (rename perm.symm F) hF'
      exact rename_injective perm.symm perm.symm.injective (h0.trans (map_zero _).symm)
    refine ⟨hindep, fun c hc hc11 ↦ ?_⟩
    -- Every coordinate of `uq` has zero `fracDeriv c`!
    have huq_c (r : Fin 15) : fracDeriv c (uq r) = 0 := by
      by_cases hr : r = 11
      · subst hr
        have h01 : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ ⟨q.1 + 5, by omega⟩ := by
          have h0 : zVFreeIdx (low26Col ((0 : Fin 5).succAbove q4) 1) = 0 := by fin_cases q <;> decide
          have h1 : zVFreeIdx (low26Col ((0 : Fin 5).succAbove q4) 10) = 1 := by fin_cases q <;> decide
          have h5 : zVFreeIdx (low26Col ((0 : Fin 5).succAbove q4) 12) = ⟨q.1 + 5, by omega⟩ := by
            fin_cases q <;> decide
          exact ⟨by rw [← h0]; exact (hc 1 (by decide)).symm,
                 by rw [← h1]; exact (hc 10 (by decide)).symm,
                 by rw [← h5]; exact (hc 12 (by decide)).symm⟩
        have hSF_r : rename (![11, 0, 1, ⟨q.1 + 5, by omega⟩] : Fin 4 → Fin 24) SF ≠ 0 :=
          hSF24_ne q
        simp only [uq, update_self, zVLag, zVLagDef, q4, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        have hq5 : (⟨q.1 + 1 + 4, by omega⟩ : Fin 24) = ⟨q.1 + 5, by omega⟩ := by ext; simp
        rw [hq5]
        exact fracDeriv_evalF4_eq_zero_of_notMem RF SF ![11, 0, 1, ⟨q.1 + 5, by omega⟩] hSF_r c
          (fun i ↦ by fin_cases i <;> simp [hc11.symm, h01.1.symm, h01.2.1.symm, h01.2.2.symm])
      · simp only [uq, update_of_ne hr, X24, Xfrac, fracDeriv_algebraMap, pderiv_X]
        rw [Pi.single_eq_of_ne (hc r hr), map_zero]
    -- Hence `yZV (f0Private q4) = aeval uq (revRootNum Q 11) / aeval uq (revRootDen Q 11)` has `fracDeriv c = 0`!
    obtain ⟨hlam, hden⟩ := hyZV_priv q4
    change aeval uq (revRootDen Q 11) ≠ 0 at hden
    rw [hlam]
    have hpoly_c (P : MvPolynomial (Fin 15) K) : fracDeriv c (aeval uq P) = 0 := by
      rw [fracDeriv_aeval]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [huq_c r, mul_zero]
    have h1 := congrArg (fracDeriv c) (div_mul_cancel₀ (aeval uq (revRootNum Q 11)) hden)
    simp only [fracDeriv_mul, hpoly_c, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right hden
  -- Define the three coordinate sets `S_set q` (`q : Fin 3`, for faces `m = 2, 3, 4`):
  let Sset : Fin 3 → Set (Fin 24) := fun q ↦
    {11} ∪ Set.range (fun r : {r : Fin 15 // r ≠ 11} ↦ zVFreeIdx (low26Col ((0 : Fin 5).succAbove q.succ) r.1))
  -- Show `IsAlgebraic (coordinateField (Sset q)) β'` for each `q : Fin 3`!
  have hβ'_alg : ∀ q : Fin 3, IsAlgebraic (coordinateField (K := K) (Sset q)) β' := by
    intro q
    let q4 : Fin 4 := q.succ
    let uq : Fin 15 → FractionRing (MvPolynomial (Fin 24) K) :=
      update (fun r : Fin 15 ↦ X24 (zVFreeIdx (low26Col ((0 : Fin 5).succAbove q4) r))) 11 (zVLag q4)
    obtain ⟨huq_indep, hlam_kill⟩ := hlow_emb q
    let embLow := liftAlgHomOfAlgIndep uq huq_indep
    have hlam_eq : embLow (revRootFrac Q 11) = yZV (f0Private q4) := by
      rw [revRootFrac, map_div₀, liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap,
        (hyZV_priv q4).1]
    -- Slot `r = 5` (`w23` → `y34/y24/y23` = `23, 22, 21`) is exclusive to `uq 5`, giving `fracDeriv cq λ ≠ 0`!
    let cq : Fin 24 := zVFreeIdx (low26Col ((0 : Fin 5).succAbove q4) 5)
    have hcq_deriv : fracDeriv cq (yZV (f0Private q4)) ≠ 0 := by
      rw [← hlam_eq, fracDeriv_lift_eq_of_exclusive uq huq_indep 5 cq (by simp [uq, cq, X24, Xfrac])]
      · intro h0
        exact fracDeriv_revRootFrac_ne_zero hMA hI hFull 11 5
          (embLow.toRingHom.injective (h0.trans (map_zero _).symm))
      · intro r' hr'
        by_cases h11 : r' = 11
        · subst h11
          have hSF_r : rename (![11, 0, 1, ⟨q.1 + 5, by omega⟩] : Fin 4 → Fin 24) SF ≠ 0 :=
            hSF24_ne q
          simp only [uq, update_self, zVLag, zVLagDef, q4, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
          have hq5 : (⟨q.1 + 1 + 4, by omega⟩ : Fin 24) = ⟨q.1 + 5, by omega⟩ := by ext; simp
          rw [hq5]
          exact fracDeriv_evalF4_eq_zero_of_notMem RF SF ![11, 0, 1, ⟨q.1 + 5, by omega⟩] hSF_r cq
            (fun i ↦ by fin_cases q <;> fin_cases i <;> decide)
        · simp only [uq, update_of_ne h11, X24, Xfrac, fracDeriv_algebraMap, pderiv_X]
          have hne : zVFreeIdx (low26Col ((0 : Fin 5).succAbove q4) r') ≠ cq :=
            fun he ↦ hr' (congrArg Subtype.val (zV_low_inj q4 (show (fun r : {r : Fin 15 // r ≠ 11} ↦
              zVFreeIdx (low26Col ((0 : Fin 5).succAbove q4) r.1)) ⟨r', h11⟩ =
              (fun r : {r : Fin 15 // r ≠ 11} ↦
              zVFreeIdx (low26Col ((0 : Fin 5).succAbove q4) r.1)) ⟨5, by decide⟩ from he)))
          rw [Pi.single_eq_of_ne hne, map_zero]
    -- Hence `(X24 14, X24 1, yZV (f0Private q4))` is algebraically independent over `K`!
    have h3_indep : ∀ F : MvPolynomial (Fin 3) K,
        aeval ![X24 14, X24 1, yZV (f0Private q4)] F = 0 → F = 0 := by
      let cols3 : Fin 3 → Fin 24 := ![14, 1, cq]
      have hcols3_inj : Function.Injective cols3 := by fin_cases q <;> decide
      apply algIndep_of_jacobian_det_ne_zero ![X24 14, X24 1, yZV (f0Private q4)] cols3
      let J3 := Matrix.of fun i j : Fin 3 ↦ fracDeriv (cols3 j) (![X24 14, X24 1, yZV (f0Private q4)] i)
      have htri : J3.BlockTriangular OrderDual.toDual := by
        intro i j hij
        have hlt : i < j := hij
        fin_cases i <;> fin_cases j <;> try exact absurd hlt (by decide)
        · change fracDeriv 1 (Xfrac (K := K) (14 : Fin 24)) = 0
          simp [Xfrac, fracDeriv_algebraMap, pderiv_X]
        · change fracDeriv cq (Xfrac (K := K) (14 : Fin 24)) = 0
          simp only [Xfrac, fracDeriv_algebraMap, pderiv_X]
          rw [Pi.single_eq_of_ne (by fin_cases q <;> decide), map_zero]
        · change fracDeriv cq (Xfrac (K := K) (1 : Fin 24)) = 0
          simp only [Xfrac, fracDeriv_algebraMap, pderiv_X]
          rw [Pi.single_eq_of_ne (by fin_cases q <;> decide), map_zero]
      rw [Matrix.det_of_isLowerTriangular J3 htri]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      fin_cases i
      · simp [J3, cols3, X24, Xfrac, fracDeriv_algebraMap, pderiv_X]
      · simp [J3, cols3, X24, Xfrac, fracDeriv_algebraMap, pderiv_X]
      · simpa [J3, cols3] using hcq_deriv
    -- From `ι (paramV (X (12 + q))) = emb24 (psi1ZV (X (12 + q)))`, obtain `RF(β', y1, y01, λ) = z * SF(...)`!
    have hcomm_r (r : Fin 15) : ι (paramVCoord RF SF r) = emb24 (upperFaceCoord (K := K) Q yZV 1 r) := by
      simpa [paramV, psi1ZV, emb24] using hι_comm (X r)
    have hpsi1_0 : upperFaceCoord (K := K) Q yZV 1 0 = X24 14 := by
      simp only [upperFaceCoord, show (0 : Fin 15).1 < 11 by omega, ↓reduceDIte]
      change yZV (upper26Direct 1 0) = X24 14
      rw [show upper26Direct 1 0 = f0Fibre 1 by decide, hyZV_free _ (f0Part_fibre_lt 1)]
      rfl
    have hpsi1_1 : upperFaceCoord (K := K) Q yZV 1 1 = X24 1 := by
      simp only [upperFaceCoord, show (1 : Fin 15).1 < 11 by omega, ↓reduceDIte]
      change yZV (upper26Direct 1 1) = X24 1
      rw [show upper26Direct 1 1 = f0Direct 1 by decide, hyZV_free _ (f0Part_direct_lt 1)]
      rfl
    have hpsi1_w : upperFaceCoord (K := K) Q yZV 1 ⟨q.1 + 5, by omega⟩ = yZV (f0Private q4) := by
      simp only [upperFaceCoord, show (⟨q.1 + 5, by omega⟩ : Fin 15).1 < 11 by dsimp; omega, ↓reduceDIte]
      have hw : upper26Direct 1 ⟨q.1 + 5, by omega⟩ = f0Private q4 := by fin_cases q <;> decide
      rw [hw]
    have hpsi1_lag : upperFaceCoord (K := K) Q yZV 1 ⟨q.1 + 12, by omega⟩ = zVLag q4 := by
      have hm1 : (1 : Fin 5).succAbove q4 = (0 : Fin 5).succAbove q4 := by fin_cases q <;> decide
      have h0 : upperFaceCoord (K := K) Q yZV 0 ⟨q.1 + 12, by omega⟩ = zVLag q4 := by
        simpa [q4] using hpsi0_lag q4
      rw [← h0]
      simp only [upperFaceCoord, show ¬ ((⟨q.1 + 12, by omega⟩ : Fin 15).1 < 11) by dsimp; omega, ↓reduceDIte]
      have hidx : (⟨(⟨q.1 + 12, by omega⟩ : Fin 15).1 - 11, by dsimp; omega⟩ : Fin 4) = q4 := by
        ext; simp [q4]
      rw [hidx, hm1]
    have hSF13_ne : aeval ![Xfrac (K := K) (11 : Fin 13),
        Xfrac (K := K) (0 : Fin 13), Xfrac (K := K) (1 : Fin 13),
        Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 13)] SF ≠ 0 := by
      have hr : aeval ![Xfrac (K := K) (11 : Fin 13), Xfrac (K := K) (0 : Fin 13),
          Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 13)] SF =
          algebraMap (MvPolynomial (Fin 13) K) (FractionRing (MvPolynomial (Fin 13) K))
            (rename ![11, 0, 1, ⟨q.1 + 5, by omega⟩] SF) := by
        rw [algebraMap_rename_eq_aeval]; congr 2; funext i; fin_cases i <;> rfl
      rw [hr]
      have hinj : Function.Injective (![11, 0, 1, ⟨q.1 + 5, by omega⟩] : Fin 4 → Fin 13) := by
        fin_cases q <;> decide
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero fun hz ↦ hSF0 (rename_injective _ hinj (hz.trans (map_zero _).symm)))
    have heq13 : aeval ![Xfrac (K := K) (11 : Fin 13), Xfrac (K := K) (0 : Fin 13),
        Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 13)] RF =
        paramVCoord RF SF ⟨q.1 + 12, by omega⟩ *
          aeval ![Xfrac (K := K) (11 : Fin 13), Xfrac (K := K) (0 : Fin 13),
            Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 13)] SF := by
      have hp : paramVCoord RF SF ⟨q.1 + 12, by omega⟩ =
          evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
            (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 13)) := by
        fin_cases q <;> simp [paramVCoord]
      rw [hp, evalF4, div_mul_cancel₀ _ hSF13_ne]
    have heqE := congrArg ι heq13
    rw [map_mul, hcomm_r ⟨q.1 + 12, by omega⟩, hpsi1_lag] at heqE
    have hι_aeval (P : MvPolynomial (Fin 4) K) :
        ι (aeval ![Xfrac (K := K) (11 : Fin 13), Xfrac (K := K) (0 : Fin 13),
          Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (⟨q.1 + 5, by omega⟩ : Fin 13)] P) =
          aeval ![β', emb24 (X24 14), emb24 (X24 1), emb24 (yZV (f0Private q4))] P := by
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2; funext i
      fin_cases i
      · rfl
      · simpa [paramVCoord, Xfrac, hpsi1_0] using hcomm_r 0
      · simpa [paramVCoord, Xfrac, hpsi1_1] using hcomm_r 1
      · have hw := hcomm_r ⟨q.1 + 5, by omega⟩
        simp only [paramVCoord, show (⟨q.1 + 5, by omega⟩ : Fin 15).1 < 11 by dsimp; omega, ↓reduceDIte] at hw
        simpa [hpsi1_w] using hw
    rw [hι_aeval RF, hι_aeval SF] at heqE
    -- Check all 4 elements `X24 14`, `X24 1`, `yZV (f0Private q4)`, `zVLag q4` lie in `coordinateField (Sset q)`!
    let Hq : IntermediateField K E := (coordinateField (K := K) (Sset q)).map emb24
    have hmem_S (v : Fin 24) (hv : v ∈ Sset q) : emb24 (X24 v) ∈ Hq :=
      ⟨X24 v, IntermediateField.subset_adjoin K _ ⟨⟨v, hv⟩, rfl⟩, rfl⟩
    have h14_in : (14 : Fin 24) ∈ Sset q := Or.inr ⟨⟨2, by decide⟩, by fin_cases q <;> decide⟩
    have h1_in : (1 : Fin 24) ∈ Sset q := Or.inr ⟨⟨10, by decide⟩, by fin_cases q <;> decide⟩
    have hlam_in : yZV (f0Private q4) ∈ coordinateField (K := K) (Sset q) := by
      apply mem_coordinateField_of_fracDeriv_eq_zero
      intro c hc
      apply hlam_kill c
      · intro r hr hEq; exact hc (Or.inr ⟨⟨r, hr⟩, hEq⟩)
      · intro h11; exact hc (Or.inl h11)
    have hzq_in : zVLag q4 ∈ coordinateField (K := K) (Sset q) := by
      apply mem_coordinateField_of_fracDeriv_eq_zero
      intro c hc
      have hSF_r : rename (![11, 0, 1, ⟨q.1 + 5, by omega⟩] : Fin 4 → Fin 24) SF ≠ 0 :=
        hSF24_ne q
      have h0_in : (0 : Fin 24) ∈ Sset q := Or.inr ⟨⟨1, by decide⟩, by fin_cases q <;> decide⟩
      have h5_in : (⟨q.1 + 5, by omega⟩ : Fin 24) ∈ Sset q :=
        Or.inr ⟨⟨12, by decide⟩, by fin_cases q <;> decide⟩
      have h11_in : (11 : Fin 24) ∈ Sset q := Or.inl rfl
      simp only [zVLag, zVLagDef, q4, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
      have hq5 : (⟨q.1 + 1 + 4, by omega⟩ : Fin 24) = ⟨q.1 + 5, by omega⟩ := by ext; simp
      rw [hq5]
      exact fracDeriv_evalF4_eq_zero_of_notMem RF SF ![11, 0, 1, ⟨q.1 + 5, by omega⟩] hSF_r c
        (fun i ↦ by
          fin_cases i
          · exact fun h ↦ hc (h ▸ h11_in)
          · exact fun h ↦ hc (h ▸ h0_in)
          · exact fun h ↦ hc (h ▸ h1_in)
          · exact fun h ↦ hc (h ▸ h5_in))
    have hindepE : ∀ F : MvPolynomial {i : Fin 4 // i ≠ 0} K,
        aeval (fun v : {i : Fin 4 // i ≠ 0} ↦
          (![β', emb24 (X24 14), emb24 (X24 1), emb24 (yZV (f0Private q4))] : Fin 4 → E) v.1) F = 0 →
        F = 0 := by
      intro F hF
      let e3 : {i : Fin 4 // i ≠ 0} ≃ Fin 3 :=
        { toFun := fun v ↦ ⟨v.1.1 - 1, by have := v.1.isLt; have := v.2; omega⟩
          invFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
          left_inv := fun ⟨i, hi⟩ ↦ by ext; fin_cases i <;> first | exact (hi rfl).elim | rfl
          right_inv := fun i ↦ by ext; simp }
      have hcomp : aeval (fun v : {i : Fin 4 // i ≠ 0} ↦
            (![β', emb24 (X24 14), emb24 (X24 1), emb24 (yZV (f0Private q4))] : Fin 4 → E) v.1) F =
          emb24 (aeval ![X24 14, X24 1, yZV (f0Private q4)] (rename e3 F)) := by
        rw [aeval_rename, ← AlgHom.comp_apply, comp_aeval]
        congr 2; funext ⟨i, hi⟩; fin_cases i
        · exact (hi rfl).elim
        · rfl
        · rfl
        · rfl
      rw [hcomp] at hF
      have h0 : aeval ![X24 14, X24 1, yZV (f0Private q4)] (rename e3 F) = 0 :=
        emb24.toRingHom.injective (hF.trans (map_zero _).symm)
      exact rename_injective e3 e3.injective ((h3_indep _ h0).trans (map_zero _).symm)
    have halg_Hq : IsAlgebraic Hq β' :=
      isAlgebraic_slot_of_rational_eq Hq RF SF hSF0 0 hFb
        ![β', emb24 (X24 14), emb24 (X24 1), emb24 (yZV (f0Private q4))]
        (emb24 (zVLag q4))
        (fun j hj ↦ by
          fin_cases j
          · exact (hj rfl).elim
          · exact hmem_S 14 h14_in
          · exact hmem_S 1 h1_in
          · exact ⟨_, hlam_in, rfl⟩)
        ⟨_, hzq_in, rfl⟩ heqE hindepE
    -- Transfer `IsAlgebraic Hq β'` back along `emb24` to `IsAlgebraic (coordinateField (Sset q)) β'`!
    obtain ⟨P, hP0, hPr⟩ := halg_Hq
    let fwd : coordinateField (K := K) (Sset q) →+* Hq :=
      { toFun := fun x ↦ ⟨emb24 x.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one emb24)
        map_mul' := fun a b ↦ Subtype.ext (map_mul emb24 a.1 b.1)
        map_zero' := Subtype.ext (map_zero emb24)
        map_add' := fun a b ↦ Subtype.ext (map_add emb24 a.1 b.1) }
    have hfwd_bij : Function.Bijective fwd :=
      ⟨fun a b hab ↦ Subtype.ext (emb24.toRingHom.injective (congrArg Subtype.val hab)),
       fun ⟨z, x, hx, hxz⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxz⟩⟩
    let φq : Hq ≃+* coordinateField (K := K) (Sset q) := (RingEquiv.ofBijective fwd hfwd_bij).symm
    refine ⟨P.map φq.toRingHom, (Polynomial.map_ne_zero_iff φq.injective).mpr hP0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (coordinateField (K := K) (Sset q)) E).comp φq.toRingHom = algebraMap Hq E := by
      apply RingHom.ext; intro z
      have h1 : fwd (φq z) = z := (RingEquiv.ofBijective fwd hfwd_bij).apply_symm_apply z
      exact congrArg Subtype.val h1
    rw [hcomp]
    exact hPr
  -- Apply **F3 (`Bootstrap.algebraic_coordinate_intersection`)**!
  have hβ'_inter : IsAlgebraic (coordinateField (K := K) (⋂ q : Fin 3, Sset q)) β' :=
    algebraic_coordinate_intersection Sset β' hβ'_alg
  let Sfin : Set (Fin 24) := {0, 1, 5, 11, 13, 14}
  have hinter_sub : (⋂ q : Fin 3, Sset q) ⊆ Sfin := by
    intro j hj
    have h0 := Set.mem_iInter.mp hj 0
    have h1 := Set.mem_iInter.mp hj 1
    have h2 := Set.mem_iInter.mp hj 2
    have hdec : ∀ j : Fin 24,
        (j = 11 ∨ ∃ r : Fin 15, r ≠ 11 ∧ zVFreeIdx (low26Col 2 r) = j) →
        (j = 11 ∨ ∃ r : Fin 15, r ≠ 11 ∧ zVFreeIdx (low26Col 3 r) = j) →
        (j = 11 ∨ ∃ r : Fin 15, r ≠ 11 ∧ zVFreeIdx (low26Col 4 r) = j) →
        j = 0 ∨ j = 1 ∨ j = 5 ∨ j = 11 ∨ j = 13 ∨ j = 14 := by decide
    have h' := hdec j
      (by rcases h0 with hj11 | ⟨⟨r, hr⟩, rfl⟩; exact Or.inl hj11; exact Or.inr ⟨r, hr, rfl⟩)
      (by rcases h1 with hj11 | ⟨⟨r, hr⟩, rfl⟩; exact Or.inl hj11; exact Or.inr ⟨r, hr, rfl⟩)
      (by rcases h2 with hj11 | ⟨⟨r, hr⟩, rfl⟩; exact Or.inl hj11; exact Or.inr ⟨r, hr, rfl⟩)
    simpa [Sfin] using h'
  have hle_fin : coordinateField (K := K) (⋂ q : Fin 3, Sset q) ≤ coordinateField (K := K) Sfin := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨⟨w, hw⟩, rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨⟨w, hinter_sub hw⟩, rfl⟩
  have hβ'_fin : IsAlgebraic (coordinateField (K := K) Sfin) β' :=
    hβ'_inter.ringHom_of_comp_eq (IntermediateField.inclusion hle_fin).toRingHom (RingHom.id E)
      (IntermediateField.inclusion_injective hle_fin) (by ext a; rfl)
  -- Adjoin `β'` over `coordinateField Sfin`: finite extension `T`, hence `Algebra.IsIntegral`!
  let Hfin := coordinateField (K := K) Sfin
  let T : IntermediateField Hfin E := IntermediateField.adjoin Hfin ({β'} : Set E)
  have : FiniteDimensional Hfin T := IntermediateField.adjoin.finiteDimensional hβ'_fin.isIntegral
  have : Algebra.IsIntegral Hfin T := Algebra.IsIntegral.of_finite Hfin T
  -- Show `emb24 (yZV (f0Private 1))` (`λ₂`) is algebraic over `T` via `RF(β', y1, y01, λ₂) = z₂ * SF(...)`!
  have hcomm_r (r : Fin 15) : ι (paramVCoord RF SF r) = emb24 (upperFaceCoord (K := K) Q yZV 1 r) := by
    simpa [paramV, psi1ZV, emb24] using hι_comm (X r)
  have hpsi1_0 : upperFaceCoord (K := K) Q yZV 1 0 = X24 14 := by
    simp only [upperFaceCoord, show (0 : Fin 15).1 < 11 by omega, ↓reduceDIte]
    change yZV (upper26Direct 1 0) = X24 14
    rw [show upper26Direct 1 0 = f0Fibre 1 by decide, hyZV_free _ (f0Part_fibre_lt 1)]; rfl
  have hpsi1_1 : upperFaceCoord (K := K) Q yZV 1 1 = X24 1 := by
    simp only [upperFaceCoord, show (1 : Fin 15).1 < 11 by omega, ↓reduceDIte]
    change yZV (upper26Direct 1 1) = X24 1
    rw [show upper26Direct 1 1 = f0Direct 1 by decide, hyZV_free _ (f0Part_direct_lt 1)]; rfl
  have hpsi1_5 : upperFaceCoord (K := K) Q yZV 1 5 = yZV (f0Private 1) := by
    simp only [upperFaceCoord, show (5 : Fin 15).1 < 11 by omega, ↓reduceDIte]; rfl
  have hpsi1_12 : upperFaceCoord (K := K) Q yZV 1 12 = zVLag 1 := by
    have h0 : upperFaceCoord (K := K) Q yZV 0 12 = zVLag 1 := hpsi0_lag 1
    rw [← h0]; rfl
  have hSF13_ne : aeval ![Xfrac (K := K) (11 : Fin 13),
      Xfrac (K := K) (0 : Fin 13), Xfrac (K := K) (1 : Fin 13),
      Xfrac (K := K) (5 : Fin 13)] SF ≠ 0 := by
    have hr : aeval ![Xfrac (K := K) (11 : Fin 13), Xfrac (K := K) (0 : Fin 13),
        Xfrac (K := K) (1 : Fin 13), Xfrac (K := K) (5 : Fin 13)] SF =
        algebraMap (MvPolynomial (Fin 13) K) (FractionRing (MvPolynomial (Fin 13) K))
          (rename ![11, 0, 1, 5] SF) := by
      rw [algebraMap_rename_eq_aeval]; congr 2; funext i; fin_cases i <;> rfl
    rw [hr]
    have hinj : Function.Injective (![11, 0, 1, 5] : Fin 4 → Fin 13) := by decide
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero fun hz ↦ hSF0 (rename_injective _ hinj (hz.trans (map_zero _).symm)))
  have heqE2 :
      aeval ![β', emb24 (X24 14), emb24 (X24 1), emb24 (yZV (f0Private 1))] RF =
        emb24 (zVLag 1) *
          aeval ![β', emb24 (X24 14), emb24 (X24 1), emb24 (yZV (f0Private 1))] SF := by
    have heq13 : aeval ![Xfrac (K := K) (11 : Fin 13),
        Xfrac (K := K) (0 : Fin 13), Xfrac (K := K) (1 : Fin 13),
        Xfrac (K := K) (5 : Fin 13)] RF =
        paramVCoord RF SF 12 *
          aeval ![Xfrac (K := K) (11 : Fin 13),
            Xfrac (K := K) (0 : Fin 13), Xfrac (K := K) (1 : Fin 13),
            Xfrac (K := K) (5 : Fin 13)] SF := by
      have hp : paramVCoord RF SF 12 =
          evalF4 RF SF (Xfrac (K := K) (11 : Fin 13)) (Xfrac (K := K) (0 : Fin 13))
            (Xfrac (K := K) (1 : Fin 13)) (Xfrac (K := K) (5 : Fin 13)) := by simp [paramVCoord]
      rw [hp, evalF4, div_mul_cancel₀ _ hSF13_ne]
    have h1 := congrArg ι heq13
    rw [map_mul, hcomm_r 12, hpsi1_12] at h1
    have hι_aeval (P : MvPolynomial (Fin 4) K) :
        ι (aeval ![Xfrac (K := K) (11 : Fin 13),
          Xfrac (K := K) (0 : Fin 13), Xfrac (K := K) (1 : Fin 13),
          Xfrac (K := K) (5 : Fin 13)] P) =
          aeval ![β', emb24 (X24 14), emb24 (X24 1), emb24 (yZV (f0Private 1))] P := by
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2; funext i; fin_cases i
      · rfl
      · simpa [paramVCoord, Xfrac, hpsi1_0] using hcomm_r 0
      · simpa [paramVCoord, Xfrac, hpsi1_1] using hcomm_r 1
      · simpa [paramVCoord, Xfrac, hpsi1_5] using hcomm_r 5
    rwa [hι_aeval RF, hι_aeval SF] at h1
  let TK : IntermediateField K E := T.restrictScalars K
  have hmem_TK (u : FractionRing (MvPolynomial (Fin 24) K)) (hu : u ∈ Hfin) : emb24 u ∈ TK :=
    T.algebraMap_mem ⟨u, hu⟩
  have hz1_in : zVLag 1 ∈ Hfin := by
    apply mem_coordinateField_of_fracDeriv_eq_zero
    intro c hc
    have hSF_r : rename (![11, 0, 1, 5] : Fin 4 → Fin 24) SF ≠ 0 :=
      hSF24_ne 0
    simp only [zVLag, zVLagDef, Fin.val_one, one_ne_zero, ↓reduceDIte]
    exact fracDeriv_evalF4_eq_zero_of_notMem RF SF ![11, 0, 1, 5] hSF_r c (fun i ↦ by
      fin_cases i
      · exact fun h ↦ hc (by simp [Sfin, ← h])
      · exact fun h ↦ hc (by simp [Sfin, ← h])
      · exact fun h ↦ hc (by simp [Sfin, ← h])
      · exact fun h ↦ hc (by simp [Sfin, ← h]))
  have h3_indep_β' : ∀ F : MvPolynomial {i : Fin 4 // i ≠ 3} K,
      aeval (fun v : {i : Fin 4 // i ≠ 3} ↦
        (![β', emb24 (X24 14), emb24 (X24 1), emb24 (yZV (f0Private 1))] : Fin 4 → E) v.1) F = 0 →
      F = 0 := by
    intro F hF
    let ι3 : {i : Fin 4 // i ≠ 3} → Fin 13 := fun v ↦ (![11, 0, 1, 5] : Fin 4 → Fin 13) v.1
    have hι3 : Function.Injective ι3 := by decide
    have hcomp : aeval (fun v : {i : Fin 4 // i ≠ 3} ↦
          (![β', emb24 (X24 14), emb24 (X24 1), emb24 (yZV (f0Private 1))] : Fin 4 → E) v.1) F =
        ι (algebraMap (MvPolynomial (Fin 13) K) _ (rename ι3 F)) := by
      have hr : algebraMap (MvPolynomial (Fin 13) K) (FractionRing (MvPolynomial (Fin 13) K)) (rename ι3 F) =
          aeval (fun v : {i : Fin 4 // i ≠ 3} ↦ algebraMap (MvPolynomial (Fin 13) K) _ (X (ι3 v))) F := by
        change ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 13) K) _).comp (rename ι3)) F = _
        rw [comp_rename_eq_aeval]; rfl
      rw [hr, ← AlgHom.comp_apply, comp_aeval]
      congr 2; funext ⟨i, hi⟩; fin_cases i
      · rfl
      · simpa [ι3, paramVCoord, Xfrac, hpsi1_0] using (hcomm_r 0).symm
      · simpa [ι3, paramVCoord, Xfrac, hpsi1_1] using (hcomm_r 1).symm
      · exact (hi rfl).elim
    rw [hcomp] at hF
    have h0 := ι.toRingHom.injective (hF.trans (map_zero _).symm)
    have h1 := IsFractionRing.injective (MvPolynomial (Fin 13) K) _ (h0.trans (map_zero _).symm)
    exact rename_injective ι3 hι3 (h1.trans (map_zero _).symm)
  have hlam2_TK : IsAlgebraic TK (emb24 (yZV (f0Private 1))) :=
    isAlgebraic_slot_of_rational_eq TK RF SF hSF0 3 hFl0
      ![β', emb24 (X24 14), emb24 (X24 1), emb24 (yZV (f0Private 1))]
      (emb24 (zVLag 1))
      (fun j hj ↦ by
        fin_cases j
        · exact IntermediateField.subset_adjoin Hfin ({β'} : Set E) (Set.mem_singleton β')
        · exact hmem_TK (X24 14)
            (IntermediateField.subset_adjoin K (Set.range fun w : Sfin ↦ Xfrac (K := K) w.1) ⟨⟨14, by simp [Sfin]⟩, rfl⟩)
        · exact hmem_TK (X24 1)
            (IntermediateField.subset_adjoin K (Set.range fun w : Sfin ↦ Xfrac (K := K) w.1) ⟨⟨1, by simp [Sfin]⟩, rfl⟩)
        · exact (hj rfl).elim)
      (hmem_TK (zVLag 1) hz1_in) heqE2 h3_indep_β'
  have hlam2_T : IsAlgebraic T (emb24 (yZV (f0Private 1))) := hlam2_TK
  have hlam2_Hfin : IsAlgebraic Hfin (emb24 (yZV (f0Private 1))) :=
    (isIntegral_trans (R := Hfin) (A := T) (emb24 (yZV (f0Private 1))) hlam2_T.isIntegral).isAlgebraic
  -- Descend via `fracDeriv_eq_zero_of_isAlgebraic_coordinateField` at `9` (`y013` = slot `14` of `X^(2)'`)!
  have h9_not : (9 : Fin 24) ∉ Sfin := by simp [Sfin]
  have hderiv9_zero : fracDeriv 9 (yZV (f0Private 1)) = 0 :=
    fracDeriv_eq_zero_of_isAlgebraic_coordinateField Sfin h9_not (yZV (f0Private 1)) hlam2_Hfin
  -- Contradict `(F1)` at slot `14` (`l₃` = `y013` = `X24 9`) of `X^(2)'`!
  let u2 : Fin 15 → FractionRing (MvPolynomial (Fin 24) K) :=
    update (fun r : Fin 15 ↦ X24 (zVFreeIdx (low26Col 2 r))) 11 (zVLag 1)
  have hu2_indep : ∀ F : MvPolynomial (Fin 15) K, aeval u2 F = 0 → F = 0 := (hlow_emb 0).1
  let emb2 := liftAlgHomOfAlgIndep u2 hu2_indep
  have hlam2_eq : emb2 (revRootFrac Q 11) = yZV (f0Private 1) := by
    have h2 : (0 : Fin 5).succAbove 1 = 2 := by decide
    rw [revRootFrac, map_div₀, liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap,
      (hyZV_priv 1).1, h2]
  have hu2_14 : u2 14 = X24 9 := by
    simp only [u2, update_of_ne (by decide : (14 : Fin 15) ≠ 11)]
    rfl
  have hu2_other : ∀ r' : Fin 15, r' ≠ 14 → fracDeriv 9 (u2 r') = 0 := by
    intro r' hr'
    by_cases h11 : r' = 11
    · subst h11
      have hSF_r : rename (![11, 0, 1, 5] : Fin 4 → Fin 24) SF ≠ 0 :=
        hSF24_ne 0
      simp only [u2, update_self, zVLag, zVLagDef, Fin.val_one, one_ne_zero, ↓reduceDIte]
      exact fracDeriv_evalF4_eq_zero_of_notMem RF SF ![11, 0, 1, 5] hSF_r 9
        (fun i ↦ by fin_cases i <;> decide)
    · simp only [u2, update_of_ne h11, X24, Xfrac, fracDeriv_algebraMap, pderiv_X]
      have hne : zVFreeIdx (low26Col 2 r') ≠ 9 := by
        have h14 : zVFreeIdx (low26Col 2 14) = 9 := by decide
        intro he
        exact hr' (congrArg Subtype.val (zV_low_inj 1
          (show (fun r : {r : Fin 15 // r ≠ 11} ↦ zVFreeIdx (low26Col ((0 : Fin 5).succAbove 1) r.1)) ⟨r', h11⟩ =
                (fun r : {r : Fin 15 // r ≠ 11} ↦ zVFreeIdx (low26Col ((0 : Fin 5).succAbove 1) r.1)) ⟨14, by decide⟩ from
                he.trans h14.symm)))
      rw [Pi.single_eq_of_ne hne, map_zero]
  have hcontra := fracDeriv_lift_eq_of_exclusive u2 hu2_indep 14 9 hu2_14 hu2_other (revRootFrac Q 11)
  rw [hlam2_eq, hderiv9_zero] at hcontra
  exact fracDeriv_revRootFrac_ne_zero hMA hI hFull 11 14
    (emb2.toRingHom.injective (hcontra.symm.trans (map_zero _).symm))

end CaseI

#print axioms face0_param_vanish
#print axioms false_of_van01_Fb_ne_zero

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01
