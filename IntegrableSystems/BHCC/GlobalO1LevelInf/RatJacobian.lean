module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.IndetElim
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Pure-Algebraic Rational Jacobian Dominance & 4-Variable Multiaffine Shift-Vanishing Order

This module provides two lightweight, completely elementary, pure-kernel algebraic tools used to
close Regime `I₁`, Leaf `(α)`, and Leaf `(β)` in all degrees `d ≤ 16`:

1. **Pure-Algebraic Rational Jacobian Dominance (`eq_zero_of_aeval_rat_eq_zero_of_jac_det_ne_zero`):**
   Over ANY field `K` with `[CharZero K]`, define the formal partial derivative `ratDeriv v` on
   `FractionRing (MvPolynomial τ K)` via the quotient rule `(∂_v a · b - a · ∂_v b) / b²`.
   If `F : MvPolynomial (α ⊕ Fin n) K` vanishes on `(y, g(y, x))` where `y : α` are free parameter
   variables and `g : Fin n → FractionRing (MvPolynomial (α ⊕ τ) K)` has a nonvanishing `n × n`
   Jacobian determinant `det (ratDeriv (Sum.inr (vars j)) (g i)) ≠ 0`, then **`F = 0`**!

2. **Exact 4-Variable Multiaffine Shift-Vanishing Classification (`eq_specht_of_shift_order_ge_two`):**
   For ANY multiaffine `F : MvPolynomial (Fin 4) R` over ANY commutative ring `R`, if `F` and all
   four first-order partial derivatives `pderiv i F` vanish on the diagonal `u₀ = u₁ = u₂ = u₃ = x`,
   then `F = C c₁ * (X 0 - X 1) * (X 2 - X 3) + C c₂ * (X 0 - X 2) * (X 1 - X 3)`.
   Consequently, vanishing to order `≥ 3` forces **`F = 0`**!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open MvPolynomial Function Matrix

/-! ## 1. Formal partial derivatives on `FractionRing (MvPolynomial τ K)` -/

section RatDeriv

variable {K : Type*} [Field K] {τ : Type*} [DecidableEq τ]

/-- Abbreviation for the rational function field `FractionRing (MvPolynomial τ K)`. -/
abbrev RatField (τ : Type*) (K : Type*) [Field K] := FractionRing (MvPolynomial τ K)

/-- Canonical embedding `MvPolynomial τ K → RatField τ K`. -/
abbrev toRat {τ K : Type*} [Field K] (p : MvPolynomial τ K) : RatField τ K :=
  algebraMap (MvPolynomial τ K) (RatField τ K) p

theorem toRat_ne_zero {p : MvPolynomial τ K} (hp : p ≠ 0) : toRat p ≠ 0 := by
  intro h0
  exact hp (IsFractionRing.injective (MvPolynomial τ K) (RatField τ K) (by rwa [map_zero]))

private theorem toRat_eq_mk_one (a : MvPolynomial τ K) :
    toRat a = Localization.mk a (1 : nonZeroDivisors (MvPolynomial τ K)) :=
  (Localization.mk_one_eq_algebraMap a).symm

private theorem mk_eq_toRat_div (a : MvPolynomial τ K) (b : nonZeroDivisors (MvPolynomial τ K)) :
    (Localization.mk a b : RatField τ K) = toRat a / toRat b.1 := by
  have hb : toRat b.1 ≠ 0 := toRat_ne_zero (nonZeroDivisors.ne_zero b.2)
  rw [eq_div_iff hb, toRat_eq_mk_one b.1, toRat_eq_mk_one a, Localization.mk_mul, mul_one]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, by simp [mul_comm]⟩)

/-- Formal partial derivative `∂/∂v` on `FractionRing (MvPolynomial τ K)`, defined by the
quotient rule `ratDeriv v (a / b) = (pderiv v a * b - a * pderiv v b) / b²`. -/
def ratDeriv (v : τ) (x : RatField τ K) : RatField τ K :=
  Localization.liftOn x
    (fun a b ↦ (toRat (pderiv v a) * toRat b.1 - toRat a * toRat (pderiv v b.1)) / (toRat b.1) ^ 2)
    (by
      intro a₁ a₂ b₁ b₂ hrel
      rcases Localization.r_iff_exists.mp hrel with ⟨c, hc⟩
      have hc0 : (c : MvPolynomial τ K) ≠ 0 := nonZeroDivisors.ne_zero c.2
      have h12 : b₂.1 * a₁ = b₁.1 * a₂ :=
        mul_left_cancel₀ hc0 (by simpa [mul_assoc, mul_comm, mul_left_comm] using hc)
      have hpd := congrArg (pderiv v) h12
      rw [Derivation.leibniz, Derivation.leibniz] at hpd
      have hb1 : toRat b₁.1 ≠ 0 := toRat_ne_zero (nonZeroDivisors.ne_zero b₁.2)
      have hb2 : toRat b₂.1 ≠ 0 := toRat_ne_zero (nonZeroDivisors.ne_zero b₂.2)
      have h12' : toRat b₂.1 * toRat a₁ = toRat b₁.1 * toRat a₂ := by
        simpa only [map_mul] using congrArg toRat h12
      have hpd' : toRat b₂.1 * toRat (pderiv v a₁) + toRat a₁ * toRat (pderiv v b₂.1) =
          toRat b₁.1 * toRat (pderiv v a₂) + toRat a₂ * toRat (pderiv v b₁.1) := by
        simpa only [map_add, map_mul, smul_eq_mul] using congrArg toRat hpd
      rw [div_eq_div_iff (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2)]
      linear_combination (toRat b₁.1 * toRat b₂.1) * hpd' -
        (toRat b₂.1 * toRat (pderiv v b₁.1) + toRat b₁.1 * toRat (pderiv v b₂.1)) * h12')

theorem ratDeriv_mk (v : τ) (a : MvPolynomial τ K) (b : nonZeroDivisors (MvPolynomial τ K)) :
    ratDeriv v (Localization.mk a b) =
      (toRat (pderiv v a) * toRat b.1 - toRat a * toRat (pderiv v b.1)) / (toRat b.1) ^ 2 :=
  Localization.liftOn_mk _ _ _ _

theorem ratDeriv_toRat (v : τ) (a : MvPolynomial τ K) :
    ratDeriv v (toRat a) = toRat (pderiv v a) := by
  rw [toRat_eq_mk_one, ratDeriv_mk]
  change (toRat (pderiv v a) * toRat (1 : MvPolynomial τ K) -
      toRat a * toRat (pderiv v (1 : MvPolynomial τ K))) / (toRat (1 : MvPolynomial τ K)) ^ 2 = _
  rw [pderiv_one]
  have h1 : toRat (1 : MvPolynomial τ K) = 1 := map_one _
  have h0 : toRat (0 : MvPolynomial τ K) = 0 := map_zero _
  rw [h1, h0]
  ring

theorem ratDeriv_C (v : τ) (c : K) :
    ratDeriv v (algebraMap K (RatField τ K) c) = 0 := by
  have hC : algebraMap K (RatField τ K) c = toRat (MvPolynomial.C c) := rfl
  rw [hC, ratDeriv_toRat, pderiv_C]
  exact map_zero _

theorem ratDeriv_zero (v : τ) : ratDeriv v (0 : RatField τ K) = 0 := by
  simpa only [map_zero] using ratDeriv_C (τ := τ) (K := K) v 0

theorem ratDeriv_one (v : τ) : ratDeriv v (1 : RatField τ K) = 0 := by
  simpa only [map_one] using ratDeriv_C (τ := τ) (K := K) v 1

theorem ratDeriv_add (v : τ) (x y : RatField τ K) :
    ratDeriv v (x + y) = ratDeriv v x + ratDeriv v y := by
  induction x using Localization.induction_on with
  | H x =>
    induction y using Localization.induction_on with
    | H y =>
      rcases x with ⟨a₁, b₁⟩
      rcases y with ⟨a₂, b₂⟩
      rw [Localization.add_mk, ratDeriv_mk, ratDeriv_mk, ratDeriv_mk]
      have hb1 : toRat b₁.1 ≠ 0 := toRat_ne_zero (nonZeroDivisors.ne_zero b₁.2)
      have hb2 : toRat b₂.1 ≠ 0 := toRat_ne_zero (nonZeroDivisors.ne_zero b₂.2)
      simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
      field_simp [hb1, hb2]
      ring

theorem ratDeriv_mul (v : τ) (x y : RatField τ K) :
    ratDeriv v (x * y) = ratDeriv v x * y + x * ratDeriv v y := by
  induction x using Localization.induction_on with
  | H x =>
    induction y using Localization.induction_on with
    | H y =>
      rcases x with ⟨a₁, b₁⟩
      rcases y with ⟨a₂, b₂⟩
      rw [Localization.mk_mul, ratDeriv_mk, ratDeriv_mk, ratDeriv_mk,
        mk_eq_toRat_div, mk_eq_toRat_div]
      have hb1 : toRat b₁.1 ≠ 0 := toRat_ne_zero (nonZeroDivisors.ne_zero b₁.2)
      have hb2 : toRat b₂.1 ≠ 0 := toRat_ne_zero (nonZeroDivisors.ne_zero b₂.2)
      simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
      field_simp [hb1, hb2]
      ring

theorem ratDeriv_sub (v : τ) (x y : RatField τ K) :
    ratDeriv v (x - y) = ratDeriv v x - ratDeriv v y := by
  have hneg : ratDeriv v (-y) = -ratDeriv v y := by
    have h1 := ratDeriv_add v y (-y)
    rw [add_neg_cancel, ratDeriv_zero] at h1
    linear_combination -h1
  rw [sub_eq_add_neg, ratDeriv_add, hneg, ← sub_eq_add_neg]

theorem ratDeriv_div (v : τ) (x y : RatField τ K) (hy : y ≠ 0) :
    ratDeriv v (x / y) = (ratDeriv v x * y - x * ratDeriv v y) / y ^ 2 := by
  have h1 := ratDeriv_mul v (x / y) y
  rw [div_mul_cancel₀ x hy] at h1
  rw [eq_div_iff (pow_ne_zero 2 hy)]
  have h2 : ratDeriv v (x / y) * y = ratDeriv v x - (x / y) * ratDeriv v y := by
    linear_combination -h1
  have h3 : (x / y) * y = x := div_mul_cancel₀ x hy
  linear_combination y * h2 - ratDeriv v y * h3

theorem ratDeriv_toRat_div (v : τ) (a b : MvPolynomial τ K) (hb : b ≠ 0) :
    ratDeriv v (toRat a / toRat b) =
      (toRat (pderiv v a) * toRat b - toRat a * toRat (pderiv v b)) / (toRat b) ^ 2 := by
  rw [ratDeriv_div v (toRat a) (toRat b) (toRat_ne_zero hb), ratDeriv_toRat, ratDeriv_toRat]

theorem ratDeriv_sum {ι : Type*} (v : τ) (s : Finset ι) (f : ι → RatField τ K) :
    ratDeriv v (∑ i ∈ s, f i) = ∑ i ∈ s, ratDeriv v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratDeriv_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, ratDeriv_add, ih, Finset.sum_insert ha]

/-- **Formal Algebraic Chain Rule** for `ratDeriv v (aeval g F)` over `RatField τ K`! -/
theorem ratDeriv_aeval {σ : Type*} [Fintype σ] [DecidableEq σ] (v : τ)
    (g : σ → RatField τ K) (F : MvPolynomial σ K) :
    ratDeriv v (aeval g F) = ∑ i : σ, aeval g (pderiv i F) * ratDeriv v (g i) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp [ratDeriv_C]
  | add p q ihp ihq =>
    simp only [map_add, ratDeriv_add, ihp, ihq, add_mul, Finset.sum_add_distrib]
  | mul_X p j ih =>
    rw [map_mul, aeval_X, ratDeriv_mul, ih, Finset.sum_mul]
    have hR : ∑ i : σ, aeval g (pderiv i (p * X j)) * ratDeriv v (g i) =
        (∑ i : σ, aeval g (pderiv i p) * aeval g (X j : MvPolynomial σ K) * ratDeriv v (g i)) +
        (∑ i : σ, aeval g p * aeval g (pderiv i (X j : MvPolynomial σ K)) * ratDeriv v (g i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [hR]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [aeval_X]; ring
    · have hterm : ∀ i : σ, aeval g p * aeval g (pderiv i (X j : MvPolynomial σ K)) * ratDeriv v (g i) =
          if i = j then aeval g p * ratDeriv v (g j) else 0 := by
        intro i; rw [pderiv_X]; by_cases hij : i = j <;> simp [hij]
      simp_rw [hterm]
      simp

/-- Specialized chain rule when `F : MvPolynomial (α ⊕ Fin n) K` is evaluated at
`Sum.elim (fun a ↦ toRat (X (Sum.inl a))) g` and differentiated along `Sum.inr u`. -/
theorem ratDeriv_aeval_elim {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (u : τ)
    (g : Fin n → RatField (α ⊕ τ) K) (F : MvPolynomial (α ⊕ Fin n) K) :
    ratDeriv (Sum.inr u) (aeval (Sum.elim (fun a ↦ toRat (X (Sum.inl a))) g) F) =
      ∑ i : Fin n,
        aeval (Sum.elim (fun a ↦ toRat (X (Sum.inl a))) g) (pderiv (Sum.inr i) F) *
          ratDeriv (Sum.inr u) (g i) := by
  rw [ratDeriv_aeval (Sum.inr u) _ F, Fintype.sum_sum_type]
  have hL : ∑ a : α, aeval (Sum.elim (fun a ↦ toRat (X (Sum.inl a))) g) (pderiv (Sum.inl a) F) *
      ratDeriv (Sum.inr u) (Sum.elim (fun a ↦ toRat (X (Sum.inl a))) g (Sum.inl a)) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [Sum.elim_inl]
    have hpd : pderiv (Sum.inr u) (X (Sum.inl a) : MvPolynomial (α ⊕ τ) K) = 0 := by
      rw [pderiv_X]; simp [Pi.single_apply]
    rw [ratDeriv_toRat, hpd]
    have h0 : toRat (0 : MvPolynomial (α ⊕ τ) K) = 0 := map_zero _
    rw [h0, mul_zero]
  rw [hL, zero_add]
  rfl

/-- Over `[CharZero K]`, if every `Sum.inr i` partial derivative of `F : MvPolynomial (α ⊕ Fin n) K`
vanishes, then `F` depends only on `Sum.inl` variables (i.e. `F = rename Sum.inl G`). -/
theorem exists_rename_inl_of_pderiv_inr_eq_zero [CharZero K] {α : Type*} {n : ℕ}
    {F : MvPolynomial (α ⊕ Fin n) K} (hpd : ∀ i : Fin n, pderiv (Sum.inr i) F = 0) :
    ∃ G : MvPolynomial α K, F = rename Sum.inl G := by
  classical
  have hdeg0 : ∀ d ∈ F.support, ∀ i : Fin n, d (Sum.inr i) = 0 := by
    intro d hd i
    by_contra hne
    have hcoeff : (pderiv (Sum.inr i) F).coeff (d - Finsupp.single (Sum.inr i) 1) =
        (d (Sum.inr i) : K) * F.coeff d := by
      rw [coeff_pderiv]
      have hadd : d - Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inr i) 1 = d := by
        ext s; by_cases hs : s = Sum.inr i
        · subst hs; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [hs]
      rw [hadd, mul_comm]
      let d' : (α ⊕ Fin n) →₀ ℕ := d - Finsupp.single (Sum.inr i) 1
      have h1 : d' (Sum.inr i) + 1 = d (Sum.inr i) := by
        simp only [d', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      change (↑(d' (Sum.inr i)) + 1 : K) * F.coeff d = (d (Sum.inr i) : K) * F.coeff d
      congr 1
      exact_mod_cast h1
    rw [hpd i, MvPolynomial.coeff_zero] at hcoeff
    have hdK : (d (Sum.inr i) : K) ≠ 0 := Nat.cast_ne_zero.mpr hne
    exact (mem_support_iff.mp hd) ((mul_eq_zero.mp hcoeff.symm).resolve_left hdK)
  refine ⟨aeval (Sum.elim X (fun _ : Fin n ↦ (0 : MvPolynomial α K))) F, ?_⟩
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, map_mul, rename_C, Finsupp.prod, map_prod,
    map_prod]
  congr 1
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  cases s with
  | inl a => simp
  | inr i =>
    exfalso
    exact (Finsupp.mem_support_iff.mp hs) (hdeg0 d hd i)

private theorem pderiv_eq_zero_of_degreeOf_zero {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {s : σ} (h0 : P.degreeOf s = 0) : pderiv s P = 0 := by
  ext d
  rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_cases hmem : d + Finsupp.single s (1 : ℕ) ∈ P.support
  · have hle := MvPolynomial.le_degreeOf_of_mem_support s hmem
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  · simp [MvPolynomial.notMem_support_iff.mp hmem]

private theorem degreeOf_pderiv_lt_of_pos {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {s : σ} (hpos : P.degreeOf s ≠ 0) :
    (pderiv s P).degreeOf s < P.degreeOf s := by
  have hle : (pderiv s P).degreeOf s ≤ P.degreeOf s - 1 := by
    refine (MvPolynomial.degreeOf_le_iff).mpr fun d hd ↦ ?_
    have hmem : d + Finsupp.single s (1 : ℕ) ∈ P.support := by
      by_contra hnot
      have h1 := MvPolynomial.notMem_support_iff.mp hnot
      have h2 := MvPolynomial.mem_support_iff.mp hd
      rw [coeff_pderiv, h1, zero_mul] at h2
      exact h2 rfl
    have hle' := MvPolynomial.le_degreeOf_of_mem_support s hmem
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle'
    omega
  omega

private theorem degreeOf_pderiv_le_other {σ : Type*} [DecidableEq σ]
    (s r : σ) (P : MvPolynomial σ K) : (pderiv s P).degreeOf r ≤ P.degreeOf r := by
  refine (MvPolynomial.degreeOf_le_iff).mpr fun d hd ↦ ?_
  have hmem : d + Finsupp.single s (1 : ℕ) ∈ P.support := by
    by_contra hnot
    have h1 := MvPolynomial.notMem_support_iff.mp hnot
    have h2 := MvPolynomial.mem_support_iff.mp hd
    rw [coeff_pderiv, h1, zero_mul] at h2
    exact h2 rfl
  have hle' := MvPolynomial.le_degreeOf_of_mem_support r hmem
  have hge : d r ≤ (d + Finsupp.single s (1 : ℕ)) r := by
    simp only [Finsupp.add_apply]; omega
  exact hge.trans hle'

private theorem eval_rename_inl_toRat_eq_zero_imp {α : Type*} [DecidableEq α] {n : ℕ}
    (g : Fin n → RatField (α ⊕ τ) K) {G : MvPolynomial α K}
    (hG : aeval (Sum.elim (fun a ↦ toRat (X (Sum.inl a))) g) (rename Sum.inl G) = 0) :
    G = 0 := by
  have heq : ∀ Q : MvPolynomial α K,
      aeval (Sum.elim (fun a ↦ toRat (X (Sum.inl a))) g) (rename Sum.inl Q) =
      toRat (rename Sum.inl Q : MvPolynomial (α ⊕ τ) K) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [toRat]; rfl
    | add p q ihp ihq =>
      rw [map_add, map_add, ihp, ihq]
      dsimp only [toRat]
      rw [map_add (rename Sum.inl), map_add]
    | mul_X p a ih =>
      rw [map_mul, rename_X, map_mul, aeval_X, Sum.elim_inl, ih]
      dsimp only [toRat]
      rw [map_mul (rename Sum.inl), rename_X, map_mul]
  rw [heq G] at hG
  have h2 : (rename Sum.inl G : MvPolynomial (α ⊕ τ) K) = 0 :=
    IsFractionRing.injective (MvPolynomial (α ⊕ τ) K) (RatField (α ⊕ τ) K)
      (by simpa [toRat] using hG)
  exact rename_injective Sum.inl Sum.inl_injective (by rwa [map_zero])

/-- **Pure-Algebraic Rational Jacobian Dominance Theorem (`eq_zero_of_aeval_rat_eq_zero_of_jac_det_ne_zero`):**
Over ANY field `K` of characteristic zero, if `F : MvPolynomial (α ⊕ Fin n) K` vanishes at
`(y, g(y, x))` where `y : α` are free parameter variables and the `n × n` Jacobian matrix
`J_{i, j} = ratDeriv (Sum.inr (vars j)) (g i)` has `det J ≠ 0`, then **`F = 0`**! -/
theorem eq_zero_of_aeval_rat_eq_zero_of_jac_det_ne_zero [CharZero K]
    {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (g : Fin n → RatField (α ⊕ τ) K) (vars : Fin n → τ)
    (hdet : Matrix.det (fun i j : Fin n ↦ ratDeriv (Sum.inr (vars j)) (g i)) ≠ 0)
    (F : MvPolynomial (α ⊕ Fin n) K)
    (hF : aeval (Sum.elim (fun a ↦ toRat (X (Sum.inl a))) g) F = 0) :
    F = 0 := by
  classical
  let μ (P : MvPolynomial (α ⊕ Fin n) K) : ℕ := ∑ i : Fin n, P.degreeOf (Sum.inr i)
  suffices hmain : ∀ k : ℕ, ∀ P : MvPolynomial (α ⊕ Fin n) K, μ P ≤ k →
      aeval (Sum.elim (fun a ↦ toRat (X (Sum.inl a))) g) P = 0 → P = 0 by
    exact hmain (μ F) F le_rfl hF
  intro k
  induction k with
  | zero =>
    intro P hμ hP
    have hdeg0 : ∀ i : Fin n, P.degreeOf (Sum.inr i) = 0 := fun i ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hμ)
    have hpd0 : ∀ i : Fin n, pderiv (Sum.inr i) P = 0 := fun i ↦
      pderiv_eq_zero_of_degreeOf_zero (hdeg0 i)
    obtain ⟨G, rfl⟩ := exists_rename_inl_of_pderiv_inr_eq_zero hpd0
    rw [eval_rename_inl_toRat_eq_zero_imp g hP, map_zero]
  | succ k ih =>
    intro P hμ hP
    let J : Matrix (Fin n) (Fin n) (RatField (α ⊕ τ) K) :=
      fun i j ↦ ratDeriv (Sum.inr (vars j)) (g i)
    let v : Fin n → RatField (α ⊕ τ) K :=
      fun i ↦ aeval (Sum.elim (fun a ↦ toRat (X (Sum.inl a))) g) (pderiv (Sum.inr i) P)
    have hvJ : vecMul v J = 0 := by
      ext j
      simp only [vecMul, dotProduct, Pi.zero_apply, v, J]
      rw [← ratDeriv_aeval_elim (vars j) g P, hP, ratDeriv_zero]
    have hv0 : v = 0 := by
      have h1 : vecMul v (J * adjugate J) = 0 := by
        rw [← vecMul_vecMul, hvJ, zero_vecMul]
      rw [mul_adjugate, vecMul_smul, vecMul_one] at h1
      exact (smul_eq_zero.mp h1).resolve_left hdet
    have hpd0 : ∀ i : Fin n, pderiv (Sum.inr i) P = 0 := by
      intro i
      by_cases hi0 : P.degreeOf (Sum.inr i) = 0
      · exact pderiv_eq_zero_of_degreeOf_zero hi0
      · refine ih (pderiv (Sum.inr i) P) ?_ (congrFun hv0 i)
        have hlt : (pderiv (Sum.inr i) P).degreeOf (Sum.inr i) < P.degreeOf (Sum.inr i) :=
          degreeOf_pderiv_lt_of_pos hi0
        have hle_all : ∀ r : Fin n, (pderiv (Sum.inr i) P).degreeOf (Sum.inr r) ≤ P.degreeOf (Sum.inr r) :=
          fun r ↦ degreeOf_pderiv_le_other (Sum.inr i) (Sum.inr r) P
        have hsum_lt : μ (pderiv (Sum.inr i) P) < μ P :=
          Finset.sum_lt_sum (fun r _ ↦ hle_all r) ⟨i, Finset.mem_univ i, hlt⟩
        omega
    obtain ⟨G, rfl⟩ := exists_rename_inl_of_pderiv_inr_eq_zero hpd0
    rw [eval_rename_inl_toRat_eq_zero_imp g hP, map_zero]

end RatDeriv

/-! ## 2. Exact 4-Variable Multiaffine Shift-Vanishing Classification (`O(ε²) = 2D Specht`, `O(ε³) = 0`) -/

section ShiftVanish4

variable {R : Type*} [CommRing R]

/-- The 16 subsets of `Fin 4` represented as `Finsupp`s of degree `≤ 1` in each variable. -/
private def maskToFinsupp (m : Fin 16) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin 4 ↦ if (m.1 >>> i.1) % 2 = 1 then 1 else 0

private theorem maskToFinsupp_apply (m : Fin 16) (i : Fin 4) :
    maskToFinsupp m i = if (m.1 >>> i.1) % 2 = 1 then 1 else 0 := rfl

private theorem eval_mask_eq (F : MvPolynomial (Fin 4) R)
    (hMA : ∀ i : Fin 4, F.degreeOf i ≤ 1) :
    F = ∑ m : Fin 16, C (F.coeff (maskToFinsupp m)) *
      ∏ i : Fin 4, if (m.1 >>> i.1) % 2 = 1 then X i else 1 := by
  classical
  have hsupp : ∀ d ∈ F.support, ∃ m : Fin 16, maskToFinsupp m = d := by
    intro d hd
    have hle : ∀ i : Fin 4, d i ≤ 1 := fun i ↦
      (MvPolynomial.le_degreeOf_of_mem_support i hd).trans (hMA i)
    let n : ℕ := d 0 + 2 * d 1 + 4 * d 2 + 8 * d 3
    have hn : n < 16 := by have := hle 0; have := hle 1; have := hle 2; have := hle 3; omega
    refine ⟨⟨n, hn⟩, ?_⟩
    ext i
    rw [maskToFinsupp_apply]
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    have hbit : ∀ a b c e : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 → e ≤ 1 → ∀ k : Fin 4,
        (if ((a + 2 * b + 4 * c + 8 * e) >>> k.1) % 2 = 1 then 1 else 0) =
          match k with | 0 => a | 1 => b | 2 => c | 3 => e := by
      intro a b c e ha hb hc he k
      interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases e <;>
        fin_cases k <;> decide
    have hbi := hbit (d 0) (d 1) (d 2) (d 3) h0 h1 h2 h3 i
    fin_cases i <;> simpa [n] using hbi
  have hinj : Function.Injective maskToFinsupp := by
    intro a b hab
    have h0 := congrFun (congrArg DFunLike.coe hab) 0
    have h1 := congrFun (congrArg DFunLike.coe hab) 1
    have h2 := congrFun (congrArg DFunLike.coe hab) 2
    have h3 := congrFun (congrArg DFunLike.coe hab) 3
    simp only [maskToFinsupp_apply] at h0 h1 h2 h3
    have hdec : ∀ x y : Fin 16,
        (if (x.1 >>> (0 : Fin 4).1) % 2 = 1 then 1 else 0) = (if (y.1 >>> (0 : Fin 4).1) % 2 = 1 then 1 else 0) →
        (if (x.1 >>> (1 : Fin 4).1) % 2 = 1 then 1 else 0) = (if (y.1 >>> (1 : Fin 4).1) % 2 = 1 then 1 else 0) →
        (if (x.1 >>> (2 : Fin 4).1) % 2 = 1 then 1 else 0) = (if (y.1 >>> (2 : Fin 4).1) % 2 = 1 then 1 else 0) →
        (if (x.1 >>> (3 : Fin 4).1) % 2 = 1 then 1 else 0) = (if (y.1 >>> (3 : Fin 4).1) % 2 = 1 then 1 else 0) →
        x = y := by decide
    exact hdec a b h0 h1 h2 h3
  have hmon (m : Fin 16) :
      monomial (maskToFinsupp m) (F.coeff (maskToFinsupp m)) =
        C (F.coeff (maskToFinsupp m)) *
          ∏ i : Fin 4, if (m.1 >>> i.1) % 2 = 1 then X i else 1 := by
    rw [monomial_eq]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [maskToFinsupp_apply]
    split_ifs <;> simp
  have hsub : F.support ⊆ Finset.image maskToFinsupp Finset.univ := fun d hd ↦ by
    obtain ⟨m, hm⟩ := hsupp d hd
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩
  conv_lhs => rw [F.as_sum]
  rw [Finset.sum_subset hsub (fun d _ hnot ↦ by rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero])]
  rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  exact Finset.sum_congr rfl fun m _ ↦ hmon m

private theorem coeff_poly4 (a0 a1 a2 a3 a4 : R) :
    (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2 +
      Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a4 * Polynomial.X ^ 4).coeff 0 = a0 ∧
    (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2 +
      Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a4 * Polynomial.X ^ 4).coeff 1 = a1 ∧
    (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2 +
      Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a4 * Polynomial.X ^ 4).coeff 2 = a2 ∧
    (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2 +
      Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a4 * Polynomial.X ^ 4).coeff 3 = a3 ∧
    (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2 +
      Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a4 * Polynomial.X ^ 4).coeff 4 = a4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]

/-- **Exact 2D Specht Basis Theorem (`eq_specht_of_shift_order_ge_two`):**
For ANY multiaffine polynomial `F : MvPolynomial (Fin 4) R` (over ANY commutative ring `R`),
if `F` vanishes on the diagonal `u₀ = u₁ = u₂ = u₃ = x` AND ALL FOUR first-order partial
derivatives `pderiv i F` vanish on `u₀ = u₁ = u₂ = u₃ = x` (as polynomials in `x`), then:
`F = C c₁ * (X 0 - X 1) * (X 2 - X 3) + C c₂ * (X 0 - X 2) * (X 1 - X 3)`
for explicit coefficients `c₁, c₂ : R`! -/
theorem eq_specht_of_shift_order_ge_two (F : MvPolynomial (Fin 4) R)
    (hMA : ∀ i : Fin 4, F.degreeOf i ≤ 1)
    (h0 : aeval (fun _ : Fin 4 ↦ (Polynomial.X : Polynomial R)) F = 0)
    (h1 : ∀ i : Fin 4, aeval (fun _ : Fin 4 ↦ (Polynomial.X : Polynomial R)) (pderiv i F) = 0) :
    ∃ c₁ c₂ : R,
      F = C c₁ * (X 0 - X 1) * (X 2 - X 3) + C c₂ * (X 0 - X 2) * (X 1 - X 3) := by
  have hF := eval_mask_eq F hMA
  let c : Fin 16 → R := fun m ↦ F.coeff (maskToFinsupp m)
  have hF_exp : F =
      C (c 0) +
      C (c 1) * X 0 + C (c 2) * X 1 + C (c 4) * X 2 + C (c 8) * X 3 +
      C (c 3) * X 0 * X 1 + C (c 5) * X 0 * X 2 + C (c 9) * X 0 * X 3 +
      C (c 6) * X 1 * X 2 + C (c 10) * X 1 * X 3 + C (c 12) * X 2 * X 3 +
      C (c 7) * X 0 * X 1 * X 2 + C (c 11) * X 0 * X 1 * X 3 +
      C (c 13) * X 0 * X 2 * X 3 + C (c 14) * X 1 * X 2 * X 3 +
      C (c 15) * X 0 * X 1 * X 2 * X 3 := by
    rw [hF]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_four, c]
    norm_num [Fin.val_zero, Fin.val_succ]
    ring
  have hev0 :
      Polynomial.C (c 0) +
      Polynomial.C (c 1 + c 2 + c 4 + c 8) * Polynomial.X +
      Polynomial.C (c 3 + c 5 + c 9 + c 6 + c 10 + c 12) * Polynomial.X ^ 2 +
      Polynomial.C (c 7 + c 11 + c 13 + c 14) * Polynomial.X ^ 3 +
      Polynomial.C (c 15) * Polynomial.X ^ 4 = 0 := by
    rw [← h0, hF_exp]; simp only [map_add, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq]; ring
  have hev_pd0 :
      Polynomial.C (c 1) +
      Polynomial.C (c 3 + c 5 + c 9) * Polynomial.X +
      Polynomial.C (c 7 + c 11 + c 13) * Polynomial.X ^ 2 +
      Polynomial.C (c 15) * Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 4 = 0 := by
    rw [← h1 0, hF_exp]
    simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, Fin.isValue,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one,
      map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq, Polynomial.C_0, zero_mul]
    ring
  have hev_pd1 :
      Polynomial.C (c 2) +
      Polynomial.C (c 3 + c 6 + c 10) * Polynomial.X +
      Polynomial.C (c 7 + c 11 + c 14) * Polynomial.X ^ 2 +
      Polynomial.C (c 15) * Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 4 = 0 := by
    rw [← h1 1, hF_exp]
    simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, Fin.isValue,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one,
      map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq, Polynomial.C_0, zero_mul]
    ring
  have hev_pd2 :
      Polynomial.C (c 4) +
      Polynomial.C (c 5 + c 6 + c 12) * Polynomial.X +
      Polynomial.C (c 7 + c 13 + c 14) * Polynomial.X ^ 2 +
      Polynomial.C (c 15) * Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 4 = 0 := by
    rw [← h1 2, hF_exp]
    simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, Fin.isValue,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one,
      map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq, Polynomial.C_0, zero_mul]
    ring
  have hev_pd3 :
      Polynomial.C (c 8) +
      Polynomial.C (c 9 + c 10 + c 12) * Polynomial.X +
      Polynomial.C (c 11 + c 13 + c 14) * Polynomial.X ^ 2 +
      Polynomial.C (c 15) * Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 4 = 0 := by
    rw [← h1 3, hF_exp]
    simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, Fin.isValue,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one,
      map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq, Polynomial.C_0, zero_mul]
    ring
  have h0c := coeff_poly4 (c 0) (c 1 + c 2 + c 4 + c 8) (c 3 + c 5 + c 9 + c 6 + c 10 + c 12)
    (c 7 + c 11 + c 13 + c 14) (c 15)
  have hp0c := coeff_poly4 (c 1) (c 3 + c 5 + c 9) (c 7 + c 11 + c 13) (c 15) 0
  have hp1c := coeff_poly4 (c 2) (c 3 + c 6 + c 10) (c 7 + c 11 + c 14) (c 15) 0
  have hp2c := coeff_poly4 (c 4) (c 5 + c 6 + c 12) (c 7 + c 13 + c 14) (c 15) 0
  have hp3c := coeff_poly4 (c 8) (c 9 + c 10 + c 12) (c 11 + c 13 + c 14) (c 15) 0
  have hc0 : c 0 = 0 := by rw [← h0c.1, hev0, Polynomial.coeff_zero]
  have hs2_all : c 3 + c 5 + c 9 + c 6 + c 10 + c 12 = 0 := by rw [← h0c.2.2.1, hev0, Polynomial.coeff_zero]
  have hs3 : c 7 + c 11 + c 13 + c 14 = 0 := by rw [← h0c.2.2.2.1, hev0, Polynomial.coeff_zero]
  have hc15 : c 15 = 0 := by rw [← h0c.2.2.2.2, hev0, Polynomial.coeff_zero]
  have hc1 : c 1 = 0 := by rw [← hp0c.1, hev_pd0, Polynomial.coeff_zero]
  have hs2_0 : c 3 + c 5 + c 9 = 0 := by rw [← hp0c.2.1, hev_pd0, Polynomial.coeff_zero]
  have hs3_0 : c 7 + c 11 + c 13 = 0 := by rw [← hp0c.2.2.1, hev_pd0, Polynomial.coeff_zero]
  have hc2 : c 2 = 0 := by rw [← hp1c.1, hev_pd1, Polynomial.coeff_zero]
  have hs2_1 : c 3 + c 6 + c 10 = 0 := by rw [← hp1c.2.1, hev_pd1, Polynomial.coeff_zero]
  have hs3_1 : c 7 + c 11 + c 14 = 0 := by rw [← hp1c.2.2.1, hev_pd1, Polynomial.coeff_zero]
  have hc4 : c 4 = 0 := by rw [← hp2c.1, hev_pd2, Polynomial.coeff_zero]
  have hs2_2 : c 5 + c 6 + c 12 = 0 := by rw [← hp2c.2.1, hev_pd2, Polynomial.coeff_zero]
  have hs3_2 : c 7 + c 13 + c 14 = 0 := by rw [← hp2c.2.2.1, hev_pd2, Polynomial.coeff_zero]
  have hc8 : c 8 = 0 := by rw [← hp3c.1, hev_pd3, Polynomial.coeff_zero]
  have hs3_3 : c 11 + c 13 + c 14 = 0 := by rw [← hp3c.2.2.1, hev_pd3, Polynomial.coeff_zero]
  have hc14 : c 14 = 0 := by linear_combination hs3 - hs3_0
  have hc13 : c 13 = 0 := by linear_combination hs3 - hs3_1
  have hc11 : c 11 = 0 := by linear_combination hs3 - hs3_2
  have hc7 : c 7 = 0 := by linear_combination hs3 - hs3_3
  have hc12_eq : c 12 = c 3 := by linear_combination hs2_all - hs2_0 - hs2_1
  have hc10_eq : c 10 = c 5 := by linear_combination hs2_all - hs2_0 - hs2_2
  have hc6_eq : c 6 = -c 3 - c 5 := by linear_combination hs2_1 - hc10_eq
  have hc9_eq : c 9 = -c 3 - c 5 := by linear_combination hs2_0
  refine ⟨c 5, c 3, ?_⟩
  rw [hF_exp, hc0, hc1, hc2, hc4, hc8, hc7, hc11, hc13, hc14, hc15, hc12_eq, hc10_eq, hc6_eq, hc9_eq]
  simp only [map_zero, map_neg, map_sub, map_add]
  ring

end ShiftVanish4

end IntegrableSystems.BHCC.GlobalO1LevelInf
