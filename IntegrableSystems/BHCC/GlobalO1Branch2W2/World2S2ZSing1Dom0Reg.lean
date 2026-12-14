/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0Minors

/-!
# `O1SingCell1` (`Dom = ∅`): Theorem 3 — Regular & Reciprocal-Polar Reduced Ratios (`World2S2ZSing1Dom0Reg`)

Formalizes **Theorem 3** (Astra §5, `06_regular_jets.py`, `regular_*.json`): for any regular or
reciprocal-polar reduced ratio `R = -b/a` (or `-a/b`) on `w02` or `core`, the exact Order-1,
Order-2, and Order-3 formal-jet equations on the active non-dead faces force the entire
inactive-lag lower Hessian `(H₄₅, H₄₆, H₅₆)` to vanish identically (contradicting `H ≢ 0`).

1. **Formal 3-Jet & Coefficient Infrastructure (`RegJetSetup`):**
   - `jacLin`, `lowerQuad`, `upperQuad`, `quadPoly`, `exists_quadPoly_of_isHomogeneous_two`, `pderiv_quadPoly`.
   - Exact coefficient extraction for arbitrary unrestricted homogeneous quadratic `R₂` and
     completely arbitrary `R₃ : MvPolynomial (Fin 7) K` (`coeff_aeval_eq_zero_of_var_absent`
     kills `R₃` identically in every witness monomial with zero Gröbner basis needed!).
   - Power-series 3-jet bridge (`order2_eq_of_ser_eq`, `order3_diff_eq_of_ser_eq`): proves the
     exact third-jet cancellation `C_c(n)_4 - C_d(n)_4 = 0` for all `c, d ∈ {1, 2, 3}` (faces 2, 3, 4)
     because `upSolveFace 1 0 = upSolveFace 2 0 = upSolveFace 3 0 = 0` (`z₁`).
2. **Order-1 Leading Form Uniqueness (`Order1LeadingForm`):**
   - Using `closure_p0_face4` from `World2S2ZSing1Dom0Minors`: face 4 non-dead forces any
     invariant leading polynomial into `K[l₁]` (`∀ i ≠ 4, i ∉ P.vars`).
3. **All 5 Exact Order-2 / Order-3 Kill Theorems (Astra §5 Table):**
   - `reg_w02_faces34_kills_hess`: `w02`, faces `{3, 4}` (Order 2 + 1 Order-3 monomial `[3, 5, 8]`).
   - `reg_core_faces234_kills_hess`: `core`, faces `{2, 3, 4}` (Order 2 + 1, 1, and 3 Order-3 monomials).
   - `reg_core_faces34_h02zero_kills_hess`: `core`, faces `{3, 4}`, `H₄₅ + H₅₆ = 0` (Order 2 + 1 and 2 Order-3 monomials).
   - `reg_core_df4b_kills_hess`: `core`, `DF-4 (3b)`, `dead = {w₀₂, l₃}`, `allowed = {s₀, w₀₁, l₁}` (1 Order-2 monomial `[7, 10]`).
   - `reg_core_df4d_kills_hess`: `core`, `DF-4 (3d)`, `dead = {w₀₁, w₀₂, l₃}`, `allowed = {s₀, w₀₃, l₁, l₂}` (Order 2 + 1 Order-3 monomial `[7, 9, 10]`).
   - `theorem3_reg_kills_hess`: Master dispatcher combining all 5 cases.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC.RegCascade

/-! ## Section 1. Linear Pullback, Lower Quadratic Jet, Unrestricted `R₂`, and Exact Coefficients -/

section RegJetSetup

variable {K : Type*} [Field K]

/-- Linear pullback map `i ↦ ∑ j, M i j · X j` associated to an `m × n` Jacobian matrix `M`. -/
def jacLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (i : Fin m) : MvPolynomial (Fin n) K :=
  ∑ j : Fin n, C (M i j) * X j

private theorem C_mul_X_mul_X_eq_mon {σ : Type*} (c : K) (u v : σ) :
    C c * (X u : MvPolynomial σ K) * X v =
      monomial (Finsupp.single u 1 + Finsupp.single v 1) c := by
  rw [mul_assoc, X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]

private theorem C_mul_X_sq_eq_mon {σ : Type*} (c : K) (u : σ) :
    C c * (X u : MvPolynomial σ K) ^ 2 =
      monomial (Finsupp.single u 1 + Finsupp.single u 1) c := by
  rw [sq, ← mul_assoc, C_mul_X_mul_X_eq_mon]

/-- Quadratic lower-face Taylor form `Q_m(n) = (1/2) (L_m n)ᵀ H (L_m n)` on `D0` (`Fin 11`),
for a symmetric 7×7 lower Hessian `H : Fin 7 → Fin 7 → K`. -/
def lowerQuad (H : Fin 7 → Fin 7 → K) (m : Fin 4) : MvPolynomial (Fin 11) K :=
  ∑ i : Fin 7, ∑ j : Fin 7,
    if i < j then C (H i j) * X (lowVarIdx m i) * X (lowVarIdx m j)
    else if i = j then C (H i i / 2) * X (lowVarIdx m i) ^ 2
    else 0

/-- Upper-face quadratic Taylor jet `Q_c(n)` on `Fam0` (`Fin 7`): zero on direct weight-≤ 2
coordinates `i < 4`, and `lowerQuad H (upSolveFace c k)` on lag slot `Fin.natAdd 4 k`. -/
def upperQuad (H : Fin 7 → Fin 7 → K) (c : Fin 4) (i : Fin 7) : MvPolynomial (Fin 11) K :=
  match i with
  | 0 | 1 | 2 | 3 => 0
  | 4 => lowerQuad H (upSolveFace c 0)
  | 5 => lowerQuad H (upSolveFace c 1)
  | 6 => lowerQuad H (upSolveFace c 2)

/-- Canonical symmetric representation of an unrestricted homogeneous quadratic polynomial on `Fin 7`. -/
def quadPoly (r2 : Fin 7 → Fin 7 → K) : MvPolynomial (Fin 7) K :=
  ∑ i : Fin 7, ∑ j : Fin 7,
    if i < j then C (r2 i j) * X i * X j
    else if i = j then C (r2 i i) * X i ^ 2
    else 0

/-- Every homogeneous degree-2 polynomial `R₂ : MvPolynomial (Fin 7) K` is represented as `quadPoly r2`
for a symmetric coefficient matrix `r2 : Fin 7 → Fin 7 → K` (with `r2 i j = 0` whenever either
`i` or `j` does not occur in `R₂.vars`). -/
theorem exists_quadPoly_of_isHomogeneous_two (R₂ : MvPolynomial (Fin 7) K)
    (hR2 : R₂.IsHomogeneous 2) :
    ∃ r2 : Fin 7 → Fin 7 → K,
      (∀ i j, r2 i j = r2 j i) ∧
      (∀ i j, (i ∉ R₂.vars ∨ j ∉ R₂.vars) → r2 i j = 0) ∧
      R₂ = quadPoly r2 := by
  let r2 : Fin 7 → Fin 7 → K := fun i j ↦ R₂.coeff (Finsupp.single i 1 + Finsupp.single j 1)
  have hsym : ∀ i j, r2 i j = r2 j i := fun i j ↦ by
    dsimp only [r2]; rw [add_comm]
  have hvars : ∀ i j, (i ∉ R₂.vars ∨ j ∉ R₂.vars) → r2 i j = 0 := by
    intro i j hij
    dsimp only [r2]
    by_contra hne
    have hmem : Finsupp.single i 1 + Finsupp.single j 1 ∈ R₂.support :=
      MvPolynomial.mem_support_iff.mpr hne
    rcases hij with hi | hj
    · apply hi
      refine (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨_, hmem, ?_⟩
      simp [Finsupp.mem_support_iff]
    · apply hj
      refine (MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨_, hmem, ?_⟩
      simp [Finsupp.mem_support_iff]
  refine ⟨r2, hsym, hvars, ?_⟩
  ext d
  by_cases hd : ∑ i : Fin 7, d i = 2
  · have hex : ∃ a b : Fin 7, a ≤ b ∧ d = Finsupp.single a 1 + Finsupp.single b 1 := by
      have hne0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hd
      obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hne0
      have ha_pos : 1 ≤ d a := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
      by_cases ha2 : d a = 2
      · refine ⟨a, a, le_rfl, ?_⟩
        ext k
        by_cases hka : k = a
        · subst hka; simp [ha2]
        · have hle : d a + d k ≤ ∑ i : Fin 7, d i :=
            Finset.add_le_sum (f := fun i : Fin 7 ↦ d i) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ a) (Finset.mem_univ k) (Ne.symm hka)
          have hk0 : d k = 0 := by omega
          simp [hk0, hka]
      · have ha1 : d a = 1 := by
          have hle : d a ≤ ∑ i : Fin 7, d i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
          omega
        have hex_b : ∃ b : Fin 7, b ≠ a ∧ d b ≠ 0 := by
          by_contra hall; push Not at hall
          have hsum1 : ∑ i : Fin 7, d i = d a :=
            Finset.sum_eq_single a (fun b _ hba ↦ hall b hba) (fun h ↦ absurd (Finset.mem_univ a) h)
          omega
        obtain ⟨b, hba, hb0⟩ := hex_b
        have hle : d a + d b ≤ ∑ i : Fin 7, d i :=
          Finset.add_le_sum (f := fun i : Fin 7 ↦ d i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ a) (Finset.mem_univ b) hba.symm
        have hb1 : d b = 1 := by omega
        have hother : ∀ k : Fin 7, k ≠ a → k ≠ b → d k = 0 := fun k hka hkb ↦ by
          have hsub : ({a, b, k} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
          have hle' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin 7 ↦ d i) hsub
            (fun _ _ _ ↦ Nat.zero_le _)
          have hcard : ∑ i ∈ ({a, b, k} : Finset (Fin 7)), d i = d a + d b + d k := by
            rw [Finset.sum_insert (by simp [hba.symm, hka.symm]),
              Finset.sum_insert (by simp [hkb.symm]), Finset.sum_singleton]; ring
          omega
        have heq_d : d = Finsupp.single a 1 + Finsupp.single b 1 := by
          ext k
          by_cases hka : k = a
          · subst hka; simp [ha1, hba.symm]
          · by_cases hkb : k = b
            · subst hkb; simp [hb1, hba]
            · simp [hother k hka hkb, hka, hkb]
        rcases le_total a b with hab | hba'
        · exact ⟨a, b, hab, heq_d⟩
        · exact ⟨b, a, hba', by rw [add_comm]; exact heq_d⟩
    obtain ⟨a, b, hab, rfl⟩ := hex
    dsimp only [quadPoly]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single a]
    · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single b]
      · rcases eq_or_lt_of_le hab with rfl | hlt
        · simp only [lt_irrefl, ↓reduceIte, r2, C_mul_X_sq_eq_mon, MvPolynomial.coeff_monomial]
        · simp only [hlt, ↓reduceIte, r2, C_mul_X_mul_X_eq_mon, MvPolynomial.coeff_monomial]
      · intro j _ hjb
        by_cases hlt : a < j
        · rw [ite_eq_left hlt, C_mul_X_mul_X_eq_mon, MvPolynomial.coeff_monomial]
          refine ite_eq_right fun h ↦ hjb ?_
          exact Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) (add_left_cancel h)
        · rw [ite_eq_right hlt]
          by_cases heq : a = j
          · subst heq; rw [ite_eq_left rfl, C_mul_X_sq_eq_mon, MvPolynomial.coeff_monomial]
            refine ite_eq_right fun h ↦ hjb ?_
            exact Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) (add_left_cancel h)
          · rw [ite_eq_right heq]; simp
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hlt : i < j
      · rw [ite_eq_left hlt, C_mul_X_mul_X_eq_mon, MvPolynomial.coeff_monomial]
        refine ite_eq_right fun h ↦ ?_
        have h1 := congrFun (congrArg DFunLike.coe h) i
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, ite_eq_right hia.symm] at h1
        have hib : i ≠ b := by
          intro hib; subst hib
          have h2 := congrFun (congrArg DFunLike.coe h) j
          have hja : a ≠ j := fun hja ↦ by subst hja; exact lt_irrefl _ (lt_of_lt_of_le hlt hab)
          have hij : i ≠ j := ne_of_lt hlt
          simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, ite_eq_right hij, ite_eq_right hja] at h2
          omega
        simp only [ite_eq_right hib.symm] at h1
        omega
      · rw [ite_eq_right hlt]
        by_cases heq : i = j
        · subst heq; rw [ite_eq_left rfl, C_mul_X_sq_eq_mon, MvPolynomial.coeff_monomial]
          refine ite_eq_right fun h ↦ ?_
          have h1 := congrFun (congrArg DFunLike.coe h) a
          simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, ite_eq_right hia] at h1
          omega
        · rw [ite_eq_right heq]; simp
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · have hL : R₂.coeff d = 0 := by
      by_contra hne
      have hdeg := hR2 hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
      exact hd hdeg
    have hR : (quadPoly r2).coeff d = 0 := by
      dsimp only [quadPoly]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hlt : i < j
      · rw [ite_eq_left hlt, C_mul_X_mul_X_eq_mon, MvPolynomial.coeff_monomial]
        refine ite_eq_right fun h ↦ hd ?_
        rw [← h]; simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · rw [ite_eq_right hlt]
        by_cases heq : i = j
        · subst heq; rw [ite_eq_left rfl, C_mul_X_sq_eq_mon, MvPolynomial.coeff_monomial]
          refine ite_eq_right fun h ↦ hd ?_
          rw [← h]; simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · rw [ite_eq_right heq]; simp
    rw [hL, hR]

/-- Partial derivative of `quadPoly r2` for symmetric `r2`. -/
theorem pderiv_quadPoly (r2 : Fin 7 → Fin 7 → K) (hsym : ∀ i j, r2 i j = r2 j i) (k : Fin 7) :
    pderiv k (quadPoly r2) =
      ∑ j : Fin 7, C (if j = k then 2 * r2 k k else r2 k j) * X j := by
  dsimp only [quadPoly]
  rw [map_sum]
  have hrow (i : Fin 7) :
      pderiv k (∑ j : Fin 7,
        if i < j then C (r2 i j) * X i * X j
        else if i = j then C (r2 i i) * X i ^ 2
        else 0) =
      if i = k then
        C (2 * r2 k k) * X k + ∑ j : Fin 7, if k < j then C (r2 k j) * X j else 0
      else if i < k then C (r2 i k) * X i
      else 0 := by
    rw [map_sum]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp only [lt_irrefl, ↓reduceIte, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero,
          add_zero, Derivation.leibniz_pow, pderiv_X, Pi.single_eq_same, nsmul_eq_mul, mul_one,
          Nat.cast_ofNat, map_mul, map_ofNat]
        ring
      · refine (Finset.sum_congr rfl (g := fun j : Fin 7 ↦ if i < j then C (r2 i j) * X j else 0) fun j hj ↦ ?_).trans ?_
        · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          by_cases hlt : i < j
          · simp only [hlt, ↓reduceIte, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
              Pi.single_eq_same, Pi.single_eq_of_ne hji, mul_zero, add_zero, mul_one]; ring
          · simp only [hlt, Ne.symm hji, ↓reduceIte, map_zero]
        · rw [Finset.sum_erase_eq_sub (f := fun j : Fin 7 ↦ if i < j then C (r2 i j) * X j else 0) (Finset.mem_univ i),
            ite_eq_right (lt_irrefl i), sub_zero]
    · rw [ite_eq_right hik]
      by_cases hlt : i < k
      · rw [ite_eq_left hlt, Finset.sum_eq_single k]
        · simp only [hlt, ↓reduceIte, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
            Pi.single_eq_same, Pi.single_eq_of_ne hik, mul_zero, add_zero, mul_one]
        · intro j _ hjk
          by_cases h1 : i < j
          · simp only [h1, ↓reduceIte, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
              Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk, mul_zero, add_zero]
          · rw [ite_eq_right h1]
            by_cases h2 : i = j
            · subst h2
              simp only [↓reduceIte, Derivation.leibniz, pderiv_C, Derivation.leibniz_pow,
                pderiv_X, smul_eq_mul, Pi.single_eq_of_ne hik, mul_zero, add_zero, smul_zero]
            · simp only [h2, ↓reduceIte, map_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · rw [ite_eq_right hlt]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h1 : i < j
        · have hjk : j ≠ k := fun h ↦ hlt (h ▸ h1)
          simp only [h1, ↓reduceIte, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
            Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk, mul_zero, add_zero]
        · rw [ite_eq_right h1]
          by_cases h2 : i = j
          · subst h2
            simp only [↓reduceIte, Derivation.leibniz, pderiv_C, Derivation.leibniz_pow,
              pderiv_X, smul_eq_mul, Pi.single_eq_of_ne hik, mul_zero, add_zero, smul_zero]
          · simp only [h2, ↓reduceIte, map_zero]
  simp_rw [hrow]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ite_eq_left rfl]
  have hlt_sum :
      (∑ i ∈ Finset.univ.erase k, if i = k then
          C (2 * r2 k k) * X k + ∑ j : Fin 7, if k < j then C (r2 k j) * X j else 0
        else if i < k then C (r2 i k) * X i else 0) =
      ∑ j : Fin 7, if j < k then C (r2 k j) * X j else 0 := by
    have hsub : (∑ j : Fin 7, if j < k then C (r2 k j) * X j else 0) =
        ∑ j ∈ Finset.univ.erase k, if j < k then C (r2 k j) * X j else 0 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), ite_eq_right (lt_irrefl k), sub_zero]
    rw [hsub]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    rw [ite_eq_right hik]
    by_cases hlt : i < k
    · rw [ite_eq_left hlt, ite_eq_left hlt, hsym i k]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  rw [hlt_sum, add_assoc, ← Finset.sum_add_distrib]
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ite_eq_left rfl]
  congr 1
  have hsub2 : (∑ x : Fin 7, ((if k < x then C (r2 k x) * X x else 0) +
      if x < k then C (r2 k x) * X x else 0)) =
      ∑ x ∈ Finset.univ.erase k, ((if k < x then C (r2 k x) * X x else 0) +
        if x < k then C (r2 k x) * X x else 0) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), ite_eq_right (lt_irrefl k), add_zero, sub_zero]
  rw [hsub2]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  rw [ite_eq_right hjk]
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [ite_eq_right (not_lt.mpr (le_of_lt hlt)), ite_eq_left hlt, zero_add]
  · rw [ite_eq_left hgt, ite_eq_right (not_lt.mpr (le_of_lt hgt)), add_zero]

/-- **One-Line `R₃`-Annihilation Lemma:** If source variable `j` does not occur in any `f i`,
then every monomial `m` involving `j` (`m j ≠ 0`) has coefficient `0` in `aeval f P`, for
**completely arbitrary** `P : MvPolynomial σ K`! -/
theorem coeff_aeval_eq_zero_of_var_absent {σ τ : Type*} [DecidableEq τ]
    (f : σ → MvPolynomial τ K) (P : MvPolynomial σ K) (j : τ)
    (habs : ∀ i : σ, j ∉ (f i).vars) (m : τ →₀ ℕ) (hm : m j ≠ 0) :
    (MvPolynomial.aeval f P).coeff m = 0 := by
  have hnot : j ∉ (MvPolynomial.aeval f P).vars := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add]
      intro hmem
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hmem) with h | h
      · exact hp h
      · exact hq h
    | mul_X p i ih =>
      rw [map_mul, aeval_X]
      intro hmem
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hmem) with h | h
      · exact ih h
      · exact habs i h
  by_contra hne
  exact hnot ((MvPolynomial.mem_vars_iff_mem_support j).mpr
    ⟨m, MvPolynomial.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hm⟩)

/-- Helper: `j` is absent from `jacLin M i` whenever column `j` of `M` is identically zero. -/
theorem var_absent_jacLin_of_col_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (j : Fin n)
    (hcol : ∀ i : Fin m, M i j = 0) (i : Fin m) :
    j ∉ (jacLin M i).vars := by
  intro hmem
  dsimp only [jacLin] at hmem
  have hsub := MvPolynomial.vars_sum_subset (Finset.univ) (fun k : Fin n ↦ C (M i k) * X k) hmem
  rw [Finset.mem_biUnion] at hsub
  obtain ⟨k, _, hk⟩ := hsub
  by_cases hkj : k = j
  · subst hkj; rw [hcol i, map_zero, zero_mul] at hk
    simp at hk
  · have hsub2 := MvPolynomial.vars_mul (C (M i k)) (X k) hk
    rw [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X, Finset.mem_singleton] at hsub2
    exact hkj hsub2.symm

/-- Exact monomial `single a 1 + single b 1` (`a ≠ b`) coefficient of `lowerQuad H m`. -/
theorem coeff_lowerQuad_ne (H : Fin 7 → Fin 7 → K) (hSym : ∀ i j, H i j = H j i)
    (m : Fin 4) {a b : Fin 11} (hab : a ≠ b) :
    (lowerQuad H m).coeff (Finsupp.single a 1 + Finsupp.single b 1) =
      match lowVarSlot m a, lowVarSlot m b with
      | some i, some j => H i j
      | _, _ => 0 := by
  dsimp only [lowerQuad]
  have hterm (i j : Fin 7) :
      (if i < j then C (H i j) * X (lowVarIdx m i) * X (lowVarIdx m j)
       else if i = j then C (H i i / 2) * X (lowVarIdx m i) ^ 2
       else 0).coeff (Finsupp.single a 1 + Finsupp.single b 1) =
      if i < j ∧ ((lowVarIdx m i = a ∧ lowVarIdx m j = b) ∨ (lowVarIdx m i = b ∧ lowVarIdx m j = a))
      then H i j else 0 := by
    by_cases hlt : i < j
    · rw [ite_eq_left hlt, C_mul_X_mul_X_eq_mon, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.single (lowVarIdx m i) 1 + Finsupp.single (lowVarIdx m j) 1 =
          Finsupp.single a 1 + Finsupp.single b 1 ↔
          (lowVarIdx m i = a ∧ lowVarIdx m j = b) ∨ (lowVarIdx m i = b ∧ lowVarIdx m j = a) := by
        constructor
        · intro h
          have ha := congrFun (congrArg DFunLike.coe h) a
          have hb := congrFun (congrArg DFunLike.coe h) b
          simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, ite_eq_right hab, ite_eq_right hab.symm] at ha hb
          by_cases hia : lowVarIdx m i = a
          · left; refine ⟨hia, ?_⟩
            by_contra hjb
            rw [hia] at hb; simp [hab, hjb] at hb
          · right
            have hja : lowVarIdx m j = a := by
              by_contra hja; simp only [ite_eq_right hia, ite_eq_right hja] at ha; omega
            refine ⟨?_, hja⟩
            by_contra hib
            rw [hja] at hb; simp [hab, hib] at hb
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · rw [add_comm]
      by_cases hc : (lowVarIdx m i = a ∧ lowVarIdx m j = b) ∨ (lowVarIdx m i = b ∧ lowVarIdx m j = a)
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left ⟨hlt, hc⟩]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right (fun h ↦ hc h.2)]
    · rw [ite_eq_right hlt]
      conv_rhs => rw [ite_eq_right (fun h ↦ hlt h.1)]
      by_cases heq : i = j
      · subst heq; rw [ite_eq_left rfl, C_mul_X_sq_eq_mon, MvPolynomial.coeff_monomial]
        refine ite_eq_right fun h ↦ ?_
        have ha := congrFun (congrArg DFunLike.coe h) a
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, ite_eq_right hab.symm] at ha
        split_ifs at ha
        omega
      · rw [ite_eq_right heq]; simp
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, hterm]
  cases ha : lowVarSlot m a with
  | none =>
    have hall := (lowVarSlot_eq_none_iff m a).mp ha
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    refine ite_eq_right fun ⟨_, h⟩ ↦ ?_
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hall i h1
    · exact hall j h2
  | some ia =>
    have hia := (lowVarSlot_eq_some_iff m a ia).mp ha
    cases hb : lowVarSlot m b with
    | none =>
      have hall := (lowVarSlot_eq_none_iff m b).mp hb
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      refine ite_eq_right fun ⟨_, h⟩ ↦ ?_
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hall j h2
      · exact hall i h1
    | some ib =>
      have hib := (lowVarSlot_eq_some_iff m b ib).mp hb
      have hne_i : ia ≠ ib := fun h ↦ hab (hia.symm.trans (h ▸ hib))
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · rw [Finset.sum_eq_single ia]
        · rw [Finset.sum_eq_single ib]
          · exact ite_eq_left ⟨hlt, Or.inl ⟨hia, hib⟩⟩
          · intro j _ hjb
            refine ite_eq_right fun ⟨_, h⟩ ↦ ?_
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hjb (lowVarIdx_injective m (h2.trans hib.symm))
            · exact hab (hia.symm.trans h1)
          · intro h; exact absurd (Finset.mem_univ ib) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ ?_
          rcases h2 with ⟨h3, _⟩ | ⟨h3, h4⟩
          · exact hi (lowVarIdx_injective m (h3.trans hia.symm))
          · have hi' : i = ib := lowVarIdx_injective m (h3.trans hib.symm)
            have hj' : j = ia := lowVarIdx_injective m (h4.trans hia.symm)
            subst hi'; subst hj'; exact lt_asymm hlt h1
        · intro h; exact absurd (Finset.mem_univ ia) h
      · rw [Finset.sum_eq_single ib]
        · rw [Finset.sum_eq_single ia]
          · rw [ite_eq_left ⟨hgt, Or.inr ⟨hib, hia⟩⟩, hSym ib ia]
          · intro j _ hja
            refine ite_eq_right fun ⟨_, h⟩ ↦ ?_
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hab (h1.symm.trans hib)
            · exact hja (lowVarIdx_injective m (h2.trans hia.symm))
          · intro h; exact absurd (Finset.mem_univ ia) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ ?_
          rcases h2 with ⟨h3, h4⟩ | ⟨h3, _⟩
          · have hi' : i = ia := lowVarIdx_injective m (h3.trans hia.symm)
            have hj' : j = ib := lowVarIdx_injective m (h4.trans hib.symm)
            subst hi'; subst hj'; exact lt_asymm hgt h1
          · exact hi (lowVarIdx_injective m (h3.trans hib.symm))
        · intro h; exact absurd (Finset.mem_univ ib) h

/-- Exact monomial `single a 2` coefficient of `lowerQuad H m`. -/
theorem coeff_lowerQuad_sq (H : Fin 7 → Fin 7 → K) (m : Fin 4) (a : Fin 11) :
    (lowerQuad H m).coeff (Finsupp.single a 2) =
      match lowVarSlot m a with
      | some i => H i i / 2
      | none => 0 := by
  dsimp only [lowerQuad]
  have hterm (i j : Fin 7) :
      (if i < j then C (H i j) * X (lowVarIdx m i) * X (lowVarIdx m j)
       else if i = j then C (H i i / 2) * X (lowVarIdx m i) ^ 2
       else 0).coeff (Finsupp.single a 2) =
      if i = j ∧ lowVarIdx m i = a then H i i / 2 else 0 := by
    by_cases hlt : i < j
    · rw [ite_eq_left hlt, C_mul_X_mul_X_eq_mon, MvPolynomial.coeff_monomial]
      conv_rhs => rw [ite_eq_right (fun h ↦ (ne_of_lt hlt) h.1)]
      refine ite_eq_right fun h ↦ ?_
      have hij : lowVarIdx m i ≠ lowVarIdx m j := fun h' ↦ (ne_of_lt hlt) (lowVarIdx_injective m h')
      have h1 := congrFun (congrArg DFunLike.coe h) a
      simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at h1
      split_ifs at h1 with c1 c2 <;> first | exact hij (c1.trans c2.symm) | omega
    · rw [ite_eq_right hlt]
      by_cases heq : i = j
      · subst heq
        rw [ite_eq_left rfl, C_mul_X_sq_eq_mon, MvPolynomial.coeff_monomial]
        have h2 : Finsupp.single (lowVarIdx m i) 1 + Finsupp.single (lowVarIdx m i) 1 =
            Finsupp.single (lowVarIdx m i) 2 := by
          ext k; simp [Finsupp.single_apply]; split_ifs <;> omega
        rw [h2]
        by_cases hia : lowVarIdx m i = a
        · rw [hia, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩]
        · have hne : Finsupp.single (lowVarIdx m i) 2 ≠ Finsupp.single a 2 := fun h ↦ hia <| by
            have := congrFun (congrArg DFunLike.coe h) a
            simp [hia] at this
          rw [ite_eq_right hne, ite_eq_right (fun h ↦ hia h.2)]
      · rw [ite_eq_right heq]; conv_rhs => rw [ite_eq_right (fun h ↦ heq h.1)]
        simp
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, hterm]
  cases ha : lowVarSlot m a with
  | none =>
    have hall := (lowVarSlot_eq_none_iff m a).mp ha
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun ⟨_, h⟩ ↦ hall i h
  | some ia =>
    have hia := (lowVarSlot_eq_some_iff m a ia).mp ha
    rw [Finset.sum_eq_single ia]
    · rw [Finset.sum_eq_single ia]
      · exact ite_eq_left ⟨rfl, hia⟩
      · intro j _ hja; exact ite_eq_right fun ⟨h1, _⟩ ↦ hja h1.symm
      · intro h; exact absurd (Finset.mem_univ ia) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun ⟨_, h2⟩ ↦
        hi (lowVarIdx_injective m (h2.trans hia.symm))
    · intro h; exact absurd (Finset.mem_univ ia) h

/-- Exact monomial `single a 1` coefficient of `jacLin M i`. -/
theorem coeff_jacLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (i : Fin m) (a : Fin n) :
    (jacLin M i).coeff (Finsupp.single a 1) = M i a := by
  dsimp only [jacLin]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single a]
  · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
  · intro b _ hba
    rw [MvPolynomial.coeff_C_mul, X, MvPolynomial.coeff_monomial,
      ite_eq_right (fun h ↦ hba <| by
        have := congrFun (congrArg DFunLike.coe h) b
        simp [hba] at this), mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Exact monomial `single a 1 + single b 1` (`a ≠ b`) coefficient of `jacLin M i * jacLin M j`. -/
theorem coeff_jacLin_mul_ne {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (i j : Fin m)
    {a b : Fin n} (hab : a ≠ b) :
    (jacLin M i * jacLin M j).coeff (Finsupp.single a 1 + Finsupp.single b 1) =
      M i a * M j b + M i b * M j a := by
  dsimp only [jacLin]
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm (u v : Fin n) :
      ((C (M i u) * X u) * (C (M j v) * X v)).coeff (Finsupp.single a 1 + Finsupp.single b 1) =
        if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then M i u * M j v else 0 := by
    have heq : (C (M i u) * X u) * (C (M j v) * X v) = C (M i u * M j v) * X u * X v := by
      rw [map_mul]; ring
    rw [heq, C_mul_X_mul_X_eq_mon, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single a 1 + Finsupp.single b 1 ↔
        (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
      constructor
      · intro h
        have ha := congrFun (congrArg DFunLike.coe h) a
        have hb := congrFun (congrArg DFunLike.coe h) b
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, ite_eq_right hab, ite_eq_right hab.symm] at ha hb
        by_cases hua : u = a
        · left; refine ⟨hua, ?_⟩
          by_contra hvb; rw [hua] at hb; simp [hab, hvb] at hb
        · right
          have hva : v = a := by by_contra hva; simp only [ite_eq_right hua, ite_eq_right hva] at ha; omega
          refine ⟨?_, hva⟩
          by_contra hub; rw [hva] at hb; simp [hab, hub] at hb
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · rw [add_comm]
    by_cases hc : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  simp_rw [hterm]
  rw [Finset.sum_eq_add a b hab]
  · congr 1
    · rw [Finset.sum_eq_single b]
      · exact ite_eq_left (Or.inl ⟨rfl, rfl⟩)
      · intro v _ hvb; exact ite_eq_right fun h ↦ by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hvb h2; exact hab h1
      · intro h; exact absurd (Finset.mem_univ b) h
    · rw [Finset.sum_eq_single a]
      · exact ite_eq_left (Or.inr ⟨rfl, rfl⟩)
      · intro v _ hva; exact ite_eq_right fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1.symm; exact hva h2
      · intro h; exact absurd (Finset.mem_univ a) h
  · intro u _ hu
    exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu.1 h1; exact hu.2 h1
  · intro h; exact absurd (Finset.mem_univ a) h
  · intro h; exact absurd (Finset.mem_univ b) h

/-- Exact monomial `single a 2` coefficient of `jacLin M i * jacLin M j`. -/
theorem coeff_jacLin_mul_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (i j : Fin m) (a : Fin n) :
    (jacLin M i * jacLin M j).coeff (Finsupp.single a 2) = M i a * M j a := by
  dsimp only [jacLin]
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm (u v : Fin n) :
      ((C (M i u) * X u) * (C (M j v) * X v)).coeff (Finsupp.single a 2) =
        if u = a ∧ v = a then M i u * M j v else 0 := by
    have heq : (C (M i u) * X u) * (C (M j v) * X v) = C (M i u * M j v) * X u * X v := by
      rw [map_mul]; ring
    rw [heq, C_mul_X_mul_X_eq_mon, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single a 2 ↔ u = a ∧ v = a := by
      constructor
      · intro h
        have ha := congrFun (congrArg DFunLike.coe h) a
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at ha
        split_ifs at ha with c1 c2 <;> first | exact ⟨c1, c2⟩ | omega
      · rintro ⟨rfl, rfl⟩
        ext k; simp [Finsupp.single_apply]; split_ifs <;> omega
    by_cases hc : u = a ∧ v = a
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  simp_rw [hterm]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · exact ite_eq_left ⟨rfl, rfl⟩
    · intro v _ hva; exact ite_eq_right fun h ↦ hva h.2
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro u _ hua
    exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun h ↦ hua h.1
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Exact monomial `single a 1 + single b 1` (`a ≠ b`) coefficient of `aeval (jacLin M) (quadPoly r2)`. -/
theorem coeff_quadPoly_pull_ne (M : Matrix (Fin 7) (Fin 11) K) (r2 : Fin 7 → Fin 7 → K)
    {a b : Fin 11} (hab : a ≠ b) :
    (MvPolynomial.aeval (jacLin M) (quadPoly r2)).coeff (Finsupp.single a 1 + Finsupp.single b 1) =
      ∑ i : Fin 7, ∑ j : Fin 7,
        if i < j then r2 i j * (M i a * M j b + M i b * M j a)
        else if i = j then 2 * r2 i i * (M i a * M i b)
        else 0 := by
  dsimp only [quadPoly]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hlt : i < j
  · rw [ite_eq_left hlt, ite_eq_left hlt, mul_assoc, map_mul, aeval_C, map_mul, aeval_X, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MvPolynomial.coeff_smul,
      smul_eq_mul, coeff_jacLin_mul_ne M i j hab]
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    by_cases heq : i = j
    · subst heq
      rw [ite_eq_left rfl, ite_eq_left rfl, sq, map_mul, aeval_C, map_mul, aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MvPolynomial.coeff_smul,
        smul_eq_mul, coeff_jacLin_mul_ne M i i hab]
      ring
    · rw [ite_eq_right heq, ite_eq_right heq, map_zero]; simp

/-- Exact monomial `single a 2` coefficient of `aeval (jacLin M) (quadPoly r2)`. -/
theorem coeff_quadPoly_pull_sq (M : Matrix (Fin 7) (Fin 11) K) (r2 : Fin 7 → Fin 7 → K) (a : Fin 11) :
    (MvPolynomial.aeval (jacLin M) (quadPoly r2)).coeff (Finsupp.single a 2) =
      ∑ i : Fin 7, ∑ j : Fin 7,
        if i < j then r2 i j * (M i a * M j a)
        else if i = j then r2 i i * (M i a * M i a)
        else 0 := by
  dsimp only [quadPoly]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hlt : i < j
  · rw [ite_eq_left hlt, ite_eq_left hlt, mul_assoc, map_mul, aeval_C, map_mul, aeval_X, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MvPolynomial.coeff_smul,
      smul_eq_mul, coeff_jacLin_mul_sq M i j a]
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    by_cases heq : i = j
    · subst heq
      rw [ite_eq_left rfl, ite_eq_left rfl, sq, map_mul, aeval_C, map_mul, aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, MvPolynomial.coeff_smul,
        smul_eq_mul, coeff_jacLin_mul_sq M i i a]
    · rw [ite_eq_right heq, ite_eq_right heq, map_zero]; simp

/-- Exact monomial `single a 1 + single b 1 + single c 1` (`a, b, c` pairwise distinct) coefficient
of a product of a homogeneous linear form `L` and a polynomial `Q`. -/
theorem coeff_linear_mul_quad_triple {L Q : MvPolynomial (Fin 11) K}
    (hL : L.IsHomogeneous 1) {a b c : Fin 11} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (L * Q).coeff (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) =
      L.coeff (Finsupp.single a 1) * Q.coeff (Finsupp.single b 1 + Finsupp.single c 1) +
      L.coeff (Finsupp.single b 1) * Q.coeff (Finsupp.single a 1 + Finsupp.single c 1) +
      L.coeff (Finsupp.single c 1) * Q.coeff (Finsupp.single a 1 + Finsupp.single b 1) := by
  let m := Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1
  rw [MvPolynomial.coeff_mul]
  let S : Finset ((Fin 11 →₀ ℕ) × (Fin 11 →₀ ℕ)) :=
    {(Finsupp.single a 1, Finsupp.single b 1 + Finsupp.single c 1),
     (Finsupp.single b 1, Finsupp.single a 1 + Finsupp.single c 1),
     (Finsupp.single c 1, Finsupp.single a 1 + Finsupp.single b 1)}
  have hsub : S ⊆ Finset.antidiagonal m := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_antidiagonal]
    rcases hp with rfl | rfl | rfl <;> dsimp only [m] <;> abel
  rw [← Finset.sum_subset hsub]
  · have hne1 : (Finsupp.single a 1, Finsupp.single b 1 + Finsupp.single c 1) ≠
        (Finsupp.single b 1, Finsupp.single a 1 + Finsupp.single c 1) := fun h ↦ hab <| by
      have := congrFun (congrArg DFunLike.coe (Prod.mk.inj h).1) a
      simp [hab] at this
    have hne2 : (Finsupp.single a 1, Finsupp.single b 1 + Finsupp.single c 1) ≠
        (Finsupp.single c 1, Finsupp.single a 1 + Finsupp.single b 1) := fun h ↦ hac <| by
      have := congrFun (congrArg DFunLike.coe (Prod.mk.inj h).1) a
      simp [hac] at this
    have hne3 : (Finsupp.single b 1, Finsupp.single a 1 + Finsupp.single c 1) ≠
        (Finsupp.single c 1, Finsupp.single a 1 + Finsupp.single b 1) := fun h ↦ hbc <| by
      have := congrFun (congrArg DFunLike.coe (Prod.mk.inj h).1) b
      simp [hbc] at this
    have hnot1 : (Finsupp.single a 1, Finsupp.single b 1 + Finsupp.single c 1) ∉
        ({(Finsupp.single b 1, Finsupp.single a 1 + Finsupp.single c 1),
          (Finsupp.single c 1, Finsupp.single a 1 + Finsupp.single b 1)} :
          Finset ((Fin 11 →₀ ℕ) × (Fin 11 →₀ ℕ))) := by
      simp [hne1, hne2]
    have hnot2 : (Finsupp.single b 1, Finsupp.single a 1 + Finsupp.single c 1) ∉
        ({(Finsupp.single c 1, Finsupp.single a 1 + Finsupp.single b 1)} :
          Finset ((Fin 11 →₀ ℕ) × (Fin 11 →₀ ℕ))) := by
      simp [hne3]
    dsimp only [S]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    ring
  · intro p hp hnot
    by_cases hLp : L.coeff p.1 = 0
    · rw [hLp, zero_mul]
    · exfalso; apply hnot
      have hdeg := hL hLp
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
      have hne0 : p.1 ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
      obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hne0
      have hk1 : p.1 k = 1 := by
        have hpos : 1 ≤ p.1 k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
        have hle : p.1 k ≤ ∑ i : Fin 11, p.1 i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
        omega
      have hp1 : p.1 = Finsupp.single k 1 := by
        ext i
        by_cases hik : i = k
        · subst hik; simp [hk1]
        · have hle := Finset.add_le_sum (f := fun j : Fin 11 ↦ p.1 j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ k) (Finset.mem_univ i) (Ne.symm hik)
          have hi0 : p.1 i = 0 := by omega
          simp [hi0, hik]
      have hadd := Finset.mem_antidiagonal.mp hp
      have hmk : m k ≥ 1 := by
        have := congrFun (congrArg DFunLike.coe hadd) k
        simp only [Finsupp.add_apply, hp1, Finsupp.single_eq_same] at this
        omega
      have hcases : k = a ∨ k = b ∨ k = c := by
        by_contra hnone; push Not at hnone
        have : m k = 0 := by
          dsimp only [m]; simp [Ne.symm hnone.1, Ne.symm hnone.2.1, Ne.symm hnone.2.2]
        omega
      rcases p with ⟨p1, p2⟩; dsimp only at hp1 hadd
      subst hp1
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hcases with hka | hkb | hkc
      · left; refine ⟨by rw [hka], ?_⟩
        have h2 : Finsupp.single a 1 + p2 = Finsupp.single a 1 + (Finsupp.single b 1 + Finsupp.single c 1) := by
          rw [← hka, hadd]; dsimp only [m]; rw [hka]; abel
        exact add_left_cancel h2
      · right; left; refine ⟨by rw [hkb], ?_⟩
        have h2 : Finsupp.single b 1 + p2 = Finsupp.single b 1 + (Finsupp.single a 1 + Finsupp.single c 1) := by
          rw [← hkb, hadd]; dsimp only [m]; rw [hkb]; abel
        exact add_left_cancel h2
      · right; right; refine ⟨by rw [hkc], ?_⟩
        have h2 : Finsupp.single c 1 + p2 = Finsupp.single c 1 + (Finsupp.single a 1 + Finsupp.single b 1) := by
          rw [← hkc, hadd]; dsimp only [m]; rw [hkc]; abel
        exact add_left_cancel h2

/-- `aeval (jacLin M) (pderiv k (quadPoly r2))` is homogeneous of degree 1. -/
theorem isHomogeneous_pderiv_quadPoly_pull (M : Matrix (Fin 7) (Fin 11) K)
    (r2 : Fin 7 → Fin 7 → K) (hsym : ∀ i j, r2 i j = r2 j i) (k : Fin 7) :
    (MvPolynomial.aeval (jacLin M) (pderiv k (quadPoly r2))).IsHomogeneous 1 := by
  have hC (r : K) : (C r : MvPolynomial (Fin 11) K).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 11) r
  have hjac (j : Fin 7) : (jacLin M j).IsHomogeneous 1 := by
    dsimp only [jacLin]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦ ?_
    simpa using (hC (M j a)).mul (MvPolynomial.isHomogeneous_X K a)
  rw [pderiv_quadPoly r2 hsym k, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_eq_C_mul]
  simpa using (hC (if j = k then 2 * r2 k k else r2 k j)).mul (hjac j)

/-- Exact coefficient of `X a` in `aeval (jacLin M) (pderiv k (quadPoly r2))`. -/
theorem coeff_pderiv_quadPoly_pull (M : Matrix (Fin 7) (Fin 11) K)
    (r2 : Fin 7 → Fin 7 → K) (hsym : ∀ i j, r2 i j = r2 j i) (k : Fin 7) (a : Fin 11) :
    (MvPolynomial.aeval (jacLin M) (pderiv k (quadPoly r2))).coeff (Finsupp.single a 1) =
      ∑ j : Fin 7, (if j = k then 2 * r2 k k else r2 k j) * M j a := by
  rw [pderiv_quadPoly r2 hsym k, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    MvPolynomial.coeff_smul, smul_eq_mul, coeff_jacLin]

/-! ### 1.2 Formal Power-Series 3-Jet Bridge (Exact Third-Jet Cancellation!) -/

theorem coeff_two_aeval_quadPoly_ser {F : Fin 7 → Ser (Fin 11) K}
    (hF0 : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (r2 : Fin 7 → Fin 7 → K) :
    PowerSeries.coeff 2 (MvPolynomial.aeval F (quadPoly r2)) =
      MvPolynomial.aeval (fun i ↦ PowerSeries.coeff 1 (F i)) (quadPoly r2) := by
  have hmul2 (u v : Ser (Fin 11) K) (hu : PowerSeries.constantCoeff u = 0)
      (hv : PowerSeries.constantCoeff v = 0) :
      PowerSeries.coeff 2 (u * v) = PowerSeries.coeff 1 u * PowerSeries.coeff 1 v := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ PowerSeries.coeff a u * PowerSeries.coeff b v)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, Nat.reduceSub,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, hv]
    ring
  have hcoeff_alg (r : K) (u : Ser (Fin 11) K) (d : ℕ) :
      PowerSeries.coeff d (algebraMap K (Ser (Fin 11) K) r * u) = C r * PowerSeries.coeff d u := by
    have halg : algebraMap K (Ser (Fin 11) K) r = PowerSeries.C (C r) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (Ser (Fin 11) K)]; rfl
    rw [halg, PowerSeries.coeff_C_mul]
  dsimp only [quadPoly]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hlt : i < j
  · rw [ite_eq_left hlt, mul_assoc, map_mul (MvPolynomial.aeval F), aeval_C,
      map_mul (MvPolynomial.aeval F), aeval_X, aeval_X,
      map_mul (MvPolynomial.aeval (fun k ↦ PowerSeries.coeff 1 (F k))), aeval_C,
      map_mul (MvPolynomial.aeval (fun k ↦ PowerSeries.coeff 1 (F k))), aeval_X, aeval_X,
      hcoeff_alg, hmul2 _ _ (hF0 i) (hF0 j), algebraMap_eq]
  · rw [ite_eq_right hlt]
    by_cases heq : i = j
    · subst heq
      rw [ite_eq_left rfl, sq, map_mul (MvPolynomial.aeval F), aeval_C,
        map_mul (MvPolynomial.aeval F), aeval_X,
        map_mul (MvPolynomial.aeval (fun k ↦ PowerSeries.coeff 1 (F k))), aeval_C,
        map_mul (MvPolynomial.aeval (fun k ↦ PowerSeries.coeff 1 (F k))), aeval_X,
        hcoeff_alg, hmul2 _ _ (hF0 i) (hF0 i), algebraMap_eq]
    · rw [ite_eq_right heq]; simp

theorem coeff_three_aeval_quadPoly_ser {F : Fin 7 → Ser (Fin 11) K}
    (hF0 : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (r2 : Fin 7 → Fin 7 → K) (hsym : ∀ i j, r2 i j = r2 j i) :
    PowerSeries.coeff 3 (MvPolynomial.aeval F (quadPoly r2)) =
      ∑ i : Fin 7, MvPolynomial.aeval (fun j ↦ PowerSeries.coeff 1 (F j)) (pderiv i (quadPoly r2)) *
        PowerSeries.coeff 2 (F i) := by
  have hmul3 (u v : Ser (Fin 11) K) (hu : PowerSeries.constantCoeff u = 0)
      (hv : PowerSeries.constantCoeff v = 0) :
      PowerSeries.coeff 3 (u * v) =
        PowerSeries.coeff 1 u * PowerSeries.coeff 2 v +
        PowerSeries.coeff 2 u * PowerSeries.coeff 1 v := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ PowerSeries.coeff a u * PowerSeries.coeff b v)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, Nat.reduceSub,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, hv]
    ring
  have hcoeff_alg (r : K) (u : Ser (Fin 11) K) (d : ℕ) :
      PowerSeries.coeff d (algebraMap K (Ser (Fin 11) K) r * u) = C r * PowerSeries.coeff d u := by
    have halg : algebraMap K (Ser (Fin 11) K) r = PowerSeries.C (C r) := by
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 11) K) (Ser (Fin 11) K)]; rfl
    rw [halg, PowerSeries.coeff_C_mul]
  have hL : PowerSeries.coeff 3 (MvPolynomial.aeval F (quadPoly r2)) =
      ∑ i : Fin 7, ∑ j : Fin 7,
        if i < j then
          C (r2 i j) * (PowerSeries.coeff 1 (F i) * PowerSeries.coeff 2 (F j) +
            PowerSeries.coeff 2 (F i) * PowerSeries.coeff 1 (F j))
        else if i = j then
          C (2 * r2 i i) * (PowerSeries.coeff 1 (F i) * PowerSeries.coeff 2 (F i))
        else 0 := by
    dsimp only [quadPoly]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : i < j
    · simp only [hlt, ↓reduceIte]
      rw [mul_assoc, map_mul (MvPolynomial.aeval F), aeval_C,
        map_mul (MvPolynomial.aeval F), aeval_X, aeval_X,
        hcoeff_alg, hmul3 _ _ (hF0 i) (hF0 j)]
    · rw [ite_eq_right hlt]
      by_cases heq : i = j
      · subst heq
        simp only [lt_irrefl, ↓reduceIte]
        rw [sq, map_mul (MvPolynomial.aeval F), aeval_C,
          map_mul (MvPolynomial.aeval F), aeval_X,
          hcoeff_alg, hmul3 _ _ (hF0 i) (hF0 i), map_mul, map_ofNat]
        ring
      · rw [ite_eq_right heq]; simp [hlt, heq]
  rw [hL]
  have hR : (∑ i : Fin 7, MvPolynomial.aeval (fun j ↦ PowerSeries.coeff 1 (F j)) (pderiv i (quadPoly r2)) *
        PowerSeries.coeff 2 (F i)) =
      ∑ i : Fin 7, ∑ j : Fin 7,
        C (if j = i then 2 * r2 i i else r2 i j) * (PowerSeries.coeff 1 (F j) * PowerSeries.coeff 2 (F i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pderiv_quadPoly r2 hsym i, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_eq_C_mul, mul_assoc]
  rw [hR]
  let f : Fin 7 → Fin 7 → MvPolynomial (Fin 11) K := fun i j ↦
    C (r2 i j) * (PowerSeries.coeff 1 (F i) * PowerSeries.coeff 2 (F j))
  have h1 : (∑ i : Fin 7, ∑ j : Fin 7,
        if i < j then
          C (r2 i j) * (PowerSeries.coeff 1 (F i) * PowerSeries.coeff 2 (F j) +
            PowerSeries.coeff 2 (F i) * PowerSeries.coeff 1 (F j))
        else if i = j then
          C (2 * r2 i i) * (PowerSeries.coeff 1 (F i) * PowerSeries.coeff 2 (F i))
        else 0) =
      (∑ i : Fin 7, ∑ j : Fin 7, if i < j then f i j else 0) +
      (∑ i : Fin 7, ∑ j : Fin 7, if j < i then f i j else 0) +
      (∑ i : Fin 7, C (2 * r2 i i) * (PowerSeries.coeff 1 (F i) * PowerSeries.coeff 2 (F i))) := by
    have hswap : (∑ i : Fin 7, ∑ j : Fin 7, if j < i then f i j else 0) =
        ∑ i : Fin 7, ∑ j : Fin 7, if i < j then C (r2 i j) * (PowerSeries.coeff 2 (F i) * PowerSeries.coeff 1 (F j)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hlt : i < j
      · rw [ite_eq_left hlt, ite_eq_left hlt]; dsimp only [f]; rw [hsym j i, mul_comm (PowerSeries.coeff 1 (F j))]
      · rw [ite_eq_right hlt, ite_eq_right hlt]
    rw [hswap, ← Finset.sum_add_distrib]
    have hdiag : (∑ i : Fin 7, C (2 * r2 i i) * (PowerSeries.coeff 1 (F i) * PowerSeries.coeff 2 (F i))) =
        ∑ i : Fin 7, ∑ j : Fin 7, if i = j then C (2 * r2 i i) * (PowerSeries.coeff 1 (F i) * PowerSeries.coeff 2 (F i)) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne : i ≠ j := ne_of_lt hlt
      simp only [hlt, hne, ↓reduceIte, add_zero]; dsimp only [f]; ring
    · simp only [lt_irrefl, ↓reduceIte, zero_add]
    · have hne : i ≠ j := ne_of_gt hgt
      simp only [not_lt.mpr (le_of_lt hgt), hne, ↓reduceIte, add_zero]
  rw [h1]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ C (if j = i then 2 * r2 i i else r2 i j) * (PowerSeries.coeff 1 (F j) * PowerSeries.coeff 2 (F i)))]
  have h2 : (∑ x : Fin 7, ∑ y : Fin 7,
        C (if x = y then 2 * r2 y y else r2 y x) * (PowerSeries.coeff 1 (F x) * PowerSeries.coeff 2 (F y))) =
      (∑ i : Fin 7, ∑ j : Fin 7, if i < j then f i j else 0) +
      (∑ i : Fin 7, ∑ j : Fin 7, if j < i then f i j else 0) +
      (∑ i : Fin 7, C (2 * r2 i i) * (PowerSeries.coeff 1 (F i) * PowerSeries.coeff 2 (F i))) := by
    have hdiag : (∑ i : Fin 7, C (2 * r2 i i) * (PowerSeries.coeff 1 (F i) * PowerSeries.coeff 2 (F i))) =
        ∑ i : Fin 7, ∑ j : Fin 7, if i = j then C (2 * r2 i i) * (PowerSeries.coeff 1 (F i) * PowerSeries.coeff 2 (F i)) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne : i ≠ j := ne_of_lt hlt
      simp only [hlt, hne, ↓reduceIte, not_lt.mpr (le_of_lt hlt), add_zero]
      dsimp only [f]; rw [hsym j i]
    · simp only [lt_irrefl, ↓reduceIte, zero_add]
    · have hne : i ≠ j := ne_of_gt hgt
      simp only [hgt, hne, ↓reduceIte, not_lt.mpr (le_of_lt hgt), zero_add, add_zero]
      dsimp only [f]; rw [hsym j i]
  rw [h2]

/-- Extract the Order-2 equation directly from equality of the `t²` coefficients of the 3-jet series. -/
theorem order2_eq_of_ser_eq {p q : K} {H : Fin 7 → Fin 7 → K}
    {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (h1 : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (stratumJac p q c) i)
    (h2 : ∀ c i, PowerSeries.coeff 2 (Ψ c i) = upperQuad H c i)
    {r2 : Fin 7 → Fin 7 → K} {R₃ : MvPolynomial (Fin 7) K} (hR3 : R₃.IsHomogeneous 3)
    {c : Fin 4}
    (hEq2 : PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ c) (X 4 + quadPoly r2 + R₃)) =
            PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ 0) (X 4 + quadPoly r2 + R₃))) :
    MvPolynomial.aeval (jacLin (stratumJac p q c)) (quadPoly r2) -
      MvPolynomial.aeval (jacLin (stratumJac p q 0)) (quadPoly r2) +
      upperQuad H c 4 - upperQuad H 0 4 = 0 := by
  have hR3_zero (f : Fin 4) : PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ f) R₃) = 0 := by
    choose G hG using fun i ↦ PowerSeries.X_dvd_iff.mpr (h0 f i)
    have hFG : Ψ f = fun i ↦ PowerSeries.X * G i := funext hG
    rw [hFG, aeval_X_mul_of_isHomogeneous hR3, PowerSeries.coeff_X_pow_mul']
    exact ite_eq_right (by decide)
  have h1' (f : Fin 4) : (fun i ↦ PowerSeries.coeff 1 (Ψ f i)) = jacLin (stratumJac p q f) :=
    funext (h1 f)
  simp only [map_add, aeval_X, coeff_two_aeval_quadPoly_ser (h0 _), h1', h2, hR3_zero, add_zero] at hEq2
  linear_combination hEq2

/-- Extract the Order-3 difference equation (for `c, d ∈ {1, 2, 3}`, where the third lower jet
`coeff 3 (Ψ c 4) = coeff 3 (Ψ d 4)` cancels identically!). -/
theorem order3_diff_eq_of_ser_eq {p q : K} {H : Fin 7 → Fin 7 → K}
    {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (h1 : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (stratumJac p q c) i)
    (h2 : ∀ c i, PowerSeries.coeff 2 (Ψ c i) = upperQuad H c i)
    {r2 : Fin 7 → Fin 7 → K} (hsym : ∀ i j, r2 i j = r2 j i)
    {R₃ : MvPolynomial (Fin 7) K} (hR3 : R₃.IsHomogeneous 3)
    {c d : Fin 4}
    (h3_shared : PowerSeries.coeff 3 (Ψ c 4) = PowerSeries.coeff 3 (Ψ d 4))
    (hEq3 : PowerSeries.coeff 3 (MvPolynomial.aeval (Ψ c) (X 4 + quadPoly r2 + R₃)) =
            PowerSeries.coeff 3 (MvPolynomial.aeval (Ψ d) (X 4 + quadPoly r2 + R₃))) :
    (MvPolynomial.aeval (jacLin (stratumJac p q c)) R₃ -
      MvPolynomial.aeval (jacLin (stratumJac p q d)) R₃) +
    ∑ k : Fin 3,
      (MvPolynomial.aeval (jacLin (stratumJac p q c)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
          lowerQuad H (upSolveFace c k) -
       MvPolynomial.aeval (jacLin (stratumJac p q d)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
          lowerQuad H (upSolveFace d k)) = 0 := by
  have hR3_3 (f : Fin 4) : PowerSeries.coeff 3 (MvPolynomial.aeval (Ψ f) R₃) =
      MvPolynomial.aeval (jacLin (stratumJac p q f)) R₃ := by
    choose G hG using fun i ↦ PowerSeries.X_dvd_iff.mpr (h0 f i)
    have hFG : Ψ f = fun i ↦ PowerSeries.X * G i := funext hG
    have hc1 : (fun i ↦ PowerSeries.constantCoeff (G i)) = jacLin (stratumJac p q f) := by
      funext i; rw [← h1 f i, hG i, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (PowerSeries.coeff_succ_X_mul 0 (G i)).symm
    rw [hFG, aeval_X_mul_of_isHomogeneous hR3, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
      Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_aeval_ser, hc1]
  have hsum_lag (f : Fin 4) :
      (∑ i : Fin 7, MvPolynomial.aeval (jacLin (stratumJac p q f)) (pderiv i (quadPoly r2)) *
          upperQuad H f i) =
      ∑ k : Fin 3, MvPolynomial.aeval (jacLin (stratumJac p q f)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
          lowerQuad H (upSolveFace f k) := by
    rw [Fin.sum_univ_seven, Fin.sum_univ_three]
    dsimp only [upperQuad]
    simp only [mul_zero, zero_add]
    rfl
  have h1' (f : Fin 4) : (fun i ↦ PowerSeries.coeff 1 (Ψ f i)) = jacLin (stratumJac p q f) :=
    funext (h1 f)
  simp only [map_add, aeval_X, coeff_three_aeval_quadPoly_ser (h0 _) r2 hsym,
    h1', h2, hR3_3, hsum_lag, h3_shared] at hEq3
  rw [Finset.sum_sub_distrib]
  linear_combination hEq3

end RegJetSetup

/-! ## Section 2. Order-1 Leading-Form Uniqueness via Iterative Closure (`closure_p0_face4`) -/

section Order1LeadingForm

variable {K : Type*} [Field K] [CharZero K]

private theorem sum_univ_eleven_reg {M : Type*} [AddCommMonoid M] (f : Fin 11 → M) :
    ∑ j : Fin 11, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

omit [CharZero K] in
private theorem eval_aeval_reg {σ τ : Type*} (f : σ → MvPolynomial τ K) (g : τ → K) (P : MvPolynomial σ K) :
    MvPolynomial.eval g (MvPolynomial.aeval f P) = MvPolynomial.eval (fun i ↦ MvPolynomial.eval g (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i ih => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, ih]

/-- **Order-1 leading-form uniqueness (Face 4 non-dead on `core` or `w02`, arbitrary `q`):**
If `P : MvPolynomial (Fin 7) K` satisfies `P ∘ J₄ = P ∘ J₁`, then `P` depends ONLY on `l₁` (`X 4`):
`∀ i : Fin 7, i ≠ 4 → i ∉ P.vars`! -/
theorem reg_order1_face4_vars_subset_l1 (q : K) (P : MvPolynomial (Fin 7) K)
    (hinv : MvPolynomial.aeval (jacLin (stratumJac 0 q 3)) P =
            MvPolynomial.aeval (jacLin (stratumJac 0 q 0)) P) :
    ∀ i : Fin 7, i ≠ 4 → i ∉ P.vars := by
  classical
  let T : Submodule K (Fin 7 → K) :=
    { carrier := {e | ∀ x : Fin 7 → K, MvPolynomial.eval (x + e) P = MvPolynomial.eval x P}
      add_mem' := fun {u v} hu hv x ↦ by rw [← add_assoc, hv, hu]
      zero_mem' := fun x ↦ by simp
      smul_mem' := by
        intro c e he x
        let g : Polynomial K := MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X) P
        have hev_all : ∀ Q : MvPolynomial (Fin 7) K, ∀ t : K,
            (MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X) Q).eval t =
              MvPolynomial.eval (x + t • e) Q := fun Q t ↦ by
          induction Q using MvPolynomial.induction_on with
          | C a => simp
          | add p₁ p₂ hp₁ hp₂ =>
            rw [map_add, Polynomial.eval_add, map_add, hp₁, hp₂]
          | mul_X p₁ i ih =>
            rw [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, ih]
            simp [mul_comm]
        have hev (t : K) : g.eval t = MvPolynomial.eval (x + t • e) P := hev_all P t
        have hge (n : ℕ) : g.eval (n : K) = MvPolynomial.eval x P := by
          have hstep : ∀ k : ℕ, MvPolynomial.eval (x + (k : K) • e) P = MvPolynomial.eval x P := fun k ↦ by
            induction k with
            | zero => simp
            | succ k ih =>
              rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, he, ih]
          rw [hev, hstep n]
        have hconst : g = Polynomial.C (MvPolynomial.eval x P) := by
          by_contra hne
          have hdiff : g - Polynomial.C (MvPolynomial.eval x P) ≠ 0 := sub_ne_zero.mpr hne
          have hinf : ∀ n : ℕ, (g - Polynomial.C (MvPolynomial.eval x P)).IsRoot (n : K) := fun n ↦ by
            simp [Polynomial.IsRoot, hge n]
          have hcard : ∀ N : ℕ, N ≤ (g - Polynomial.C (MvPolynomial.eval x P)).roots.card := fun N ↦ by
            have hsub : (Finset.range N).image (fun n : ℕ ↦ (n : K)) ⊆
                (g - Polynomial.C (MvPolynomial.eval x P)).roots.toFinset := by
              intro r hr
              rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩
              exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff).mpr (hinf n))
            calc N = (Finset.range N).card := (Finset.card_range N).symm
              _ = ((Finset.range N).image (fun n : ℕ ↦ (n : K))).card :=
                  (Finset.card_image_of_injective _ Nat.cast_injective).symm
              _ ≤ (g - Polynomial.C (MvPolynomial.eval x P)).roots.toFinset.card := Finset.card_le_card hsub
              _ ≤ (g - Polynomial.C (MvPolynomial.eval x P)).roots.card := Multiset.toFinset_card_le _
          exact absurd (hcard ((g - Polynomial.C (MvPolynomial.eval x P)).roots.card + 1)) (by omega)
        rw [← hev c, hconst, Polynomial.eval_C] }
  have hJ1_surj : Function.Surjective (RegCascade.act (stratumJac 0 q 0)) := by
    intro y
    refine ⟨![0, y 0, 0, 0, 0, y 1, y 2, y 3, y 6, y 5, y 4], ?_⟩
    ext i
    dsimp only [RegCascade.act]
    rw [sum_univ_eleven_reg]
    fin_cases i <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring)
  have hclos : ∀ n : Fin 11 → K, RegCascade.act (stratumJac 0 q 3) n ∈ T →
      RegCascade.act (stratumJac 0 q 0) n ∈ T := by
    intro n hn x
    obtain ⟨m, rfl⟩ := hJ1_surj x
    have heval_pull (c : Fin 4) (u : Fin 11 → K) :
        MvPolynomial.eval (RegCascade.act (stratumJac 0 q c) u) P =
          MvPolynomial.eval u (MvPolynomial.aeval (jacLin (stratumJac 0 q c)) P) := by
      rw [eval_aeval_reg]
      refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun i ↦ ?_)
      dsimp only [RegCascade.act, jacLin]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by simp
    have hadd_act (c : Fin 4) : RegCascade.act (stratumJac 0 q c) (m + n) =
        RegCascade.act (stratumJac 0 q c) m + RegCascade.act (stratumJac 0 q c) n := by
      ext i; simp only [RegCascade.act, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    calc MvPolynomial.eval (RegCascade.act (stratumJac 0 q 0) m + RegCascade.act (stratumJac 0 q 0) n) P
        = MvPolynomial.eval (RegCascade.act (stratumJac 0 q 0) (m + n)) P := by rw [hadd_act]
      _ = MvPolynomial.eval (m + n) (MvPolynomial.aeval (jacLin (stratumJac 0 q 0)) P) := heval_pull 0 _
      _ = MvPolynomial.eval (m + n) (MvPolynomial.aeval (jacLin (stratumJac 0 q 3)) P) := by rw [hinv]
      _ = MvPolynomial.eval (RegCascade.act (stratumJac 0 q 3) (m + n)) P := (heval_pull 3 _).symm
      _ = MvPolynomial.eval (RegCascade.act (stratumJac 0 q 3) m + RegCascade.act (stratumJac 0 q 3) n) P := by rw [hadd_act]
      _ = MvPolynomial.eval (RegCascade.act (stratumJac 0 q 3) m) P := hn _
      _ = MvPolynomial.eval m (MvPolynomial.aeval (jacLin (stratumJac 0 q 3)) P) := heval_pull 3 _
      _ = MvPolynomial.eval m (MvPolynomial.aeval (jacLin (stratumJac 0 q 0)) P) := by rw [hinv]
      _ = MvPolynomial.eval (RegCascade.act (stratumJac 0 q 0) m) P := (heval_pull 0 _).symm
  have hT := closure_p0_face4 q T hclos
  intro i hi4 himem
  have hei : Pi.single i (1 : K) ∈ T := hT (Pi.single i 1) (by simp [hi4.symm])
  have hpd0 : pderiv i P = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 7) K)) one_ne_zero fun x _ ↦ ?_
    have hconst : polyInVar i x P = Polynomial.C (MvPolynomial.eval x P) := by
      by_contra hne
      have hdiff : polyInVar i x P - Polynomial.C (MvPolynomial.eval x P) ≠ 0 := sub_ne_zero.mpr hne
      have hinf : ∀ n : ℕ, (polyInVar i x P - Polynomial.C (MvPolynomial.eval x P)).IsRoot (n : K) := fun n ↦ by
        simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, eval_polyInVar]
        have hupd : update x i (n : K) = x + ((n : K) - x i) • Pi.single i 1 := by
          ext j; by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hupd, (T.smul_mem ((n : K) - x i) hei) x, sub_self]
      have hcard : ∀ N : ℕ, N ≤ (polyInVar i x P - Polynomial.C (MvPolynomial.eval x P)).roots.card := fun N ↦ by
        have hsub : (Finset.range N).image (fun n : ℕ ↦ (n : K)) ⊆
            (polyInVar i x P - Polynomial.C (MvPolynomial.eval x P)).roots.toFinset := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff).mpr (hinf n))
        calc N = (Finset.range N).card := (Finset.card_range N).symm
          _ = ((Finset.range N).image (fun n : ℕ ↦ (n : K))).card :=
              (Finset.card_image_of_injective _ Nat.cast_injective).symm
          _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ := Multiset.toFinset_card_le _
      exact absurd (hcard ((polyInVar i x P - Polynomial.C (MvPolynomial.eval x P)).roots.card + 1)) (by omega)
    have hder : ∀ f : MvPolynomial (Fin 7) K, polyInVar i x (pderiv i f) = (polyInVar i x f).derivative := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C r => simp [polyInVar]
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [polyInVar, map_add] at hp₁ hp₂ ⊢; rw [hp₁, hp₂]
      | mul_X p₁ k ih =>
        simp only [polyInVar, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul,
          Polynomial.derivative_mul, aeval_X] at ih ⊢
        by_cases hki : k = i
        · subst hki; simp only [Pi.single_eq_same, map_one, mul_one, update_self, Polynomial.derivative_X]; rw [ih]; ring
        · simp only [Pi.single_eq_of_ne hki, map_zero, mul_zero, update_of_ne hki, Polynomial.derivative_C, add_zero]; rw [ih]; ring
    have hev := congrArg (fun p : Polynomial K ↦ p.eval (x i)) (hder P)
    rw [eval_polyInVar, update_eq_self, hconst, Polynomial.derivative_C, Polynomial.eval_zero] at hev
    exact hev
  obtain ⟨s, hs, hsi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp himem
  have hsi_ne : s i ≠ 0 := Finsupp.mem_support_iff.mp hsi
  have hsub : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
    ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Ne.symm hj]
  have hc := congrArg (fun f : MvPolynomial (Fin 7) K ↦ f.coeff (s - Finsupp.single i 1)) hpd0
  rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv, hsub] at hc
  have hcast : ((s i - 1 : ℕ) : K) + 1 = (s i : K) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hsi_ne)]
  have hcast_ne : (((s - Finsupp.single i 1 : Fin 7 →₀ ℕ) i : ℕ) : K) + 1 ≠ 0 := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hcast]
    exact Nat.cast_ne_zero.mpr hsi_ne
  exact MvPolynomial.mem_support_iff.mp hs ((mul_eq_zero.mp hc).resolve_right hcast_ne)

end Order1LeadingForm

/-! ## Section 3. All 5 Exact Order-2 / Order-3 Kill Theorems (Astra §5 Table) -/

section Theorem3ExactKills

variable {K : Type*} [Field K]

private theorem o2_coeff_ne {p q : K} {H : Fin 7 → Fin 7 → K} (hSym : ∀ i j, H i j = H j i)
    {r2 : Fin 7 → Fin 7 → K} {c : Fin 4}
    (hO2 : MvPolynomial.aeval (jacLin (stratumJac p q c)) (quadPoly r2) -
           MvPolynomial.aeval (jacLin (stratumJac p q 0)) (quadPoly r2) +
           upperQuad H c 4 - upperQuad H 0 4 = 0)
    {a b : Fin 11} (hab : a ≠ b) :
    (∑ i : Fin 7, ∑ j : Fin 7,
      if i < j then r2 i j * (stratumJac p q c i a * stratumJac p q c j b + stratumJac p q c i b * stratumJac p q c j a)
      else if i = j then 2 * r2 i i * (stratumJac p q c i a * stratumJac p q c i b)
      else 0) -
    (∑ i : Fin 7, ∑ j : Fin 7,
      if i < j then r2 i j * (stratumJac p q 0 i a * stratumJac p q 0 j b + stratumJac p q 0 i b * stratumJac p q 0 j a)
      else if i = j then 2 * r2 i i * (stratumJac p q 0 i a * stratumJac p q 0 i b)
      else 0) +
    (match lowVarSlot (upSolveFace c 0) a, lowVarSlot (upSolveFace c 0) b with
      | some i, some j => H i j | _, _ => 0) -
    (match lowVarSlot (upSolveFace 0 0) a, lowVarSlot (upSolveFace 0 0) b with
      | some i, some j => H i j | _, _ => 0) = 0 := by
  have h := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single a 1 + Finsupp.single b 1)) hO2
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sub,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
    coeff_quadPoly_pull_ne _ _ hab, coeff_quadPoly_pull_ne _ _ hab] at h
  dsimp only [upperQuad] at h
  rw [coeff_lowerQuad_ne H hSym _ hab, coeff_lowerQuad_ne H hSym _ hab] at h
  exact h

private theorem o2_coeff_sq {p q : K} {H : Fin 7 → Fin 7 → K}
    {r2 : Fin 7 → Fin 7 → K} {c : Fin 4}
    (hO2 : MvPolynomial.aeval (jacLin (stratumJac p q c)) (quadPoly r2) -
           MvPolynomial.aeval (jacLin (stratumJac p q 0)) (quadPoly r2) +
           upperQuad H c 4 - upperQuad H 0 4 = 0)
    (a : Fin 11) :
    (∑ i : Fin 7, ∑ j : Fin 7,
      if i < j then r2 i j * (stratumJac p q c i a * stratumJac p q c j a)
      else if i = j then r2 i i * (stratumJac p q c i a * stratumJac p q c i a)
      else 0) -
    (∑ i : Fin 7, ∑ j : Fin 7,
      if i < j then r2 i j * (stratumJac p q 0 i a * stratumJac p q 0 j a)
      else if i = j then r2 i i * (stratumJac p q 0 i a * stratumJac p q 0 i a)
      else 0) +
    (match lowVarSlot (upSolveFace c 0) a with | some i => H i i / 2 | none => 0) -
    (match lowVarSlot (upSolveFace 0 0) a with | some i => H i i / 2 | none => 0) = 0 := by
  have h := congrArg (fun f : MvPolynomial (Fin 11) K ↦ f.coeff (Finsupp.single a 2)) hO2
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sub,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
    coeff_quadPoly_pull_sq, coeff_quadPoly_pull_sq] at h
  dsimp only [upperQuad] at h
  rw [coeff_lowerQuad_sq, coeff_lowerQuad_sq] at h
  exact h

private theorem o3_coeff_triple {p q : K} {H : Fin 7 → Fin 7 → K} (hSymH : ∀ i j, H i j = H j i)
    {r2 : Fin 7 → Fin 7 → K} (hSymR : ∀ i j, r2 i j = r2 j i)
    {R₃ : MvPolynomial (Fin 7) K} {fc fd : Fin 4}
    (hO3 : (MvPolynomial.aeval (jacLin (stratumJac p q fc)) R₃ -
            MvPolynomial.aeval (jacLin (stratumJac p q fd)) R₃) +
           ∑ k : Fin 3,
             (MvPolynomial.aeval (jacLin (stratumJac p q fc)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                 lowerQuad H (upSolveFace fc k) -
              MvPolynomial.aeval (jacLin (stratumJac p q fd)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                 lowerQuad H (upSolveFace fd k)) = 0)
    {a b c : Fin 11} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hR3_c : (MvPolynomial.aeval (jacLin (stratumJac p q fc)) R₃).coeff
      (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) = 0)
    (hR3_d : (MvPolynomial.aeval (jacLin (stratumJac p q fd)) R₃).coeff
      (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) = 0) :
    (∑ k : Fin 3,
      let linC (x : Fin 11) := ∑ j : Fin 7,
        (if j = Fin.natAdd 4 k then 2 * r2 (Fin.natAdd 4 k) (Fin.natAdd 4 k) else r2 (Fin.natAdd 4 k) j) *
          stratumJac p q fc j x
      let linD (x : Fin 11) := ∑ j : Fin 7,
        (if j = Fin.natAdd 4 k then 2 * r2 (Fin.natAdd 4 k) (Fin.natAdd 4 k) else r2 (Fin.natAdd 4 k) j) *
          stratumJac p q fd j x
      let qC (x y : Fin 11) := match lowVarSlot (upSolveFace fc k) x, lowVarSlot (upSolveFace fc k) y with
        | some i, some j => H i j | _, _ => 0
      let qD (x y : Fin 11) := match lowVarSlot (upSolveFace fd k) x, lowVarSlot (upSolveFace fd k) y with
        | some i, some j => H i j | _, _ => 0
      (linC a * qC b c + linC b * qC a c + linC c * qC a b) -
      (linD a * qD b c + linD b * qD a c + linD c * qD a b)) = 0 := by
  have h := congrArg (fun f : MvPolynomial (Fin 11) K ↦
    f.coeff (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1)) hO3
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_sub, hR3_c, hR3_d, sub_self, zero_add, MvPolynomial.coeff_sum] at h
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
  rw [MvPolynomial.coeff_sub,
    coeff_linear_mul_quad_triple (isHomogeneous_pderiv_quadPoly_pull _ _ hSymR _) hab hac hbc,
    coeff_linear_mul_quad_triple (isHomogeneous_pderiv_quadPoly_pull _ _ hSymR _) hab hac hbc,
    coeff_pderiv_quadPoly_pull _ _ hSymR, coeff_pderiv_quadPoly_pull _ _ hSymR,
    coeff_pderiv_quadPoly_pull _ _ hSymR, coeff_pderiv_quadPoly_pull _ _ hSymR,
    coeff_pderiv_quadPoly_pull _ _ hSymR, coeff_pderiv_quadPoly_pull _ _ hSymR,
    coeff_lowerQuad_ne H hSymH _ hbc, coeff_lowerQuad_ne H hSymH _ hac, coeff_lowerQuad_ne H hSymH _ hab,
    coeff_lowerQuad_ne H hSymH _ hbc, coeff_lowerQuad_ne H hSymH _ hac, coeff_lowerQuad_ne H hSymH _ hab]
  rfl

/-- **Theorem 3, Case 1 (`w02`, faces `{3, 4}` — `w02_34_0123456`):**
Order 2 gives `H₄₅ = H₅₆ = H₃₆ = r2 0 6 = r2 5 6 = 0` and `r2 4 6 = H₄₆`;
Order 3 at the single monomial `y₀₃ · y₀₁₂ · y₀₂₃` (`[3, 5, 8]`) of Face 4 − Face 3 gives `H₄₆² = 0`! -/
theorem reg_w02_faces34_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSymH : ∀ i j, H i j = H j i)
    (hH11 : H 1 1 = 0) (hH55 : H 5 5 = 0)
    {r2 : Fin 7 → Fin 7 → K} (hSymR : ∀ i j, r2 i j = r2 j i)
    {R₃ : MvPolynomial (Fin 7) K}
    (hO2_3 : MvPolynomial.aeval (jacLin (w02Jac 2)) (quadPoly r2) -
             MvPolynomial.aeval (jacLin (w02Jac 0)) (quadPoly r2) +
             upperQuad H 2 4 - upperQuad H 0 4 = 0)
    (hO2_4 : MvPolynomial.aeval (jacLin (w02Jac 3)) (quadPoly r2) -
             MvPolynomial.aeval (jacLin (w02Jac 0)) (quadPoly r2) +
             upperQuad H 3 4 - upperQuad H 0 4 = 0)
    (hO3_43 : (MvPolynomial.aeval (jacLin (w02Jac 3)) R₃ -
               MvPolynomial.aeval (jacLin (w02Jac 2)) R₃) +
              ∑ k : Fin 3,
                (MvPolynomial.aeval (jacLin (w02Jac 3)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                    lowerQuad H (upSolveFace 3 k) -
                 MvPolynomial.aeval (jacLin (w02Jac 2)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                    lowerQuad H (upSolveFace 2 k)) = 0) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have e3_37 := o2_coeff_ne hSymH hO2_3 (a := 3) (b := 7) (by decide)
  have e3_39 := o2_coeff_ne hSymH hO2_3 (a := 3) (b := 9) (by decide)
  have e3_710 := o2_coeff_ne hSymH hO2_3 (a := 7) (b := 10) (by decide)
  have e3_99 := o2_coeff_sq hO2_3 9
  have e4_33 := o2_coeff_sq hO2_4 3
  have e3_22 := o2_coeff_sq hO2_3 2
  have e3_89 := o2_coeff_ne hSymH hO2_3 (a := 8) (b := 9) (by decide)
  have e3_46 := o2_coeff_ne hSymH hO2_3 (a := 4) (b := 6) (by decide)
  have e3_18 := o2_coeff_ne hSymH hO2_3 (a := 1) (b := 8) (by decide)
  have e3_15 := o2_coeff_ne hSymH hO2_3 (a := 1) (b := 5) (by decide)
  have e3_36 := o2_coeff_ne hSymH hO2_3 (a := 3) (b := 6) (by decide)
  have e3_57 := o2_coeff_ne hSymH hO2_3 (a := 5) (b := 7) (by decide)
  have e3_610 := o2_coeff_ne hSymH hO2_3 (a := 6) (b := 10) (by decide)
  have e4_38 := o2_coeff_ne hSymH hO2_4 (a := 3) (b := 8) (by decide)
  simp only [Fin.sum_univ_seven] at e3_37 e3_39 e3_710 e3_99 e4_33 e3_22 e3_89 e3_46 e3_18 e3_15 e3_36 e3_57 e3_610 e4_38
  dsimp [w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot] at e3_37 e3_39 e3_710 e3_99 e4_33 e3_22 e3_89 e3_46 e3_18 e3_15 e3_36 e3_57 e3_610 e4_38
  have hcol5_3 : ∀ i : Fin 7, (w02Jac 3 : Matrix (Fin 7) (Fin 11) K) i 5 = 0 := fun i ↦ by fin_cases i <;> rfl
  have hcol5_2 : ∀ i : Fin 7, (w02Jac 2 : Matrix (Fin 7) (Fin 11) K) i 5 = 0 := fun i ↦ by fin_cases i <;> rfl
  have hR3_3 := coeff_aeval_eq_zero_of_var_absent (jacLin (w02Jac 3)) R₃ 5
    (var_absent_jacLin_of_col_zero _ 5 hcol5_3) (Finsupp.single 3 1 + Finsupp.single 5 1 + Finsupp.single 8 1) (by simp)
  have hR3_2 := coeff_aeval_eq_zero_of_var_absent (jacLin (w02Jac 2)) R₃ 5
    (var_absent_jacLin_of_col_zero _ 5 hcol5_2) (Finsupp.single 3 1 + Finsupp.single 5 1 + Finsupp.single 8 1) (by simp)
  have eO3 := o3_coeff_triple hSymH hSymR hO3_43 (a := 3) (b := 5) (c := 8)
    (by decide) (by decide) (by decide) hR3_3 hR3_2
  simp only [Fin.sum_univ_three, Fin.sum_univ_seven] at eO3
  dsimp [w02Jac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot] at eO3
  have hH45 : H 4 5 = 0 := by
    have h4 := e3_99; rw [hH55] at h4
    simp only [← hSymH 4 5] at e3_37 e3_39 e3_710 h4 e4_33
    linear_combination e3_37 + e3_39 - e3_710 + h4 + e4_33
  have hH56 : H 5 6 = 0 := by
    have h2 := e3_22; rw [hH11] at h2
    have h4 := e3_99; rw [hH55] at h4
    simp only [← hSymH 5 6] at h2 e3_89 h4
    linear_combination -h2 + e3_89 + h4
  have hH36 : H 3 6 = 0 := by
    linear_combination -e3_46
  have hR06 : r2 0 6 = 0 := by linear_combination -e3_18
  have hR56 : r2 5 6 = 0 := by
    have h2 := e3_22; rw [hH11] at h2
    have h4 := e3_99; rw [hH55] at h4
    linear_combination -h2 + h4
  have hR46 : r2 4 6 = H 4 6 := by
    simp only [← hSymH 4 6] at e3_15 e3_36 e3_57 e3_610 e4_38
    linear_combination -e3_15 - e3_36 + e3_57 + e3_610 - e4_38
  have hH46_sq : H 4 6 * H 4 6 = 0 := by
    simp only [← hSymH 4 6, ← hSymR 0 6, ← hSymR 4 6, ← hSymR 5 6] at eO3
    linear_combination -eO3 - H 4 6 * hR46 - H 4 6 * hR56 - H 4 6 * hR06 -
      (r2 6 2 + 2 * r2 6 6) * hH36
  exact ⟨hH45, mul_self_eq_zero.mp hH46_sq, hH56⟩

/-- **Theorem 3, Case 2 (`core`, faces `{2, 3, 4}` — `core_234_0123456`):**
Order 2 gives `r2 4 5 = H₄₅`, `r2 3 6 = 0`, `r2 5 6 = H₅₆`, `r2 4 6 = H₄₆` from 4 single monomials;
Order 3 kills `H₄₅²` at `(3-2)[7,9,10]`, `H₅₆²` at `(3-2)[5,6,9]`, and `H₄₆²` from
`(3-4)[5,8,10] + (4-2)[5,6,10]`! -/
theorem reg_core_faces234_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSymH : ∀ i j, H i j = H j i)
    {r2 : Fin 7 → Fin 7 → K} (hSymR : ∀ i j, r2 i j = r2 j i)
    {R₃ : MvPolynomial (Fin 7) K}
    (hO2_2 : MvPolynomial.aeval (jacLin (coreJac 1)) (quadPoly r2) -
             MvPolynomial.aeval (jacLin (coreJac 0)) (quadPoly r2) +
             upperQuad H 1 4 - upperQuad H 0 4 = 0)
    (hO2_3 : MvPolynomial.aeval (jacLin (coreJac 2)) (quadPoly r2) -
             MvPolynomial.aeval (jacLin (coreJac 0)) (quadPoly r2) +
             upperQuad H 2 4 - upperQuad H 0 4 = 0)
    (hO2_4 : MvPolynomial.aeval (jacLin (coreJac 3)) (quadPoly r2) -
             MvPolynomial.aeval (jacLin (coreJac 0)) (quadPoly r2) +
             upperQuad H 3 4 - upperQuad H 0 4 = 0)
    (hO3_32 : (MvPolynomial.aeval (jacLin (coreJac 2)) R₃ -
               MvPolynomial.aeval (jacLin (coreJac 1)) R₃) +
              ∑ k : Fin 3,
                (MvPolynomial.aeval (jacLin (coreJac 2)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                    lowerQuad H (upSolveFace 2 k) -
                 MvPolynomial.aeval (jacLin (coreJac 1)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                    lowerQuad H (upSolveFace 1 k)) = 0)
    (hO3_42 : (MvPolynomial.aeval (jacLin (coreJac 3)) R₃ -
               MvPolynomial.aeval (jacLin (coreJac 1)) R₃) +
              ∑ k : Fin 3,
                (MvPolynomial.aeval (jacLin (coreJac 3)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                    lowerQuad H (upSolveFace 3 k) -
                 MvPolynomial.aeval (jacLin (coreJac 1)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                    lowerQuad H (upSolveFace 1 k)) = 0) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have e3_910 := o2_coeff_ne hSymH hO2_3 (a := 9) (b := 10) (by decide)
  have e2_78 := o2_coeff_ne hSymH hO2_2 (a := 7) (b := 8) (by decide)
  have e3_89 := o2_coeff_ne hSymH hO2_3 (a := 8) (b := 9) (by decide)
  have e4_810 := o2_coeff_ne hSymH hO2_4 (a := 8) (b := 10) (by decide)
  simp only [Fin.sum_univ_seven] at e3_910 e2_78 e3_89 e4_810
  dsimp [coreJac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot] at e3_910 e2_78 e3_89 e4_810
  have hcol7_1 : ∀ i : Fin 7, (coreJac 1 : Matrix (Fin 7) (Fin 11) K) i 7 = 0 := fun i ↦ by fin_cases i <;> rfl
  have hcol7_2 : ∀ i : Fin 7, (coreJac 2 : Matrix (Fin 7) (Fin 11) K) i 7 = 0 := fun i ↦ by fin_cases i <;> rfl
  have hcol6_1 : ∀ i : Fin 7, (coreJac 1 : Matrix (Fin 7) (Fin 11) K) i 6 = 0 := fun i ↦ by fin_cases i <;> rfl
  have hcol5_2 : ∀ i : Fin 7, (coreJac 2 : Matrix (Fin 7) (Fin 11) K) i 5 = 0 := fun i ↦ by fin_cases i <;> rfl
  have hcol5_3 : ∀ i : Fin 7, (coreJac 3 : Matrix (Fin 7) (Fin 11) K) i 5 = 0 := fun i ↦ by fin_cases i <;> rfl
  have e32_7910 := o3_coeff_triple hSymH hSymR hO3_32 (a := 7) (b := 9) (c := 10)
    (by decide) (by decide) (by decide)
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 7 (var_absent_jacLin_of_col_zero _ 7 hcol7_2) _ (by simp))
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 7 (var_absent_jacLin_of_col_zero _ 7 hcol7_1) _ (by simp))
  have e32_569 := o3_coeff_triple hSymH hSymR hO3_32 (a := 5) (b := 6) (c := 9)
    (by decide) (by decide) (by decide)
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 5 (var_absent_jacLin_of_col_zero _ 5 hcol5_2) _ (by simp))
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 6 (var_absent_jacLin_of_col_zero _ 6 hcol6_1) _ (by simp))
  have hO3_34 : (MvPolynomial.aeval (jacLin (coreJac 2)) R₃ -
                 MvPolynomial.aeval (jacLin (coreJac 3)) R₃) +
                ∑ k : Fin 3,
                  (MvPolynomial.aeval (jacLin (coreJac 2)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                      lowerQuad H (upSolveFace 2 k) -
                   MvPolynomial.aeval (jacLin (coreJac 3)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                      lowerQuad H (upSolveFace 3 k)) = 0 := by
    have hsub := congrArg₂ (· - ·) hO3_32 hO3_42
    rw [sub_self] at hsub
    rw [← hsub]
    have hsum :
        (∑ k : Fin 3,
          (MvPolynomial.aeval (jacLin (coreJac 2)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
              lowerQuad H (upSolveFace 2 k) -
           MvPolynomial.aeval (jacLin (coreJac 3)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
              lowerQuad H (upSolveFace 3 k))) =
        (∑ k : Fin 3,
          (MvPolynomial.aeval (jacLin (coreJac 2)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
              lowerQuad H (upSolveFace 2 k) -
           MvPolynomial.aeval (jacLin (coreJac 1)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
              lowerQuad H (upSolveFace 1 k))) -
        (∑ k : Fin 3,
          (MvPolynomial.aeval (jacLin (coreJac 3)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
              lowerQuad H (upSolveFace 3 k) -
           MvPolynomial.aeval (jacLin (coreJac 1)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
              lowerQuad H (upSolveFace 1 k))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  have e34_5810 := o3_coeff_triple hSymH hSymR hO3_34 (a := 5) (b := 8) (c := 10)
    (by decide) (by decide) (by decide)
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 5 (var_absent_jacLin_of_col_zero _ 5 hcol5_2) _ (by simp))
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 5 (var_absent_jacLin_of_col_zero _ 5 hcol5_3) _ (by simp))
  have e42_5610 := o3_coeff_triple hSymH hSymR hO3_42 (a := 5) (b := 6) (c := 10)
    (by decide) (by decide) (by decide)
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 5 (var_absent_jacLin_of_col_zero _ 5 hcol5_3) _ (by simp))
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 6 (var_absent_jacLin_of_col_zero _ 6 hcol6_1) _ (by simp))
  simp only [Fin.sum_univ_three, Fin.sum_univ_seven] at e32_7910 e32_569 e34_5810 e42_5610
  dsimp [coreJac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot] at e32_7910 e32_569 e34_5810 e42_5610
  have hR45 : r2 4 5 = H 4 5 := by simp only [← hSymH 4 5] at e3_910; linear_combination -e3_910
  have hR36 : r2 3 6 = 0 := by linear_combination -e2_78
  have hR56 : r2 5 6 = H 5 6 := by simp only [← hSymH 5 6] at e3_89; linear_combination -e3_89
  have hR46 : r2 4 6 = H 4 6 := by simp only [← hSymH 4 6] at e4_810; linear_combination -e4_810
  have hH45 : H 4 5 = 0 := mul_self_eq_zero.mp <| by
    simp only [← hSymH 4 5, ← hSymR 4 5] at e32_7910
    linear_combination -e32_7910 - H 4 5 * hR45
  have hH56 : H 5 6 = 0 := mul_self_eq_zero.mp <| by
    simp only [← hSymH 5 6, ← hSymR 3 6, ← hSymR 5 6] at e32_569
    linear_combination -e32_569 - H 5 6 * hR36 - H 5 6 * hR56
  have hH46 : H 4 6 = 0 := mul_self_eq_zero.mp <| by
    simp only [← hSymH 4 6, ← hSymH 5 6, ← hSymR 3 6, ← hSymR 4 6, ← hSymR 5 6] at e34_5810 e42_5610
    linear_combination e34_5810 + e42_5610 - H 4 6 * hR36 - H 4 6 * hR46 - H 4 6 * hR56 -
      (H 4 6 - r2 4 6) * hH56
  exact ⟨hH45, hH46, hH56⟩

/-- **Theorem 3, Case 3 (`core`, faces `{3, 4}`, `h02 = 0` i.e. `H₄₅ + H₅₆ = 0` — `core_34_0123456`):**
Order 2 gives `r2 2 5 = 0`, `r2 5 6 = H₅₆`, `r2 3 6 = 0`, `r2 4 6 = H₄₆`;
Order 3 gives `H₅₆² = 0` from `(4-3)[6,7,8]` (hence `H₄₅ = -H₅₆ = 0`), and `H₄₆² = 0` from
`(4-3)[5,6,10] - (4-3)[5,8,10]`! -/
theorem reg_core_faces34_h02zero_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSymH : ∀ i j, H i j = H j i)
    (h02 : H 4 5 + H 5 6 = 0)
    {r2 : Fin 7 → Fin 7 → K} (hSymR : ∀ i j, r2 i j = r2 j i)
    {R₃ : MvPolynomial (Fin 7) K}
    (hO2_3 : MvPolynomial.aeval (jacLin (coreJac 2)) (quadPoly r2) -
             MvPolynomial.aeval (jacLin (coreJac 0)) (quadPoly r2) +
             upperQuad H 2 4 - upperQuad H 0 4 = 0)
    (hO2_4 : MvPolynomial.aeval (jacLin (coreJac 3)) (quadPoly r2) -
             MvPolynomial.aeval (jacLin (coreJac 0)) (quadPoly r2) +
             upperQuad H 3 4 - upperQuad H 0 4 = 0)
    (hO3_43 : (MvPolynomial.aeval (jacLin (coreJac 3)) R₃ -
               MvPolynomial.aeval (jacLin (coreJac 2)) R₃) +
              ∑ k : Fin 3,
                (MvPolynomial.aeval (jacLin (coreJac 3)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                    lowerQuad H (upSolveFace 3 k) -
                 MvPolynomial.aeval (jacLin (coreJac 2)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                    lowerQuad H (upSolveFace 2 k)) = 0) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have e3_69 := o2_coeff_ne hSymH hO2_3 (a := 6) (b := 9) (by decide)
  have e3_89 := o2_coeff_ne hSymH hO2_3 (a := 8) (b := 9) (by decide)
  have e3_78 := o2_coeff_ne hSymH hO2_3 (a := 7) (b := 8) (by decide)
  have e4_810 := o2_coeff_ne hSymH hO2_4 (a := 8) (b := 10) (by decide)
  simp only [Fin.sum_univ_seven] at e3_69 e3_89 e3_78 e4_810
  dsimp [coreJac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot] at e3_69 e3_89 e3_78 e4_810
  have hcol6_3 : ∀ i : Fin 7, (coreJac 3 : Matrix (Fin 7) (Fin 11) K) i 6 = 0 := fun i ↦ by fin_cases i <;> rfl
  have hcol7_2 : ∀ i : Fin 7, (coreJac 2 : Matrix (Fin 7) (Fin 11) K) i 7 = 0 := fun i ↦ by fin_cases i <;> rfl
  have hcol5_3 : ∀ i : Fin 7, (coreJac 3 : Matrix (Fin 7) (Fin 11) K) i 5 = 0 := fun i ↦ by fin_cases i <;> rfl
  have hcol5_2 : ∀ i : Fin 7, (coreJac 2 : Matrix (Fin 7) (Fin 11) K) i 5 = 0 := fun i ↦ by fin_cases i <;> rfl
  have e43_678 := o3_coeff_triple hSymH hSymR hO3_43 (a := 6) (b := 7) (c := 8)
    (by decide) (by decide) (by decide)
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 6 (var_absent_jacLin_of_col_zero _ 6 hcol6_3) _ (by simp))
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 7 (var_absent_jacLin_of_col_zero _ 7 hcol7_2) _ (by simp))
  have e43_5610 := o3_coeff_triple hSymH hSymR hO3_43 (a := 5) (b := 6) (c := 10)
    (by decide) (by decide) (by decide)
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 5 (var_absent_jacLin_of_col_zero _ 5 hcol5_3) _ (by simp))
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 5 (var_absent_jacLin_of_col_zero _ 5 hcol5_2) _ (by simp))
  have e43_5810 := o3_coeff_triple hSymH hSymR hO3_43 (a := 5) (b := 8) (c := 10)
    (by decide) (by decide) (by decide)
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 5 (var_absent_jacLin_of_col_zero _ 5 hcol5_3) _ (by simp))
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 5 (var_absent_jacLin_of_col_zero _ 5 hcol5_2) _ (by simp))
  simp only [Fin.sum_univ_three, Fin.sum_univ_seven] at e43_678 e43_5610 e43_5810
  dsimp [coreJac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot] at e43_678 e43_5610 e43_5810
  have hR25 : r2 2 5 = 0 := by linear_combination -e3_69
  have hR56 : r2 5 6 = H 5 6 := by simp only [← hSymH 5 6] at e3_89; linear_combination -e3_89
  have hR36 : r2 3 6 = 0 := by linear_combination -e3_78
  have hR46 : r2 4 6 = H 4 6 := by simp only [← hSymH 4 6] at e4_810; linear_combination -e4_810
  have hH56 : H 5 6 = 0 := mul_self_eq_zero.mp <| by
    simp only [← hSymH 5 6, ← hSymR 2 5, ← hSymR 5 6] at e43_678
    linear_combination -e43_678 - H 5 6 * hR25 - H 5 6 * hR56
  have hH45 : H 4 5 = 0 := by linear_combination h02 - hH56
  have hH46 : H 4 6 = 0 := mul_self_eq_zero.mp <| by
    simp only [← hSymH 4 6, ← hSymH 5 6, ← hSymR 2 5, ← hSymR 3 6, ← hSymR 4 6, ← hSymR 5 6] at e43_5610 e43_5810 e43_678
    linear_combination e43_5610 - e43_5810 - e43_678 - H 4 6 * hR36 - H 4 6 * hR46 - H 4 6 * hR56 -
      (H 4 6 + r2 2 5 - r2 3 6 - r2 4 6) * hH56
  exact ⟨hH45, hH46, hH56⟩

/-- **Theorem 3, Case 4 (`core`, `DF-4 (3b)` — `core_23_014`):**
Dead slots `{w₀₂, l₃}` (`2, 6`) and allowed target variables `{s₀, w₀₁, l₁}` (`0, 1, 4`):
the SINGLE Order-2 monomial `y₀₁₄ · y₀₃₄` (`[7, 10]`) of Face 2 − Face 1 forces `H₄₅ = 0` immediately! -/
theorem reg_core_df4b_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSymH : ∀ i j, H i j = H j i)
    (hdead6 : ∀ i : Fin 7, H i 6 = 0)
    {r2 : Fin 7 → Fin 7 → K}
    (hallow : ∀ i j : Fin 7, (i ∉ ({0, 1, 4} : Finset (Fin 7)) ∨ j ∉ ({0, 1, 4} : Finset (Fin 7))) → r2 i j = 0)
    (hO2_2 : MvPolynomial.aeval (jacLin (coreJac 1)) (quadPoly r2) -
             MvPolynomial.aeval (jacLin (coreJac 0)) (quadPoly r2) +
             upperQuad H 1 4 - upperQuad H 0 4 = 0) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have e2_710 := o2_coeff_ne hSymH hO2_2 (a := 7) (b := 10) (by decide)
  simp only [Fin.sum_univ_seven] at e2_710
  dsimp [coreJac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot] at e2_710
  have h34 : r2 3 4 = 0 := hallow 3 4 (Or.inl (by decide))
  have hH45 : H 4 5 = 0 := by
    simp only [← hSymH 4 5] at e2_710
    linear_combination -e2_710 - h34
  exact ⟨hH45, hdead6 4, hdead6 5⟩

/-- **Theorem 3, Case 5 (`core`, `DF-4 (3d)` — `core_23_0345`):**
Dead slots `{w₀₁, w₀₂, l₃}` (`1, 2, 6`) and allowed target variables `{s₀, w₀₃, l₁, l₂}` (`0, 3, 4, 5`):
Order 2 at `[9, 10]` gives `r2 4 5 = H₄₅`; Order 3 at the single monomial `[7, 9, 10]` of Face 3 − Face 2
gives `H₄₅² = 0`! -/
theorem reg_core_df4d_kills_hess
    {H : Fin 7 → Fin 7 → K} (hSymH : ∀ i j, H i j = H j i)
    (hdead6 : ∀ i : Fin 7, H i 6 = 0)
    {r2 : Fin 7 → Fin 7 → K} (hSymR : ∀ i j, r2 i j = r2 j i)
    (_hallow : ∀ i j : Fin 7, (i ∉ ({0, 3, 4, 5} : Finset (Fin 7)) ∨ j ∉ ({0, 3, 4, 5} : Finset (Fin 7))) → r2 i j = 0)
    {R₃ : MvPolynomial (Fin 7) K}
    (hO2_3 : MvPolynomial.aeval (jacLin (coreJac 2)) (quadPoly r2) -
             MvPolynomial.aeval (jacLin (coreJac 0)) (quadPoly r2) +
             upperQuad H 2 4 - upperQuad H 0 4 = 0)
    (hO3_32 : (MvPolynomial.aeval (jacLin (coreJac 2)) R₃ -
               MvPolynomial.aeval (jacLin (coreJac 1)) R₃) +
              ∑ k : Fin 3,
                (MvPolynomial.aeval (jacLin (coreJac 2)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                    lowerQuad H (upSolveFace 2 k) -
                 MvPolynomial.aeval (jacLin (coreJac 1)) (pderiv (Fin.natAdd 4 k) (quadPoly r2)) *
                    lowerQuad H (upSolveFace 1 k)) = 0) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have e3_910 := o2_coeff_ne hSymH hO2_3 (a := 9) (b := 10) (by decide)
  simp only [Fin.sum_univ_seven] at e3_910
  dsimp [coreJac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot] at e3_910
  have hcol7_1 : ∀ i : Fin 7, (coreJac 1 : Matrix (Fin 7) (Fin 11) K) i 7 = 0 := fun i ↦ by fin_cases i <;> rfl
  have hcol7_2 : ∀ i : Fin 7, (coreJac 2 : Matrix (Fin 7) (Fin 11) K) i 7 = 0 := fun i ↦ by fin_cases i <;> rfl
  have e32_7910 := o3_coeff_triple hSymH hSymR hO3_32 (a := 7) (b := 9) (c := 10)
    (by decide) (by decide) (by decide)
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 7 (var_absent_jacLin_of_col_zero _ 7 hcol7_2) _ (by simp))
    (coeff_aeval_eq_zero_of_var_absent _ R₃ 7 (var_absent_jacLin_of_col_zero _ 7 hcol7_1) _ (by simp))
  simp only [Fin.sum_univ_three, Fin.sum_univ_seven] at e32_7910
  dsimp [coreJac, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot] at e32_7910
  have hR45 : r2 4 5 = H 4 5 := by simp only [← hSymH 4 5] at e3_910; linear_combination -e3_910
  have hH45 : H 4 5 = 0 := mul_self_eq_zero.mp <| by
    simp only [← hSymH 4 5, ← hSymR 4 5] at e32_7910
    linear_combination -e32_7910 - H 4 5 * hR45
  exact ⟨hH45, hdead6 4, hdead6 5⟩

/-- **Unified Theorem 3 (Power-Series 3-Jet Form, All 5 Surviving Regular / Reciprocal-Polar Cases):**
For ANY formal 3-jet `Ψ` on `w02` or `core` with symmetric lower Hessian `H` and arbitrary
homogeneous quadratic `R₂` + homogeneous cubic `R₃`, if `X 4 + R₂ + R₃` matches face 1 to order 3
on any of the 5 surviving non-dead face configurations of Astra §5, then `H 4 5 = H 4 6 = H 5 6 = 0`! -/
theorem theorem3_reg_kills_hess {q : K} (hq : q = 0 ∨ q = 1)
    {H : Fin 7 → Fin 7 → K} (hSymH : ∀ i j, H i j = H j i)
    (hInactive : ∀ i ∈ ({0, 1, 3, 5, 6} : Finset (Fin 7)), H i i = 0)
    {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0)
    (h1 : ∀ c i, PowerSeries.coeff 1 (Ψ c i) = jacLin (stratumJac 0 q c) i)
    (h2 : ∀ c i, PowerSeries.coeff 2 (Ψ c i) = upperQuad H c i)
    (h3_shared : ∀ c d : Fin 4, c ≠ 0 → d ≠ 0 → PowerSeries.coeff 3 (Ψ c 4) = PowerSeries.coeff 3 (Ψ d 4))
    {R₂ R₃ : MvPolynomial (Fin 7) K} (hR2 : R₂.IsHomogeneous 2) (hR3 : R₃.IsHomogeneous 3)
    (hcase :
      (q = 1 ∧
        (∀ c ∈ ({2, 3} : Finset (Fin 4)),
          PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ c) (X 4 + R₂ + R₃)) =
            PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ 0) (X 4 + R₂ + R₃))) ∧
        PowerSeries.coeff 3 (MvPolynomial.aeval (Ψ 3) (X 4 + R₂ + R₃)) =
          PowerSeries.coeff 3 (MvPolynomial.aeval (Ψ 2) (X 4 + R₂ + R₃))) ∨
      (q = 0 ∧
        (∀ c ∈ ({1, 2, 3} : Finset (Fin 4)),
          PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ c) (X 4 + R₂ + R₃)) =
            PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ 0) (X 4 + R₂ + R₃))) ∧
        (∀ c ∈ ({2, 3} : Finset (Fin 4)),
          PowerSeries.coeff 3 (MvPolynomial.aeval (Ψ c) (X 4 + R₂ + R₃)) =
            PowerSeries.coeff 3 (MvPolynomial.aeval (Ψ 1) (X 4 + R₂ + R₃)))) ∨
      (q = 0 ∧ H 4 5 + H 5 6 = 0 ∧
        (∀ c ∈ ({2, 3} : Finset (Fin 4)),
          PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ c) (X 4 + R₂ + R₃)) =
            PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ 0) (X 4 + R₂ + R₃))) ∧
        PowerSeries.coeff 3 (MvPolynomial.aeval (Ψ 3) (X 4 + R₂ + R₃)) =
          PowerSeries.coeff 3 (MvPolynomial.aeval (Ψ 2) (X 4 + R₂ + R₃))) ∨
      (q = 0 ∧ (∀ i : Fin 7, H i 6 = 0) ∧ R₂.vars ⊆ {0, 1, 4} ∧
        PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ 1) (X 4 + R₂ + R₃)) =
          PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ 0) (X 4 + R₂ + R₃))) ∨
      (q = 0 ∧ (∀ i : Fin 7, H i 6 = 0) ∧ R₂.vars ⊆ {0, 3, 4, 5} ∧
        PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ 2) (X 4 + R₂ + R₃)) =
          PowerSeries.coeff 2 (MvPolynomial.aeval (Ψ 0) (X 4 + R₂ + R₃)) ∧
        PowerSeries.coeff 3 (MvPolynomial.aeval (Ψ 2) (X 4 + R₂ + R₃)) =
          PowerSeries.coeff 3 (MvPolynomial.aeval (Ψ 1) (X 4 + R₂ + R₃)))) :
    H 4 5 = 0 ∧ H 4 6 = 0 ∧ H 5 6 = 0 := by
  have _ := hq
  obtain ⟨r2, hSymR, hvarsR, rfl⟩ := exists_quadPoly_of_isHomogeneous_two R₂ hR2
  rcases hcase with ⟨rfl, hO2, hO3⟩ | ⟨rfl, hO2, hO3⟩ | ⟨rfl, h02, hO2, hO3⟩ |
      ⟨rfl, hd6, hsub, hO2⟩ | ⟨rfl, hd6, hsub, hO2, hO3⟩
  · exact reg_w02_faces34_kills_hess hSymH (hInactive 1 (by decide)) (hInactive 5 (by decide)) hSymR
      (order2_eq_of_ser_eq h0 h1 h2 hR3 (hO2 2 (by decide)))
      (order2_eq_of_ser_eq h0 h1 h2 hR3 (hO2 3 (by decide)))
      (order3_diff_eq_of_ser_eq h0 h1 h2 hSymR hR3 (h3_shared 3 2 (by decide) (by decide)) hO3)
  · exact reg_core_faces234_kills_hess hSymH hSymR
      (order2_eq_of_ser_eq h0 h1 h2 hR3 (hO2 1 (by decide)))
      (order2_eq_of_ser_eq h0 h1 h2 hR3 (hO2 2 (by decide)))
      (order2_eq_of_ser_eq h0 h1 h2 hR3 (hO2 3 (by decide)))
      (order3_diff_eq_of_ser_eq h0 h1 h2 hSymR hR3 (h3_shared 2 1 (by decide) (by decide)) (hO3 2 (by decide)))
      (order3_diff_eq_of_ser_eq h0 h1 h2 hSymR hR3 (h3_shared 3 1 (by decide) (by decide)) (hO3 3 (by decide)))
  · exact reg_core_faces34_h02zero_kills_hess hSymH h02 hSymR
      (order2_eq_of_ser_eq h0 h1 h2 hR3 (hO2 2 (by decide)))
      (order2_eq_of_ser_eq h0 h1 h2 hR3 (hO2 3 (by decide)))
      (order3_diff_eq_of_ser_eq h0 h1 h2 hSymR hR3 (h3_shared 3 2 (by decide) (by decide)) hO3)
  · exact reg_core_df4b_kills_hess hSymH hd6
      (fun i j hij ↦ hvarsR i j (hij.imp (fun hi h ↦ hi (hsub h)) (fun hj h ↦ hj (hsub h))))
      (order2_eq_of_ser_eq h0 h1 h2 hR3 hO2)
  · exact reg_core_df4d_kills_hess hSymH hd6 hSymR
      (fun i j hij ↦ hvarsR i j (hij.imp (fun hi h ↦ hi (hsub h)) (fun hj h ↦ hj (hsub h))))
      (order2_eq_of_ser_eq h0 h1 h2 hR3 hO2)
      (order3_diff_eq_of_ser_eq h0 h1 h2 hSymR hR3 (h3_shared 2 1 (by decide) (by decide)) hO3)

end Theorem3ExactKills

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
