/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoDualDr
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3Cover

/-!
# World II, Subcase S2 (`r ≥ 2`): Pure-Algebraic Rigidity Backbone (`World2S2FlatBotRevS2Ge2Rigidity`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`)
formalization of the core universal algebraic theorems from
`docs/conjectures/o1-s2-dpv-complete-proof.md` §3 (shared between Open Input #3 and Open Input #2):

1. **Section 0 — Graded `homogPartBT` & `shiftPolyBT` Arithmetic:**
   - Exact additivity, multiplicativity (`homogPartBT_mul_eq_sum`), unit cancellation
     (`homogPartBT_eq_zero_of_mul_unit_vanish`), affine/quadratic `X v` coefficient splitting,
     and `degreeOf_shiftPolyBT_le`.
2. **Section 1 — Theorem Q (Universal `[v^2] D_r = 0` Multiaffine Discriminant Theorem):**
   - `theorem_Q_degreeOf_le_one` & `theorem_Q_degreeOf_le_one_symm`: if `C₁₁, C₁₀, C₀₁, C₀₀` have
     `degreeOf v ≤ 1`, `C₁₁.coeff 0 ≠ 0`, `D = C₁₁ C₀₀ - C₁₀ C₀₁` vanishes to order `< r` (`r ≥ 2`),
     and either `C₁₀ - C₁₁ H` or `C₀₁ - C₁₁ H` vanishes to order `< r` for some `v`-free `H`,
     then `(homogPartBT r D).degreeOf v ≤ 1`.
   - `botTopDisc_homogPartBT_degreeOf_le_one_of_C10`, `botTopDisc_homogPartBT_degreeOf_le_one_of_C01`,
     and their contrapositives specialized directly to `IsMultiAffine P` and `botTopDisc P`.
3. **Section 2 — Theorem M-1 (First Splitting Multiaffinity Theorem):**
   - `theorem_M1_first_splitting_degreeOf_le_one`: the minimal-degree homogeneous part `homogPartBT d Φ`
     of a multiaffine ratio `N / C₁₁` depending on `v` satisfies `(homogPartBT d Φ).degreeOf v ≤ 1`.
4. **Section 3 — Theorem 3.1 (Exact Contiguity of All `~_d` & No Proportional Differences):**
   - `lowFaceEmbed m`: 5-cube lower-face embedding `rename (Fin.insertNth m false)`.
   - `ins_false_eq_mid_of_eq_ends` & `lowFaceEmbed_eq_mid_of_eq_ends`: exact contiguity of all `~_d`.
   - `no_proportional_differences`: via the exact `pos5` weight, for `a < b < c`,
     `lowFaceEmbed c P - lowFaceEmbed a P = C lam * (lowFaceEmbed b P - lowFaceEmbed a P)` forces
     `lowFaceEmbed a P = lowFaceEmbed b P ∧ lowFaceEmbed b P = lowFaceEmbed c P ∨ lam = 1`.
5. **Section 4 — Theorem S (`σ_{a, a+1}`-Antisymmetry Factor Theorem):**
   - `swapAdjPoly5 a`: exact coordinate-swap involution on `MvPolynomial (Vertex 5) K`.
   - `exists_irreducible_antisym_factor`: every nonzero `σ_{a,a+1}`-antisymmetric polynomial admits
     an irreducible `σ_{a,a+1}`-antisymmetric factor `q`.
   - `antisym_not_dvd_lowFaceEmbed` & `theorem_S_antisym_factor_not_dvd`: no irreducible
     `σ_{a,a+1}`-antisymmetric `q` divides `lowFaceEmbed a.castSucc D` or `lowFaceEmbed a.succ D`
     for any `D ≠ 0`.
6. **Section 5 — Theorem P (All-Degree Pair-Invariance Rigidity) & Theorem 3.2 (Rank-3 Support on `{2, 3, 4}`):**
   - `degreeOf_eq_zero_of_lowFaceEmbed_castSucc_eq_mul_succ`: arbitrary-scalar pair invariance kills
     all `{v | v q = true}`.
   - `theorem_P_pair_invariance_rigidity`: simultaneous pair invariance on `D` and `rename vertexComplement D`
     forces `jR ≠ jQ`, `r ≤ 2` (`3 ≤ r → False`), and `D = C c * (X w₁ - X w₂)^r` for the unique two
     `W₂`-vertices with `v jR = false ∧ v jQ = true`.
   - `ins_false_234_private`, `lowFaceEmbed_234_private_degreeOf`, `lowFaceEmbed_234_three_term_syzygy`,
     and `not_C_mul_pow_of_degreeOf_le_two`: algebraic backbone of Rank-3 Rigidity on `{2, 3, 4}`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV pairV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 0: Graded `homogPartBT` & `shiftPolyBT` Arithmetic -/

private theorem coeff_zero_at_rig {σ : Type*} (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ K).coeff m = 0 := by
  simp

private theorem coeff_zero_eq_eval_zero_rig {σ : Type*} (P : MvPolynomial σ K) :
    P.coeff 0 = eval (0 : σ → K) P := by
  classical
  conv_rhs => rw [P.as_sum, map_sum]
  have hterm (s : σ →₀ ℕ) (hs0 : s ≠ 0) :
      eval (0 : σ → K) (monomial s (P.coeff s)) = 0 := by
    rw [eval_monomial]
    have hex : ∃ v : σ, s v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hs0 (Finsupp.ext fun v ↦ hall v)
    rcases hex with ⟨v, hv⟩
    have hmem : v ∈ s.support := Finsupp.mem_support_iff.mpr hv
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem]
    simp [zero_pow hv]
  by_cases h0 : (0 : σ →₀ ℕ) ∈ P.support
  · rw [Finset.sum_eq_single (0 : σ →₀ ℕ)]
    · simp [eval_monomial]
    · intro s _ hs0; exact hterm s hs0
    · intro h; exact absurd h0 h
  · have hc0 : P.coeff 0 = 0 := Classical.not_not.mp (by simpa [mem_support_iff] using h0)
    rw [hc0]
    symm
    exact Finset.sum_eq_zero fun s hs ↦ hterm s (fun h ↦ h0 (h ▸ hs))

private theorem eval_shiftPolyBT_rig {σ : Type*} [DecidableEq σ] (base y : σ → K)
    (F : MvPolynomial σ K) :
    eval y (shiftPolyBT base F) = eval (fun v ↦ y v + base v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C] at ih ⊢
    rw [ih]

theorem homogPartBT_zero_rig {σ : Type*} [DecidableEq σ] (d : ℕ) :
    homogPartBT d (0 : MvPolynomial σ K) = 0 := by
  ext m
  rw [coeff_homogPartBT]
  simp

theorem homogPartBT_add_rig {σ : Type*} [DecidableEq σ] (d : ℕ) (P Q : MvPolynomial σ K) :
    homogPartBT d (P + Q) = homogPartBT d P + homogPartBT d Q := by
  ext m
  rw [MvPolynomial.coeff_add, coeff_homogPartBT, coeff_homogPartBT, coeff_homogPartBT,
    MvPolynomial.coeff_add]
  split_ifs <;> simp

theorem homogPartBT_neg_rig {σ : Type*} [DecidableEq σ] (d : ℕ) (P : MvPolynomial σ K) :
    homogPartBT d (-P) = -homogPartBT d P := by
  ext m
  rw [coeff_neg, coeff_homogPartBT, coeff_homogPartBT, coeff_neg]
  split_ifs <;> simp

theorem homogPartBT_sub_rig {σ : Type*} [DecidableEq σ] (d : ℕ) (P Q : MvPolynomial σ K) :
    homogPartBT d (P - Q) = homogPartBT d P - homogPartBT d Q := by
  rw [sub_eq_add_neg, homogPartBT_add_rig, homogPartBT_neg_rig, ← sub_eq_add_neg]

theorem homogPartBT_C_mul_rig {σ : Type*} [DecidableEq σ] (d : ℕ) (c : K) (P : MvPolynomial σ K) :
    homogPartBT d (C c * P) = C c * homogPartBT d P := by
  ext m
  rw [coeff_homogPartBT, coeff_C_mul, coeff_C_mul, coeff_homogPartBT]
  split_ifs <;> simp

theorem homogPartBT_zero_eq_C_rig {σ : Type*} [DecidableEq σ] (P : MvPolynomial σ K) :
    homogPartBT 0 P = C (P.coeff 0) := by
  ext m
  rw [coeff_homogPartBT, coeff_C]
  by_cases hm : m = 0
  · subst hm; simp
  · have hpos : m.sum (fun _ e ↦ e) ≠ 0 := by
      intro h0
      apply hm
      ext v
      have hle : m v ≤ m.sum (fun _ e ↦ e) := by
        by_cases hv : v ∈ m.support
        · exact Finset.single_le_sum (f := fun w ↦ m w) (fun _ _ ↦ Nat.zero_le _) hv
        · have : m v = 0 := Classical.not_not.mp (by simpa [Finsupp.mem_support_iff] using hv)
          omega
      have hmv0 : m v = 0 := by omega
      simp [hmv0]
    rw [ite_eq_right hpos, ite_eq_right (Ne.symm hm)]

private theorem finsupp_sum_add_rig {σ : Type*} (s₁ s₂ : σ →₀ ℕ) :
    (s₁ + s₂).sum (fun _ e ↦ e) = s₁.sum (fun _ e ↦ e) + s₂.sum (fun _ e ↦ e) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Exact graded convolution identity for `homogPartBT` of a product. -/
theorem homogPartBT_mul_eq_sum {σ : Type*} [DecidableEq σ] (d : ℕ) (P Q : MvPolynomial σ K) :
    homogPartBT d (P * Q) =
      ∑ ab ∈ Finset.antidiagonal d, homogPartBT ab.1 P * homogPartBT ab.2 Q := by
  classical
  ext m
  rw [coeff_homogPartBT, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, coeff_homogPartBT]
  rw [Finset.sum_comm]
  by_cases hmd : m.sum (fun _ e ↦ e) = d
  · rw [ite_eq_left hmd]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hxy_sum : xy.1.sum (fun _ e ↦ e) + xy.2.sum (fun _ e ↦ e) = d := by
      rw [← finsupp_sum_add_rig, Finset.mem_antidiagonal.mp hxy, hmd]
    rw [Finset.sum_eq_single (xy.1.sum (fun _ e ↦ e), xy.2.sum (fun _ e ↦ e))]
    · simp
    · intro ab _ hne
      by_cases h1 : xy.1.sum (fun _ e ↦ e) = ab.1
      · have h2 : xy.2.sum (fun _ e ↦ e) ≠ ab.2 := by
          intro h2; apply hne; exact Prod.ext h1.symm h2.symm
        simp [h1, h2]
      · simp [h1]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hxy_sum) hnot
  · rw [ite_eq_right hmd]
    symm
    refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hxy_sum : xy.1.sum (fun _ e ↦ e) + xy.2.sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) := by
      rw [← finsupp_sum_add_rig, Finset.mem_antidiagonal.mp hxy]
    have hab_sum : ab.1 + ab.2 = d := Finset.mem_antidiagonal.mp hab
    by_cases h1 : xy.1.sum (fun _ e ↦ e) = ab.1
    · have h2 : xy.2.sum (fun _ e ↦ e) ≠ ab.2 := by omega
      simp [h1, h2]
    · simp [h1]

theorem homogPartBT_mul_vanish_right {σ : Type*} [DecidableEq σ] {N : ℕ}
    (P : MvPolynomial σ K) {Q : MvPolynomial σ K} (hQ : ∀ k < N, homogPartBT k Q = 0) :
    ∀ k < N, homogPartBT k (P * Q) = 0 := by
  intro k hk
  rw [homogPartBT_mul_eq_sum]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
  rw [hQ ab.2 (by omega), mul_zero]

theorem homogPartBT_mul_vanish_left {σ : Type*} [DecidableEq σ] {N : ℕ}
    {P : MvPolynomial σ K} (hP : ∀ k < N, homogPartBT k P = 0) (Q : MvPolynomial σ K) :
    ∀ k < N, homogPartBT k (P * Q) = 0 := by
  intro k hk
  rw [mul_comm]
  exact homogPartBT_mul_vanish_right Q hP k hk

/-- **Graded Unit Cancellation Lemma:** if `U` has nonzero constant term `U.coeff 0 ≠ 0` and
`U * Z` vanishes at all homogeneous orders `< N`, then `Z` vanishes at all homogeneous orders `< N`. -/
theorem homogPartBT_eq_zero_of_mul_unit_vanish {σ : Type*} [DecidableEq σ] {N : ℕ}
    {U Z : MvPolynomial σ K} (hU : U.coeff 0 ≠ 0)
    (hUZ : ∀ k < N, homogPartBT k (U * Z) = 0) :
    ∀ k < N, homogPartBT k Z = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have h0 := hUZ k hk
    rw [homogPartBT_mul_eq_sum] at h0
    rw [Finset.sum_eq_single (0, k)] at h0
    · rw [homogPartBT_zero_eq_C_rig] at h0
      have hmul := congrArg (fun p : MvPolynomial σ K ↦ C (U.coeff 0)⁻¹ * p) h0
      simp only [mul_zero, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hU, C_1, one_mul] at hmul
      exact hmul
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
      have hlt : ab.2 < k := by
        rcases ab with ⟨a, b⟩
        simp only [ne_eq, Prod.mk.injEq, not_and] at hne
        omega
      rw [ih ab.2 hlt (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hnot

private theorem coeff_X_pow_mul_of_deg0 {σ : Type*} [DecidableEq σ] {v : σ} {F : MvPolynomial σ K}
    (hF : F.degreeOf v = 0) (n : ℕ) (m : σ →₀ ℕ) :
    (X v ^ n * F).coeff m = if m v = n then F.coeff (m - Finsupp.single v n) else 0 := by
  classical
  have h1 : (X v ^ n * F) = monomial (Finsupp.single v n) (1 : K) * F := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have hF_zero (s : σ →₀ ℕ) (hsv : s v ≠ 0) : F.coeff s = 0 := by
    by_contra hne
    have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans_eq hF
    omega
  rw [h1, MvPolynomial.coeff_mul]
  by_cases hmv : m v = n
  · rw [ite_eq_left hmv]
    have hle : Finsupp.single v n ≤ m := by
      intro w
      by_cases hwv : w = v
      · subst hwv; simp [hmv]
      · simp [hwv]
    have hmem : (Finsupp.single v n, m - Finsupp.single v n) ∈ Finset.antidiagonal m :=
      Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle)
    rw [Finset.sum_eq_single (Finsupp.single v n, m - Finsupp.single v n)]
    · rw [coeff_monomial, ite_eq_left rfl, one_mul]
    · intro xy hxy hne
      rw [coeff_monomial]
      split_ifs with h1'
      · exfalso; apply hne
        have hsum : xy.1 + xy.2 = m := Finset.mem_antidiagonal.mp hxy
        rw [← h1'] at hsum
        have h2' : xy.2 = m - Finsupp.single v n := by
          rw [← hsum, add_tsub_cancel_left]
        exact Prod.ext h1'.symm h2'
      · simp
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hmv]
    refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    rw [coeff_monomial]
    split_ifs with h1'
    · have hsum : xy.1 + xy.2 = m := Finset.mem_antidiagonal.mp hxy
      have hv_ne : xy.2 v ≠ 0 := by
        have hval := congrArg (fun f : σ →₀ ℕ ↦ f v) hsum
        rw [Finsupp.add_apply, ← h1', Finsupp.single_eq_same] at hval
        omega
      rw [hF_zero xy.2 hv_ne, mul_zero]
    · simp

private theorem homogPartBT_affine_split_eq_zero {σ : Type*} [DecidableEq σ] {v : σ}
    {F0 F1 : MvPolynomial σ K} (h0 : F0.degreeOf v = 0) (h1 : F1.degreeOf v = 0)
    {k : ℕ} (hvan : homogPartBT k (F0 + X v * F1) = 0) :
    homogPartBT k F0 = 0 ∧ (∀ k', k = k' + 1 → homogPartBT k' F1 = 0) := by
  have h1_pow : X v * F1 = X v ^ 1 * F1 := by simp
  constructor
  · ext m
    rw [coeff_homogPartBT, coeff_zero_at_rig]
    split_ifs with hmd
    · by_cases hmv : m v = 0
      · have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff m) hvan
        rw [coeff_homogPartBT, ite_eq_left hmd, coeff_zero_at_rig, MvPolynomial.coeff_add, h1_pow,
          coeff_X_pow_mul_of_deg0 h1 1 m, ite_eq_right (by omega), add_zero] at hc
        exact hc
      · by_contra hne
        have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans_eq h0
        omega
    · rfl
  · intro k' hk'
    ext m
    rw [coeff_homogPartBT, coeff_zero_at_rig]
    split_ifs with hmd
    · by_cases hmv : m v = 0
      · let m1 : σ →₀ ℕ := m + Finsupp.single v 1
        have hm1_sum : m1.sum (fun _ e ↦ e) = k := by
          dsimp only [m1]
          rw [finsupp_sum_add_rig, Finsupp.sum_single_index rfl, hmd, hk']
        have hm1_v : m1 v = 1 := by simp [m1, hmv]
        have hF0_m1 : F0.coeff m1 = 0 := by
          by_contra hne
          have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans_eq h0
          omega
        have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff m1) hvan
        rw [coeff_homogPartBT, ite_eq_left hm1_sum, coeff_zero_at_rig, MvPolynomial.coeff_add,
          hF0_m1, zero_add, h1_pow, coeff_X_pow_mul_of_deg0 h1 1 m1, ite_eq_left hm1_v] at hc
        have hsub : m1 - Finsupp.single v 1 = m := add_tsub_cancel_right m (Finsupp.single v 1)
        rwa [hsub] at hc
      · by_contra hne
        have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans_eq h1
        omega
    · rfl

private theorem homogPartBT_quad_split_eq_zero {σ : Type*} [DecidableEq σ] {v : σ}
    {F0 F1 F2 : MvPolynomial σ K}
    (h0 : F0.degreeOf v = 0) (h1 : F1.degreeOf v = 0) (h2 : F2.degreeOf v = 0)
    {k : ℕ} (hvan : homogPartBT k (F0 + X v * F1 + X v ^ 2 * F2) = 0) :
    homogPartBT k F0 = 0 ∧ (∀ k', k = k' + 1 → homogPartBT k' F1 = 0) := by
  have h1_pow : X v * F1 = X v ^ 1 * F1 := by simp
  constructor
  · ext m
    rw [coeff_homogPartBT, coeff_zero_at_rig]
    split_ifs with hmd
    · by_cases hmv : m v = 0
      · have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff m) hvan
        rw [coeff_homogPartBT, ite_eq_left hmd, coeff_zero_at_rig, MvPolynomial.coeff_add,
          MvPolynomial.coeff_add, h1_pow, coeff_X_pow_mul_of_deg0 h1 1 m,
          coeff_X_pow_mul_of_deg0 h2 2 m, ite_eq_right (by omega), ite_eq_right (by omega),
          add_zero, add_zero] at hc
        exact hc
      · by_contra hne
        have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans_eq h0
        omega
    · rfl
  · intro k' hk'
    ext m
    rw [coeff_homogPartBT, coeff_zero_at_rig]
    split_ifs with hmd
    · by_cases hmv : m v = 0
      · let m1 : σ →₀ ℕ := m + Finsupp.single v 1
        have hm1_sum : m1.sum (fun _ e ↦ e) = k := by
          dsimp only [m1]
          rw [finsupp_sum_add_rig, Finsupp.sum_single_index rfl, hmd, hk']
        have hm1_v : m1 v = 1 := by simp [m1, hmv]
        have hF0_m1 : F0.coeff m1 = 0 := by
          by_contra hne
          have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans_eq h0
          omega
        have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff m1) hvan
        rw [coeff_homogPartBT, ite_eq_left hm1_sum, coeff_zero_at_rig, MvPolynomial.coeff_add,
          MvPolynomial.coeff_add, hF0_m1, zero_add, h1_pow, coeff_X_pow_mul_of_deg0 h1 1 m1,
          coeff_X_pow_mul_of_deg0 h2 2 m1, ite_eq_left hm1_v, ite_eq_right (by omega),
          add_zero] at hc
        have hsub : m1 - Finsupp.single v 1 = m := add_tsub_cancel_right m (Finsupp.single v 1)
        rwa [hsub] at hc
      · by_contra hne
        have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans_eq h1
        omega
    · rfl

private theorem degreeOf_homogPartBT_quad_le_one {σ : Type*} [DecidableEq σ] {v : σ}
    {F0 F1 F2 : MvPolynomial σ K}
    (h0 : F0.degreeOf v = 0) (h1 : F1.degreeOf v = 0) (h2 : F2.degreeOf v = 0)
    {r : ℕ} (hr : 2 ≤ r) (hF2 : homogPartBT (r - 2) F2 = 0) :
    (homogPartBT r (F0 + X v * F1 + X v ^ 2 * F2)).degreeOf v ≤ 1 := by
  classical
  have h1_pow : X v * F1 = X v ^ 1 * F1 := by simp
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (homogPartBT r (F0 + X v * F1 + X v ^ 2 * F2)).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_homogPartBT] at hne
  by_cases hmr : m.sum (fun _ e ↦ e) = r
  · rw [ite_eq_left hmr] at hne
    by_contra hgt
    have hge2 : 2 ≤ m v := by omega
    have hF0_m : F0.coeff m = 0 := by
      by_contra hne0
      have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne0)).trans_eq h0
      omega
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, hF0_m, zero_add, h1_pow,
      coeff_X_pow_mul_of_deg0 h1 1 m, ite_eq_right (by omega), zero_add,
      coeff_X_pow_mul_of_deg0 h2 2 m] at hne
    by_cases hmv2 : m v = 2
    · rw [ite_eq_left hmv2] at hne
      have hle2 : Finsupp.single v 2 ≤ m := by
        intro w
        by_cases hwv : w = v
        · subst hwv; simp [hmv2]
        · simp [hwv]
      have hsub_sum : (m - Finsupp.single v 2).sum (fun _ e ↦ e) = r - 2 := by
        have hadd := finsupp_sum_add_rig (Finsupp.single v 2) (m - Finsupp.single v 2)
        rw [add_tsub_cancel_of_le hle2, hmr, Finsupp.sum_single_index rfl] at hadd
        omega
      have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (m - Finsupp.single v 2)) hF2
      rw [coeff_homogPartBT, ite_eq_left hsub_sum, coeff_zero_at_rig] at hc
      exact hne hc
    · exact hne (ite_eq_right hmv2)
  · exact absurd (ite_eq_right hmr) hne

theorem degreeOf_shiftPolyBT_le {σ : Type*} [DecidableEq σ] (base : σ → K)
    (v : σ) (Q : MvPolynomial σ K) :
    (shiftPolyBT base Q).degreeOf v ≤ Q.degreeOf v := by
  classical
  unfold shiftPolyBT
  conv_lhs => rw [Q.as_sum]
  rw [eval₂_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  refine (degreeOf_prod_le v _ _).trans ?_
  have hle_sv : s v ≤ Q.degreeOf v := monomial_le_degreeOf v hs
  have hterm (w : σ) : ((X w + C (base w) : MvPolynomial σ K) ^ s w).degreeOf v ≤
      if w = v then s v else 0 := by
    refine (degreeOf_pow_le v _ _).trans ?_
    by_cases hwv : w = v
    · subst hwv
      have h1 : (X w + C (base w) : MvPolynomial σ K).degreeOf w ≤ 1 :=
        (degreeOf_add_le w _ _).trans (max_le (by rw [degreeOf_X, ite_eq_left rfl])
          (by rw [degreeOf_C]; omega))
      simpa using Nat.mul_le_mul_left (s w) h1
    · have h0 : (X w + C (base w) : MvPolynomial σ K).degreeOf v = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le
          (by rw [degreeOf_X, ite_eq_right (Ne.symm hwv)]) (by rw [degreeOf_C])))
      simp [hwv, h0]
  calc ∑ w ∈ s.support, ((X w + C (base w) : MvPolynomial σ K) ^ s w).degreeOf v
      ≤ ∑ w ∈ s.support, (if w = v then s v else 0) :=
        Finset.sum_le_sum fun w _ ↦ hterm w
    _ ≤ s v := by
        by_cases hv : v ∈ s.support
        · rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hne; simp [hne]
          · intro h; exact absurd hv h
        · rw [Finset.sum_eq_zero fun w hw ↦ by
            have hne : w ≠ v := fun h ↦ hv (h ▸ hw)
            simp [hne]]
          exact Nat.zero_le _
    _ ≤ Q.degreeOf v := hle_sv

theorem shiftPolyBT_botTopDisc (base : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
    shiftPolyBT base (botTopDisc P) =
      shiftPolyBT base (botTopC11 P) * shiftPolyBT base (botTopC00 P) -
      shiftPolyBT base (botTopC10 P) * shiftPolyBT base (botTopC01 P) := by
  unfold botTopDisc shiftPolyBT
  simp only [eval₂_sub, eval₂_mul]

private theorem degreeOf_mul_le_zero {σ : Type*} [DecidableEq σ] {v : σ}
    {P Q : MvPolynomial σ K} (hP : P.degreeOf v = 0) (hQ : Q.degreeOf v = 0) :
    (P * Q).degreeOf v = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_mul_le v P Q).trans (by rw [hP, hQ]))

private theorem degreeOf_add_le_zero {σ : Type*} [DecidableEq σ] {v : σ}
    {P Q : MvPolynomial σ K} (hP : P.degreeOf v = 0) (hQ : Q.degreeOf v = 0) :
    (P + Q).degreeOf v = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_add_le v P Q).trans (by rw [hP, hQ]; simp))

private theorem degreeOf_sub_le_zero {σ : Type*} [DecidableEq σ] {v : σ}
    {P Q : MvPolynomial σ K} (hP : P.degreeOf v = 0) (hQ : Q.degreeOf v = 0) :
    (P - Q).degreeOf v = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_sub_le v P Q).trans (by rw [hP, hQ]; simp))

/-! ### Section 1: Theorem Q — Universal `[v^2] D_r = 0` Multiaffine Discriminant Theorem -/

/-- **Theorem Q (Universal `[v^2] D_r = 0` Multiaffine Discriminant Theorem):**
Let `C₁₁, C₁₀, C₀₁, C₀₀` have degree `≤ 1` in `v`, with `C₁₁.coeff 0 ≠ 0`. If
`D := C₁₁ C₀₀ - C₁₀ C₀₁` vanishes at all orders `< r` (`2 ≤ r`), and there exists a `v`-free
polynomial `H` (`H.degreeOf v = 0`) such that `C₁₀ - C₁₁ H` vanishes at all orders `< r`, then
`(homogPartBT r D).degreeOf v ≤ 1` (i.e., `[v^2] D_r = 0` identically). -/
theorem theorem_Q_degreeOf_le_one {σ : Type*} [DecidableEq σ] {v : σ}
    {C11 C10 C01 C00 H : MvPolynomial σ K}
    (h11 : C11.degreeOf v ≤ 1) (h10 : C10.degreeOf v ≤ 1)
    (h01 : C01.degreeOf v ≤ 1) (h00 : C00.degreeOf v ≤ 1)
    (hC11_0 : C11.coeff 0 ≠ 0)
    {r : ℕ} (hr : 2 ≤ r)
    (hD_van : ∀ k < r, homogPartBT k (C11 * C00 - C10 * C01) = 0)
    (hH_v : H.degreeOf v = 0)
    (hH_van : ∀ k < r, homogPartBT k (C10 - C11 * H) = 0) :
    (homogPartBT r (C11 * C00 - C10 * C01)).degreeOf v ≤ 1 := by
  set U := killVarBT v C11
  set V := pderiv v C11
  set P := killVarBT v C10
  set Q := pderiv v C10
  set X0 := killVarBT v C01
  set Y := pderiv v C01
  set A := killVarBT v C00
  set B := pderiv v C00
  have hU_v : U.degreeOf v = 0 := degreeOf_killVarBT_self v C11
  have hV_v : V.degreeOf v = 0 := degreeOf_pderiv_self_eq_zero_bt h11
  have hP_v : P.degreeOf v = 0 := degreeOf_killVarBT_self v C10
  have hQ_v : Q.degreeOf v = 0 := degreeOf_pderiv_self_eq_zero_bt h10
  have hX0_v : X0.degreeOf v = 0 := degreeOf_killVarBT_self v C01
  have hY_v : Y.degreeOf v = 0 := degreeOf_pderiv_self_eq_zero_bt h01
  have hA_v : A.degreeOf v = 0 := degreeOf_killVarBT_self v C00
  have hB_v : B.degreeOf v = 0 := degreeOf_pderiv_self_eq_zero_bt h00
  have hU_0 : U.coeff 0 ≠ 0 := by
    simp [U, coeff_killVarBT, hC11_0]
  have hC11_eq : C11 = U + X v * V := eq_killVarBT_add_X_mul_pderiv h11
  have hC10_eq : C10 = P + X v * Q := eq_killVarBT_add_X_mul_pderiv h10
  have hC01_eq : C01 = X0 + X v * Y := eq_killVarBT_add_X_mul_pderiv h01
  have hC00_eq : C00 = A + X v * B := eq_killVarBT_add_X_mul_pderiv h00
  -- Step 1: C10 - C11 * H = (P - U * H) + X v * (Q - V * H)
  have hH_decomp : C10 - C11 * H = (P - U * H) + X v * (Q - V * H) := by
    rw [hC10_eq, hC11_eq]; ring
  have hPUH_v : (P - U * H).degreeOf v = 0 :=
    degreeOf_sub_le_zero hP_v (degreeOf_mul_le_zero hU_v hH_v)
  have hQVH_v : (Q - V * H).degreeOf v = 0 :=
    degreeOf_sub_le_zero hQ_v (degreeOf_mul_le_zero hV_v hH_v)
  have hPUH_van : ∀ k < r, homogPartBT k (P - U * H) = 0 := fun k hk ↦
    (homogPartBT_affine_split_eq_zero hPUH_v hQVH_v (hH_decomp ▸ hH_van k hk)).1
  have hQVH_van : ∀ k < r - 1, homogPartBT k (Q - V * H) = 0 := fun k hk ↦
    (homogPartBT_affine_split_eq_zero hPUH_v hQVH_v (hH_decomp ▸ hH_van (k + 1) (by omega))).2 k rfl
  -- Step 2: Expand D = D0 + X v * D1 + X v ^ 2 * D2
  set D0 := U * A - P * X0
  set D1 := U * B + V * A - P * Y - Q * X0
  set D2 := V * B - Q * Y
  have hD_decomp : C11 * C00 - C10 * C01 = D0 + X v * D1 + X v ^ 2 * D2 := by
    rw [hC11_eq, hC00_eq, hC10_eq, hC01_eq]; dsimp only [D0, D1, D2]; ring
  have hD0_v : D0.degreeOf v = 0 :=
    degreeOf_sub_le_zero (degreeOf_mul_le_zero hU_v hA_v) (degreeOf_mul_le_zero hP_v hX0_v)
  have hD1_v : D1.degreeOf v = 0 :=
    degreeOf_sub_le_zero
      (degreeOf_sub_le_zero
        (degreeOf_add_le_zero (degreeOf_mul_le_zero hU_v hB_v) (degreeOf_mul_le_zero hV_v hA_v))
        (degreeOf_mul_le_zero hP_v hY_v))
      (degreeOf_mul_le_zero hQ_v hX0_v)
  have hD2_v : D2.degreeOf v = 0 :=
    degreeOf_sub_le_zero (degreeOf_mul_le_zero hV_v hB_v) (degreeOf_mul_le_zero hQ_v hY_v)
  have hD0_van : ∀ k < r, homogPartBT k D0 = 0 := fun k hk ↦
    (homogPartBT_quad_split_eq_zero hD0_v hD1_v hD2_v (hD_decomp ▸ hD_van k hk)).1
  have hD1_van : ∀ k < r - 1, homogPartBT k D1 = 0 := fun k hk ↦
    (homogPartBT_quad_split_eq_zero hD0_v hD1_v hD2_v (hD_decomp ▸ hD_van (k + 1) (by omega))).2 k rfl
  -- Step 3: U * (A - H * X0) = D0 + (P - U * H) * X0 => A - H * X0 vanishes for k < r
  have hAHX_van : ∀ k < r, homogPartBT k (A - H * X0) = 0 := by
    refine homogPartBT_eq_zero_of_mul_unit_vanish hU_0 fun k hk ↦ ?_
    have hid : U * (A - H * X0) = D0 + (P - U * H) * X0 := by dsimp only [D0]; ring
    rw [hid, homogPartBT_add_rig, hD0_van k hk, homogPartBT_mul_vanish_left hPUH_van X0 k hk, add_zero]
  -- Step 4: U * (B - H * Y) = D1 - V * (A - H * X0) + (P - U * H) * Y + (Q - V * H) * X0
  have hBHY_van : ∀ k < r - 1, homogPartBT k (B - H * Y) = 0 := by
    refine homogPartBT_eq_zero_of_mul_unit_vanish hU_0 fun k hk ↦ ?_
    have hid : U * (B - H * Y) =
        D1 - V * (A - H * X0) + (P - U * H) * Y + (Q - V * H) * X0 := by
      dsimp only [D1]; ring
    rw [hid, homogPartBT_add_rig, homogPartBT_add_rig, homogPartBT_sub_rig,
      hD1_van k hk,
      homogPartBT_mul_vanish_right V (fun j hj ↦ hAHX_van j (by omega)) k hk,
      homogPartBT_mul_vanish_left (fun j hj ↦ hPUH_van j (by omega)) Y k hk,
      homogPartBT_mul_vanish_left hQVH_van X0 k hk]
    simp
  -- Step 5: D2 = V * (B - H * Y) - (Q - V * H) * Y vanishes for all k < r - 1, in particular k = r - 2!
  have hD2_rm2 : homogPartBT (r - 2) D2 = 0 := by
    have hid : D2 = V * (B - H * Y) - (Q - V * H) * Y := by dsimp only [D2]; ring
    rw [hid, homogPartBT_sub_rig,
      homogPartBT_mul_vanish_right V hBHY_van (r - 2) (by omega),
      homogPartBT_mul_vanish_left hQVH_van Y (r - 2) (by omega), sub_self]
  rw [hD_decomp]
  exact degreeOf_homogPartBT_quad_le_one hD0_v hD1_v hD2_v hr hD2_rm2

/-- **Theorem Q (Symmetric `C₀₁ / C₁₁` Direction):** if `C₀₁ - C₁₁ H` vanishes to order `< r` for
a `v`-free `H`, then `(homogPartBT r (C₁₁ C₀₀ - C₁₀ C₀₁)).degreeOf v ≤ 1`. -/
theorem theorem_Q_degreeOf_le_one_symm {σ : Type*} [DecidableEq σ] {v : σ}
    {C11 C10 C01 C00 H : MvPolynomial σ K}
    (h11 : C11.degreeOf v ≤ 1) (h10 : C10.degreeOf v ≤ 1)
    (h01 : C01.degreeOf v ≤ 1) (h00 : C00.degreeOf v ≤ 1)
    (hC11_0 : C11.coeff 0 ≠ 0)
    {r : ℕ} (hr : 2 ≤ r)
    (hD_van : ∀ k < r, homogPartBT k (C11 * C00 - C10 * C01) = 0)
    (hH_v : H.degreeOf v = 0)
    (hH_van : ∀ k < r, homogPartBT k (C01 - C11 * H) = 0) :
    (homogPartBT r (C11 * C00 - C10 * C01)).degreeOf v ≤ 1 := by
  have hcomm : C11 * C00 - C10 * C01 = C11 * C00 - C01 * C10 := by ring
  rw [hcomm] at hD_van ⊢
  exact theorem_Q_degreeOf_le_one h11 h01 h10 h00 hC11_0 hr hD_van hH_v hH_van

private theorem coeff_zero_shiftPolyBT_botTopC11 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (m : Fin 3 → K) :
    (shiftPolyBT (midProf m) (botTopC11 P)).coeff 0 = eval m (allDegAlpha P) := by
  rw [coeff_zero_eq_eval_zero_rig, eval_shiftPolyBT_rig]
  let x : Fin 4 → K := ![0, m 0, m 1, m 2]
  have hmid : midTriple x = m := by funext i; fin_cases i <;> rfl
  have hbt := botTopC11_deg_bot_top hMA
  have h1 : eval (fun v ↦ (0 : Vertex 4 → K) v + midProf m v) (botTopC11 P) =
      eval (splitProfX P x) (botTopC11 P) := by
    have heq_fn : (fun v ↦ (0 : Vertex 4 → K) v + midProf m v) = midProf m := by
      funext v; simp
    rw [heq_fn]
    have hstep1 : eval (midProf m) (botTopC11 P) =
        eval (update (midProf m) bot4V (splitProfX P x bot4V)) (botTopC11 P) :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hbt.1 fun w hw ↦ (update_of_ne hw _ _).symm
    have hstep2 : eval (update (midProf m) bot4V (splitProfX P x bot4V)) (botTopC11 P) =
        eval (splitProfX P x) (botTopC11 P) :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hbt.2 fun w hwt ↦ by
        by_cases hwb : w = bot4V
        · subst hwb; simp
        · rw [update_of_ne hwb, ← hmid, splitProfX_eq_midProf_of_ne P x hwb hwt]
    exact hstep1.trans hstep2
  rw [h1, eval_botTopC11_splitProfX hMA x, hmid]

/-- **Theorem Q Applied Directly to `botTopDisc P` (`C₁₀ / C₁₁` Direction):**
for any multiaffine `P`, base `m` with `eval m (allDegAlpha P) ≠ 0`, and `r ≥ 2`, if `botTopDisc P`
vanishes to order `< r` at `midProf m` and `shiftPolyBT (midProf m) (botTopC10 P)` agrees with
`shiftPolyBT (midProf m) (botTopC11 P) * H` to order `< r` for a `v`-free `H`, then
`(homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))).degreeOf v ≤ 1`. -/
theorem botTopDisc_homogPartBT_degreeOf_le_one_of_C10 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {m : Fin 3 → K} (hα : eval m (allDegAlpha P) ≠ 0)
    {r : ℕ} (hr : 2 ≤ r)
    (hD_van : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m) (botTopDisc P)) = 0)
    {v : Vertex 4} {H : MvPolynomial (Vertex 4) K} (hH_v : H.degreeOf v = 0)
    (hH_van : ∀ k < r, homogPartBT k
      (shiftPolyBT (midProf m) (botTopC10 P) - shiftPolyBT (midProf m) (botTopC11 P) * H) = 0) :
    (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))).degreeOf v ≤ 1 := by
  have hsh := shiftPolyBT_botTopDisc (midProf m) P
  rw [hsh] at hD_van ⊢
  refine theorem_Q_degreeOf_le_one ?_ ?_ ?_ ?_ ?_ hr hD_van hH_v hH_van
  · exact (degreeOf_shiftPolyBT_le _ v _).trans ((pderiv_degreeOf_le_bt bot4V v _).trans
      ((pderiv_degreeOf_le_bt top4V v P).trans (hMA v)))
  · exact (degreeOf_shiftPolyBT_le _ v _).trans ((pderiv_degreeOf_le_bt bot4V v _).trans
      ((degreeOf_killVarBT_le top4V v P).trans (hMA v)))
  · exact (degreeOf_shiftPolyBT_le _ v _).trans ((degreeOf_killVarBT_le bot4V v _).trans
      ((pderiv_degreeOf_le_bt top4V v P).trans (hMA v)))
  · exact (degreeOf_shiftPolyBT_le _ v _).trans ((degreeOf_killVarBT_le bot4V v _).trans
      ((degreeOf_killVarBT_le top4V v P).trans (hMA v)))
  · rw [coeff_zero_shiftPolyBT_botTopC11 hMA m]; exact hα

/-- **Theorem Q Applied Directly to `botTopDisc P` (`C₀₁ / C₁₁` Direction):**
symmetric specialization for `Φ = -C₀₁ / C₁₁`. -/
theorem botTopDisc_homogPartBT_degreeOf_le_one_of_C01 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {m : Fin 3 → K} (hα : eval m (allDegAlpha P) ≠ 0)
    {r : ℕ} (hr : 2 ≤ r)
    (hD_van : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m) (botTopDisc P)) = 0)
    {v : Vertex 4} {H : MvPolynomial (Vertex 4) K} (hH_v : H.degreeOf v = 0)
    (hH_van : ∀ k < r, homogPartBT k
      (shiftPolyBT (midProf m) (botTopC01 P) - shiftPolyBT (midProf m) (botTopC11 P) * H) = 0) :
    (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))).degreeOf v ≤ 1 := by
  have hsh := shiftPolyBT_botTopDisc (midProf m) P
  rw [hsh] at hD_van ⊢
  refine theorem_Q_degreeOf_le_one_symm ?_ ?_ ?_ ?_ ?_ hr hD_van hH_v hH_van
  · exact (degreeOf_shiftPolyBT_le _ v _).trans ((pderiv_degreeOf_le_bt bot4V v _).trans
      ((pderiv_degreeOf_le_bt top4V v P).trans (hMA v)))
  · exact (degreeOf_shiftPolyBT_le _ v _).trans ((pderiv_degreeOf_le_bt bot4V v _).trans
      ((degreeOf_killVarBT_le top4V v P).trans (hMA v)))
  · exact (degreeOf_shiftPolyBT_le _ v _).trans ((degreeOf_killVarBT_le bot4V v _).trans
      ((pderiv_degreeOf_le_bt top4V v P).trans (hMA v)))
  · exact (degreeOf_shiftPolyBT_le _ v _).trans ((degreeOf_killVarBT_le bot4V v _).trans
      ((degreeOf_killVarBT_le top4V v P).trans (hMA v)))
  · rw [coeff_zero_shiftPolyBT_botTopC11 hMA m]; exact hα

/-- **Contrapositive of Theorem Q (`C₀₁ / C₁₁`):** if `D_r` has degree `≥ 2` in `v`, then
`C₀₁ / C₁₁` CANNOT agree modulo `|w|^r` with any `v`-free polynomial `H`! -/
theorem theorem_Q_contrapositive_C01 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {m : Fin 3 → K} (hα : eval m (allDegAlpha P) ≠ 0)
    {r : ℕ} (hr : 2 ≤ r)
    (hD_van : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m) (botTopDisc P)) = 0)
    {v : Vertex 4}
    (hdeg2 : 2 ≤ (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))).degreeOf v) :
    ¬ ∃ H : MvPolynomial (Vertex 4) K, H.degreeOf v = 0 ∧
        ∀ k < r, homogPartBT k
          (shiftPolyBT (midProf m) (botTopC01 P) - shiftPolyBT (midProf m) (botTopC11 P) * H) = 0 := by
  rintro ⟨H, hHv, hHvan⟩
  have hle := botTopDisc_homogPartBT_degreeOf_le_one_of_C01 hMA hα hr hD_van hHv hHvan
  omega

/-- **Contrapositive of Theorem Q (`C₁₀ / C₁₁`):** if `D_r` has degree `≥ 2` in `v`, then
`C₁₀ / C₁₁` CANNOT agree modulo `|w|^r` with any `v`-free polynomial `H`! -/
theorem theorem_Q_contrapositive_C10 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {m : Fin 3 → K} (hα : eval m (allDegAlpha P) ≠ 0)
    {r : ℕ} (hr : 2 ≤ r)
    (hD_van : ∀ k < r, homogPartBT k (shiftPolyBT (midProf m) (botTopDisc P)) = 0)
    {v : Vertex 4}
    (hdeg2 : 2 ≤ (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc P))).degreeOf v) :
    ¬ ∃ H : MvPolynomial (Vertex 4) K, H.degreeOf v = 0 ∧
        ∀ k < r, homogPartBT k
          (shiftPolyBT (midProf m) (botTopC10 P) - shiftPolyBT (midProf m) (botTopC11 P) * H) = 0 := by
  rintro ⟨H, hHv, hHvan⟩
  have hle := botTopDisc_homogPartBT_degreeOf_le_one_of_C10 hMA hα hr hD_van hHv hHvan
  omega

/-! ### Section 2: Theorem M-1 — First Splitting Multiaffinity Theorem -/

/-- **Theorem M-1 (First Splitting Multiaffinity Theorem):**
Let `C₁₁, N` have degree `≤ 1` in `v` with `C₁₁.coeff 0 ≠ 0`. If `Φ` agrees with `N / C₁₁` through
order `d` (`∀ k ≤ d, homogPartBT k (N - C₁₁ * Φ) = 0`) and `N / C₁₁` is independent of `v` at all
orders `< d` (`∃ H, H.degreeOf v = 0 ∧ ∀ k < d, homogPartBT k (N - C₁₁ * H) = 0`), then
`(homogPartBT d Φ).degreeOf v ≤ 1`! -/
theorem theorem_M1_first_splitting_degreeOf_le_one {σ : Type*} [DecidableEq σ] {v : σ}
    {C11 N H Φ : MvPolynomial σ K}
    (h11 : C11.degreeOf v ≤ 1) (hN : N.degreeOf v ≤ 1)
    (hC11_0 : C11.coeff 0 ≠ 0) (hH_v : H.degreeOf v = 0)
    {d : ℕ}
    (hH_van : ∀ k < d, homogPartBT k (N - C11 * H) = 0)
    (hΦ_van : ∀ k ≤ d, homogPartBT k (N - C11 * Φ) = 0) :
    (homogPartBT d Φ).degreeOf v ≤ 1 := by
  -- Step 1: C11 * (Φ - H) = (N - C11 * H) - (N - C11 * Φ) vanishes for all k < d => Φ - H vanishes for k < d
  have hdiff_van : ∀ k < d, homogPartBT k (Φ - H) = 0 := by
    refine homogPartBT_eq_zero_of_mul_unit_vanish hC11_0 fun k hk ↦ ?_
    have hid : C11 * (Φ - H) = (N - C11 * H) - (N - C11 * Φ) := by ring
    rw [hid, homogPartBT_sub_rig, hH_van k hk, hΦ_van k (le_of_lt hk), sub_self]
  -- Step 2: At degree d, C (C11.coeff 0) * homogPartBT d (Φ - H) = homogPartBT d (N - C11 * H)
  have hd_eq : C (C11.coeff 0) * homogPartBT d (Φ - H) = homogPartBT d (N - C11 * H) := by
    have hid : C11 * (Φ - H) = (N - C11 * H) - (N - C11 * Φ) := by ring
    have h1 := congrArg (homogPartBT d) hid
    rw [homogPartBT_sub_rig, hΦ_van d le_rfl, sub_zero, homogPartBT_mul_eq_sum] at h1
    rw [Finset.sum_eq_single (0, d)] at h1
    · rwa [homogPartBT_zero_eq_C_rig] at h1
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = d := Finset.mem_antidiagonal.mp hab
      have hlt : ab.2 < d := by
        rcases ab with ⟨a, b⟩
        simp only [ne_eq, Prod.mk.injEq, not_and] at hne
        omega
      rw [hdiff_van ab.2 hlt, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) hnot
  -- Step 3: homogPartBT d (Φ - H) = C (C11.coeff 0)⁻¹ * homogPartBT d (N - C11 * H) has deg_v ≤ 1
  have hΦH_eq : homogPartBT d (Φ - H) = C (C11.coeff 0)⁻¹ * homogPartBT d (N - C11 * H) := by
    have hmul := congrArg (fun p : MvPolynomial σ K ↦ C (C11.coeff 0)⁻¹ * p) hd_eq
    simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hC11_0, C_1, one_mul] at hmul
    exact hmul
  have hNCH_deg : (N - C11 * H).degreeOf v ≤ 1 :=
    (degreeOf_sub_le v N (C11 * H)).trans (max_le hN
      ((degreeOf_mul_le v C11 H).trans (by rw [hH_v, add_zero]; exact h11)))
  have hΦH_deg : (homogPartBT d (Φ - H)).degreeOf v ≤ 1 := by
    rw [hΦH_eq]
    exact (degreeOf_mul_le v _ _).trans (by
      rw [degreeOf_C, zero_add]
      exact (degreeOf_homogPartBT_le d v _).trans hNCH_deg)
  have hHd_v : (homogPartBT d H).degreeOf v = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le d v H).trans_eq hH_v)
  have hsplit : homogPartBT d Φ = homogPartBT d (Φ - H) + homogPartBT d H := by
    rw [homogPartBT_sub_rig]; ring
  rw [hsplit]
  exact (degreeOf_add_le v _ _).trans (max_le hΦH_deg (by omega))

/-! ### Section 3: Theorem 3.1 — Exact Contiguity of All `~_d` & No Proportional Differences -/

/-- Exact 5-cube lower-face embedding `L_m : K[Vertex 4] →ₐ[K] K[Vertex 5]` sending
`X v ↦ X (Fin.insertNth m false v)`. -/
def lowFaceEmbed (m : Fin 5) : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 5) K :=
  MvPolynomial.rename (fun v : Vertex 4 ↦ (Fin.insertNth m false v : Vertex 5))

theorem ins_false_injective_rig (m : Fin 5) :
    Function.Injective (fun v : Vertex 4 ↦ (Fin.insertNth m false v : Vertex 5)) := by
  intro a b h
  have := congrArg (Fin.removeNth m) h
  simpa using this

/-- **Exact Contiguity (Vertex Level):** for `a < b < c`, `L_a(v) = L_c(v) → L_a(v) = L_b(v)`. -/
theorem ins_false_eq_mid_of_eq_ends (a b c : Fin 5) (hab : a < b) (hbc : b < c) (v : Vertex 4) :
    (Fin.insertNth a false v : Vertex 5) = Fin.insertNth c false v →
      (Fin.insertNth a false v : Vertex 5) = Fin.insertNth b false v := by
  revert a b c hab hbc v; decide

/-- Position weight `pos5 u := ∑_{i : u i = true} i` of a 5-cube vertex. -/
def pos5 (u : Vertex 5) : ℕ :=
  ∑ i : Fin 5, if u i = true then (i : ℕ) else 0

theorem pos5_ins_false_le (a b : Fin 5) (hab : a < b) (v : Vertex 4) :
    pos5 (Fin.insertNth b false v) ≤ pos5 (Fin.insertNth a false v) := by
  revert a b hab v; decide

theorem pos5_ins_false_eq_iff (a b : Fin 5) (hab : a < b) (v : Vertex 4) :
    pos5 (Fin.insertNth b false v) = pos5 (Fin.insertNth a false v) ↔
      (Fin.insertNth a false v : Vertex 5) = Fin.insertNth b false v := by
  revert a b hab v; decide

/-- Additive position weight on 5-cube monomials. -/
def monPos5 (s : Vertex 5 →₀ ℕ) : ℕ :=
  s.sum fun u e ↦ e * pos5 u

private def mapMon5 (m : Fin 5) (s : Vertex 4 →₀ ℕ) : Vertex 5 →₀ ℕ :=
  s.mapDomain (fun v : Vertex 4 ↦ (Fin.insertNth m false v : Vertex 5))

private theorem mapMon5_injective (m : Fin 5) : Function.Injective (mapMon5 m) :=
  Finsupp.mapDomain_injective (ins_false_injective_rig m)

private theorem coeff_lowFaceEmbed (m : Fin 5) (P : MvPolynomial (Vertex 4) K) (s : Vertex 4 →₀ ℕ) :
    (lowFaceEmbed (K := K) m P).coeff (mapMon5 m s) = P.coeff s := by
  classical
  unfold lowFaceEmbed mapMon5
  nth_rw 1 [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [rename_monomial, coeff_monomial]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      exact ite_eq_right (fun h ↦ hts (Finsupp.mapDomain_injective (ins_false_injective_rig m) h))
    · intro h; exact absurd hs h
  · have h0 : P.coeff s = 0 := Classical.not_not.mp (by simpa [mem_support_iff] using hs)
    rw [h0]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    refine ite_eq_right fun h ↦ ?_
    have hts : t = s := Finsupp.mapDomain_injective (ins_false_injective_rig m) h
    exact hs (hts ▸ ht)

private theorem coeff_lowFaceEmbed_eq_zero_of_not_mem (m : Fin 5) (P : MvPolynomial (Vertex 4) K)
    (M : Vertex 5 →₀ ℕ) (hnot : ∀ s ∈ P.support, mapMon5 m s ≠ M) :
    (lowFaceEmbed (K := K) m P).coeff M = 0 := by
  classical
  unfold lowFaceEmbed
  nth_rw 1 [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [rename_monomial, coeff_monomial]
  exact ite_eq_right (hnot s hs)

private theorem monPos5_mapMon5 (m : Fin 5) (s : Vertex 4 →₀ ℕ) :
    monPos5 (mapMon5 m s) = s.sum fun v e ↦ e * pos5 (Fin.insertNth m false v) := by
  unfold monPos5 mapMon5
  exact Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

private theorem monPos5_mapMon5_le (a b : Fin 5) (hab : a < b) (s : Vertex 4 →₀ ℕ) :
    monPos5 (mapMon5 b s) ≤ monPos5 (mapMon5 a s) := by
  rw [monPos5_mapMon5, monPos5_mapMon5]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  exact Nat.mul_le_mul_left (s v) (pos5_ins_false_le a b hab v)

private theorem monPos5_mapMon5_eq_iff (a b : Fin 5) (hab : a < b) (s : Vertex 4 →₀ ℕ) :
    monPos5 (mapMon5 b s) = monPos5 (mapMon5 a s) ↔ mapMon5 a s = mapMon5 b s := by
  constructor
  · intro heq
    rw [monPos5_mapMon5, monPos5_mapMon5] at heq
    have hall : ∀ v ∈ s.support,
        s v * pos5 (Fin.insertNth b false v) = s v * pos5 (Fin.insertNth a false v) := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨v₀, hv₀, hne⟩
      have hlt : s v₀ * pos5 (Fin.insertNth b false v₀) < s v₀ * pos5 (Fin.insertNth a false v₀) :=
        lt_of_le_of_ne (Nat.mul_le_mul_left _ (pos5_ins_false_le a b hab v₀)) hne
      have hsum_lt :
          ∑ v ∈ s.support, s v * pos5 (Fin.insertNth b false v) <
          ∑ v ∈ s.support, s v * pos5 (Fin.insertNth a false v) :=
        Finset.sum_lt_sum (fun v _ ↦ Nat.mul_le_mul_left _ (pos5_ins_false_le a b hab v)) ⟨v₀, hv₀, hlt⟩
      dsimp only [Finsupp.sum] at heq
      omega
    unfold mapMon5
    classical
    have hpt : ∀ v ∈ s.support,
        (Fin.insertNth a false v : Vertex 5) = Fin.insertNth b false v := fun v hv ↦ by
      have hsv : s v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hpos_eq : pos5 (Fin.insertNth b false v) = pos5 (Fin.insertNth a false v) :=
        Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hsv) (hall v hv)
      exact (pos5_ins_false_eq_iff a b hab v).mp hpos_eq
    rw [Finsupp.mapDomain, Finsupp.mapDomain]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    dsimp only
    rw [hpt v hv]
  · intro h; rw [h]

private theorem mapMon5_eq_mid_of_eq_ends (a b c : Fin 5) (hab : a < b) (hbc : b < c)
    (s : Vertex 4 →₀ ℕ) (h : mapMon5 a s = mapMon5 c s) :
    mapMon5 a s = mapMon5 b s := by
  have h1 := monPos5_mapMon5_le a b hab s
  have h2 := monPos5_mapMon5_le b c hbc s
  have h3 : monPos5 (mapMon5 c s) = monPos5 (mapMon5 a s) := by rw [h]
  exact (monPos5_mapMon5_eq_iff a b hab s).mp (by omega)

/-- **Exact Contiguity (Polynomial Level — All Degrees `d ≥ 1`):**
if `lowFaceEmbed a P = lowFaceEmbed c P` with `a < b < c`, then `lowFaceEmbed a P = lowFaceEmbed b P`! -/
theorem lowFaceEmbed_eq_mid_of_eq_ends {a b c : Fin 5} (hab : a < b) (hbc : b < c)
    {P : MvPolynomial (Vertex 4) K} (heq : lowFaceEmbed (K := K) a P = lowFaceEmbed (K := K) c P) :
    lowFaceEmbed (K := K) a P = lowFaceEmbed (K := K) b P := by
  classical
  have hall : ∀ s ∈ P.support, mapMon5 a s = mapMon5 c s := by
    by_contra hnot
    push Not at hnot
    let S : Finset (Vertex 4 →₀ ℕ) := P.support.filter fun s ↦ mapMon5 a s ≠ mapMon5 c s
    have hS : S.Nonempty := by
      rcases hnot with ⟨s, hs, hne⟩
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hne⟩⟩
    obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := Finset.exists_max_image S (fun s ↦ monPos5 (mapMon5 a s)) hS
    have hs₀_supp : s₀ ∈ P.support := (Finset.mem_filter.mp hs₀_mem).1
    have hs₀_ne : mapMon5 a s₀ ≠ mapMon5 c s₀ := (Finset.mem_filter.mp hs₀_mem).2
    have hc_zero : (lowFaceEmbed (K := K) c P).coeff (mapMon5 a s₀) = 0 := by
      refine coeff_lowFaceEmbed_eq_zero_of_not_mem c P (mapMon5 a s₀) fun s₁ hs₁ hhit ↦ ?_
      by_cases h1eq : mapMon5 a s₁ = mapMon5 c s₁
      · rw [← h1eq] at hhit
        exact hs₀_ne ((mapMon5_injective a hhit) ▸ h1eq)
      · have hs₁_S : s₁ ∈ S := Finset.mem_filter.mpr ⟨hs₁, h1eq⟩
        have hle := hs₀_max s₁ hs₁_S
        have hlt : monPos5 (mapMon5 c s₁) < monPos5 (mapMon5 a s₁) :=
          lt_of_le_of_ne (monPos5_mapMon5_le a c (hab.trans hbc) s₁)
            (fun h ↦ h1eq ((monPos5_mapMon5_eq_iff a c (hab.trans hbc) s₁).mp h))
        rw [hhit] at hlt
        omega
    have hc_eq := congrArg (fun p : MvPolynomial (Vertex 5) K ↦ p.coeff (mapMon5 a s₀)) heq
    rw [coeff_lowFaceEmbed, hc_zero] at hc_eq
    exact mem_support_iff.mp hs₀_supp hc_eq
  unfold lowFaceEmbed
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [rename_monomial, rename_monomial]
  exact congrArg (fun M ↦ monomial M (P.coeff s))
    (mapMon5_eq_mid_of_eq_ends a b c hab hbc s (hall s hs))

/-- **Theorem 3.1 (No Proportional Differences — All Degrees `d ≥ 1`):**
for any `a < b < c`, any `P : MvPolynomial (Vertex 4) K`, and any `lam : K`, if
`lowFaceEmbed c P - lowFaceEmbed a P = C lam * (lowFaceEmbed b P - lowFaceEmbed a P)`,
then either `lowFaceEmbed a P = lowFaceEmbed b P ∧ lowFaceEmbed b P = lowFaceEmbed c P` or `lam = 1`. -/
theorem no_proportional_differences {a b c : Fin 5} (hab : a < b) (hbc : b < c)
    (P : MvPolynomial (Vertex 4) K) (lam : K)
    (hprop : lowFaceEmbed (K := K) c P - lowFaceEmbed (K := K) a P =
      C lam * (lowFaceEmbed (K := K) b P - lowFaceEmbed (K := K) a P)) :
    (lowFaceEmbed (K := K) a P = lowFaceEmbed (K := K) b P ∧
      lowFaceEmbed (K := K) b P = lowFaceEmbed (K := K) c P) ∨ lam = 1 := by
  classical
  let S : Finset (Vertex 4 →₀ ℕ) :=
    P.support.filter fun s ↦ ¬ (mapMon5 a s = mapMon5 b s ∧ mapMon5 b s = mapMon5 c s)
  by_cases hS : S.Nonempty
  · obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := Finset.exists_max_image S (fun s ↦ monPos5 (mapMon5 a s)) hS
    have hs₀_supp : s₀ ∈ P.support := (Finset.mem_filter.mp hs₀_mem).1
    have hs₀_not : ¬ (mapMon5 a s₀ = mapMon5 b s₀ ∧ mapMon5 b s₀ = mapMon5 c s₀) :=
      (Finset.mem_filter.mp hs₀_mem).2
    have hcoeff_ne : P.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀_supp
    set M := mapMon5 a s₀
    have hc_c : (lowFaceEmbed (K := K) c P).coeff M = 0 := by
      refine coeff_lowFaceEmbed_eq_zero_of_not_mem c P M fun s₁ hs₁ hhit ↦ ?_
      by_cases h1eq : mapMon5 a s₁ = mapMon5 b s₁ ∧ mapMon5 b s₁ = mapMon5 c s₁
      · have h1ac : mapMon5 a s₁ = mapMon5 c s₁ := h1eq.1.trans h1eq.2
        rw [← h1ac] at hhit
        have hs_eq : s₁ = s₀ := mapMon5_injective a hhit
        subst hs_eq
        exact hs₀_not h1eq
      · have hs₁_S : s₁ ∈ S := Finset.mem_filter.mpr ⟨hs₁, h1eq⟩
        have hle := hs₀_max s₁ hs₁_S
        have h1ne : mapMon5 a s₁ ≠ mapMon5 c s₁ := fun heq ↦ by
          have hab' := mapMon5_eq_mid_of_eq_ends a b c hab hbc s₁ heq
          exact h1eq ⟨hab', hab'.symm.trans heq⟩
        have hlt : monPos5 (mapMon5 c s₁) < monPos5 (mapMon5 a s₁) :=
          lt_of_le_of_ne (monPos5_mapMon5_le a c (hab.trans hbc) s₁)
            (fun h ↦ h1ne ((monPos5_mapMon5_eq_iff a c (hab.trans hbc) s₁).mp h))
        rw [hhit] at hlt
        omega
    have hcoeff_eq := congrArg (fun p : MvPolynomial (Vertex 5) K ↦ p.coeff M) hprop
    rw [coeff_sub, coeff_C_mul, coeff_sub, coeff_lowFaceEmbed, hc_c] at hcoeff_eq
    by_cases hab0 : mapMon5 a s₀ = mapMon5 b s₀
    · have hb_eq : (lowFaceEmbed (K := K) b P).coeff M = P.coeff s₀ := by
        dsimp only [M]; rw [hab0, coeff_lowFaceEmbed]
      rw [hb_eq, sub_self, mul_zero, zero_sub, neg_eq_zero] at hcoeff_eq
      exact absurd hcoeff_eq hcoeff_ne
    · have hc_b : (lowFaceEmbed (K := K) b P).coeff M = 0 := by
        refine coeff_lowFaceEmbed_eq_zero_of_not_mem b P M fun s₁ hs₁ hhit ↦ ?_
        by_cases h1eq : mapMon5 a s₁ = mapMon5 b s₁ ∧ mapMon5 b s₁ = mapMon5 c s₁
        · rw [← h1eq.1] at hhit
          have hs_eq : s₁ = s₀ := mapMon5_injective a hhit
          subst hs_eq
          exact hs₀_not h1eq
        · have hs₁_S : s₁ ∈ S := Finset.mem_filter.mpr ⟨hs₁, h1eq⟩
          have hle := hs₀_max s₁ hs₁_S
          by_cases h1ab : mapMon5 a s₁ = mapMon5 b s₁
          · rw [← h1ab] at hhit
            exact hab0 ((mapMon5_injective a hhit) ▸ h1ab)
          · have hlt : monPos5 (mapMon5 b s₁) < monPos5 (mapMon5 a s₁) :=
              lt_of_le_of_ne (monPos5_mapMon5_le a b hab s₁)
                (fun h ↦ h1ab ((monPos5_mapMon5_eq_iff a b hab s₁).mp h))
            rw [hhit] at hlt
            omega
      rw [hc_b, zero_sub] at hcoeff_eq
      right
      have h1 : (lam - 1) * P.coeff s₀ = 0 := by linear_combination hcoeff_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hcoeff_ne)
  · left
    have hall : ∀ s ∈ P.support, mapMon5 a s = mapMon5 b s ∧ mapMon5 b s = mapMon5 c s := by
      intro s hs
      by_contra hnot
      exact hS ⟨s, Finset.mem_filter.mpr ⟨hs, hnot⟩⟩
    have hmap_eq (m₁ m₂ : Fin 5) (h : ∀ s ∈ P.support, mapMon5 m₁ s = mapMon5 m₂ s) :
        lowFaceEmbed (K := K) m₁ P = lowFaceEmbed (K := K) m₂ P := by
      unfold lowFaceEmbed
      conv_lhs => rw [P.as_sum]
      conv_rhs => rw [P.as_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [rename_monomial, rename_monomial]
      exact congrArg (fun M ↦ monomial M (P.coeff s)) (h s hs)
    exact ⟨hmap_eq a b (fun s hs ↦ (hall s hs).1), hmap_eq b c (fun s hs ↦ (hall s hs).2)⟩

/-! ### Section 4: Theorem S — `σ_{a, a+1}`-Antisymmetry Factor Theorem -/

/-- Involution on `Vertex 5` swapping adjacent coordinates `a.castSucc` and `a.succ`. -/
def swapAdj5 (a : Fin 4) (u : Vertex 5) : Vertex 5 :=
  u ∘ Equiv.swap a.castSucc a.succ

theorem swapAdj5_involutive (a : Fin 4) : Function.Involutive (swapAdj5 a) := by
  intro u; funext i; simp [swapAdj5]

theorem swapAdj5_ins_false_castSucc (a : Fin 4) (v : Vertex 4) :
    swapAdj5 a (Fin.insertNth a.castSucc false v) = Fin.insertNth a.succ false v := by
  revert a v; decide

theorem swapAdj5_ins_false_succ (a : Fin 4) (v : Vertex 4) :
    swapAdj5 a (Fin.insertNth a.succ false v) = Fin.insertNth a.castSucc false v := by
  revert a v; decide

/-- Algebra involution on `MvPolynomial (Vertex 5) K` swapping coordinates `a.castSucc ↔ a.succ`. -/
def swapAdjPoly5 (a : Fin 4) : MvPolynomial (Vertex 5) K →ₐ[K] MvPolynomial (Vertex 5) K :=
  MvPolynomial.rename (swapAdj5 a)

theorem swapAdjPoly5_involutive (a : Fin 4) (F : MvPolynomial (Vertex 5) K) :
    swapAdjPoly5 a (swapAdjPoly5 a F) = F := by
  unfold swapAdjPoly5
  rw [rename_rename]
  have hid : swapAdj5 a ∘ swapAdj5 a = id := funext (swapAdj5_involutive a)
  rw [hid, rename_id]
  rfl

theorem swapAdjPoly5_lowFaceEmbed_castSucc (a : Fin 4) (P : MvPolynomial (Vertex 4) K) :
    swapAdjPoly5 a (lowFaceEmbed (K := K) a.castSucc P) = lowFaceEmbed (K := K) a.succ P := by
  unfold swapAdjPoly5 lowFaceEmbed
  rw [rename_rename]
  have hfn : swapAdj5 a ∘ (fun v : Vertex 4 ↦ (Fin.insertNth a.castSucc false v : Vertex 5)) =
      (fun v : Vertex 4 ↦ (Fin.insertNth a.succ false v : Vertex 5)) :=
    funext (swapAdj5_ins_false_castSucc a)
  rw [hfn]

theorem swapAdjPoly5_lowFaceEmbed_succ (a : Fin 4) (P : MvPolynomial (Vertex 4) K) :
    swapAdjPoly5 a (lowFaceEmbed (K := K) a.succ P) = lowFaceEmbed (K := K) a.castSucc P := by
  unfold swapAdjPoly5 lowFaceEmbed
  rw [rename_rename]
  have hfn : swapAdj5 a ∘ (fun v : Vertex 4 ↦ (Fin.insertNth a.succ false v : Vertex 5)) =
      (fun v : Vertex 4 ↦ (Fin.insertNth a.castSucc false v : Vertex 5)) :=
    funext (swapAdj5_ins_false_succ a)
  rw [hfn]

theorem swapAdjPoly5_sub_eq_neg (a : Fin 4) (P : MvPolynomial (Vertex 4) K) :
    swapAdjPoly5 a (lowFaceEmbed (K := K) a.castSucc P - lowFaceEmbed (K := K) a.succ P) =
      -(lowFaceEmbed (K := K) a.castSucc P - lowFaceEmbed (K := K) a.succ P) := by
  rw [map_sub, swapAdjPoly5_lowFaceEmbed_castSucc, swapAdjPoly5_lowFaceEmbed_succ]
  ring

private theorem swapAdjPoly5_totalDegree (a : Fin 4) (F : MvPolynomial (Vertex 5) K) :
    (swapAdjPoly5 a F).totalDegree = F.totalDegree := by
  have hle (G : MvPolynomial (Vertex 5) K) : (swapAdjPoly5 a G).totalDegree ≤ G.totalDegree :=
    totalDegree_rename_le (swapAdj5 a) G
  refine le_antisymm (hle F) ?_
  have h2 := hle (swapAdjPoly5 a F)
  rwa [swapAdjPoly5_involutive] at h2

private theorem irreducible_swapAdjPoly5 {a : Fin 4} {p : MvPolynomial (Vertex 5) K}
    (hp : Irreducible p) : Irreducible (swapAdjPoly5 a p) := by
  refine ⟨fun hu ↦ hp.not_isUnit ?_, fun x y hxy ↦ ?_⟩
  · have h := hu.map (swapAdjPoly5 a).toRingHom
    rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, swapAdjPoly5_involutive] at h
  · have h1 := congrArg (swapAdjPoly5 a) hxy
    rw [swapAdjPoly5_involutive, map_mul] at h1
    rcases hp.isUnit_or_isUnit h1 with hx | hy
    · left
      have h := hx.map (swapAdjPoly5 a).toRingHom
      rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, swapAdjPoly5_involutive] at h
    · right
      have h := hy.map (swapAdjPoly5 a).toRingHom
      rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, swapAdjPoly5_involutive] at h

private theorem irreducible_totalDegree_pos {σ : Type*} {p : MvPolynomial σ K}
    (hp : Irreducible p) : 1 ≤ p.totalDegree := by
  by_contra hlt
  have h0 : p.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  have hc_ne : p.coeff 0 ≠ 0 := fun hc0 ↦ hp.ne_zero (by rw [h0, hc0, C_0])
  exact hp.not_isUnit (h0 ▸ (Ne.isUnit hc_ne).map C)

private theorem swapAdjPoly5_C (a : Fin 4) (c : K) :
    swapAdjPoly5 (K := K) a (C c) = C c :=
  rename_C (swapAdj5 a) c

private theorem assoc_of_dvd_irr_rig {R : Type*} [CommRing R] {a b : R}
    (hb : Irreducible b) (hna : ¬ IsUnit a) (hdvd : a ∣ b) : Associated a b := by
  obtain ⟨u, hu⟩ := hdvd
  rcases hb.isUnit_or_isUnit hu with ha | hu_unit
  · exact False.elim (hna ha)
  · exact ⟨hu_unit.unit, hu.symm⟩

private theorem swapAdjPoly5_eq_pos_or_neg_of_associated {a : Fin 4}
    {p : MvPolynomial (Vertex 5) K} (hp : p ≠ 0) (hass : Associated (swapAdjPoly5 a p) p) :
    swapAdjPoly5 a p = p ∨ swapAdjPoly5 a p = -p := by
  rcases hass.symm with ⟨u, hu⟩
  have hu_unit : IsUnit (u : MvPolynomial (Vertex 5) K) := u.isUnit
  rcases isUnit_iff_eq_C_of_isReduced.mp hu_unit with ⟨c, _, hc⟩
  have h1 : swapAdjPoly5 a p = C c * p := by
    rw [← hu, hc, mul_comm]
  have h2 := congrArg (swapAdjPoly5 a) h1
  rw [swapAdjPoly5_involutive, map_mul, swapAdjPoly5_C, h1, ← mul_assoc, ← C_mul] at h2
  have hsq : C (c * c - 1) * p = 0 := by
    rw [C_sub, C_1, sub_mul, one_mul]
    linear_combination -h2
  have hc2 : c * c - 1 = 0 := by
    rcases mul_eq_zero.mp hsq with hC0 | hp0
    · exact C_injective _ _ (hC0.trans C_0.symm)
    · exact absurd hp0 hp
  have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hc2
  rcases mul_eq_zero.mp hfac with hm | hp1
  · left; have hc1 : c = 1 := sub_eq_zero.mp hm; rw [h1, hc1, C_1, one_mul]
  · right; have hcm : c = -1 := eq_neg_of_add_eq_zero_left hp1; rw [h1, hcm, C_neg, C_1, neg_one_mul]

/-- **Theorem S (UFD Factor Extraction):** over a characteristic-`0` field `K`, every nonzero
`σ_{a, a+1}`-antisymmetric polynomial `F` admits an irreducible `σ_{a, a+1}`-antisymmetric factor `q`. -/
theorem exists_irreducible_antisym_factor [CharZero K] {a : Fin 4}
    {F : MvPolynomial (Vertex 5) K} (hF : F ≠ 0) (hanti : swapAdjPoly5 a F = -F) :
    ∃ q : MvPolynomial (Vertex 5) K, Irreducible q ∧ q ∣ F ∧ swapAdjPoly5 a q = -q := by
  classical
  suffices h : ∀ n : ℕ, ∀ F : MvPolynomial (Vertex 5) K,
      F.totalDegree ≤ n → F ≠ 0 → swapAdjPoly5 a F = -F →
      ∃ q : MvPolynomial (Vertex 5) K, Irreducible q ∧ q ∣ F ∧ swapAdjPoly5 a q = -q from
    h F.totalDegree F le_rfl hF hanti
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F hdeg hF hanti
    have hnot_unit : ¬ IsUnit F := by
      intro hu
      rcases isUnit_iff_eq_C_of_isReduced.mp hu with ⟨c, _, hFc⟩
      rw [hFc, swapAdjPoly5_C] at hanti
      have h2c : (2 : K) * c = 0 := by
        have := C_injective _ _ (show C (c + c) = C (0 : K) by
          rw [C_add, C_0]; linear_combination hanti)
        linear_combination this
      have hc0 : c = 0 := (mul_eq_zero.mp h2c).resolve_left two_ne_zero
      exact hF (by rw [hFc, hc0, C_0])
    have hfac_ne : UniqueFactorizationMonoid.factors F ≠ 0 := by
      intro h0
      have hprod := UniqueFactorizationMonoid.factors_prod hF
      rw [h0, Multiset.prod_zero] at hprod
      exact hnot_unit (associated_one_iff_isUnit.mp hprod.symm)
    obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hfac_ne
    have hp_irr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp_mem
    have hp_dvd : p ∣ F :=
      (Multiset.dvd_prod hp_mem).trans (UniqueFactorizationMonoid.factors_prod hF).dvd
    have hp_pos : 1 ≤ p.totalDegree := irreducible_totalDegree_pos hp_irr
    have hsp_irr : Irreducible (swapAdjPoly5 a p) := irreducible_swapAdjPoly5 hp_irr
    have hsp_dvd : swapAdjPoly5 a p ∣ F := by
      rcases hp_dvd with ⟨G, hG⟩
      refine ⟨-swapAdjPoly5 a G, ?_⟩
      have h1 := congrArg (swapAdjPoly5 a) hG
      rw [hanti, map_mul] at h1
      linear_combination -h1
    by_cases hass : Associated (swapAdjPoly5 a p) p
    · rcases swapAdjPoly5_eq_pos_or_neg_of_associated hp_irr.ne_zero hass with hpos | hneg
      · rcases hp_dvd with ⟨G, hG⟩
        have hG_ne : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hF)
        have hG_anti : swapAdjPoly5 a G = -G := by
          have h1 := congrArg (swapAdjPoly5 a) hG
          rw [hanti, map_mul, hpos, hG] at h1
          have h2 : p * (swapAdjPoly5 a G + G) = 0 := by linear_combination -h1
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h2).resolve_left hp_irr.ne_zero)
        have hG_deg : G.totalDegree < n := by
          have hd := totalDegree_mul_of_isDomain hp_irr.ne_zero hG_ne
          rw [← hG] at hd; omega
        obtain ⟨q, hq_irr, hq_dvd, hq_anti⟩ := ih G.totalDegree hG_deg G le_rfl hG_ne hG_anti
        exact ⟨q, hq_irr, hq_dvd.trans ⟨p, by rw [hG, mul_comm]⟩, hq_anti⟩
      · exact ⟨p, hp_irr, hp_dvd, hneg⟩
    · rcases hp_dvd with ⟨G₁, hG₁⟩
      have hsp_dvd_G₁ : swapAdjPoly5 a p ∣ G₁ := by
        have hdvd_mul : swapAdjPoly5 a p ∣ p * G₁ := hG₁ ▸ hsp_dvd
        rcases hsp_irr.prime.dvd_or_dvd hdvd_mul with hsp_p | hsp_G₁
        · exfalso
          exact hass (assoc_of_dvd_irr_rig hp_irr hsp_irr.not_isUnit hsp_p)
        · exact hsp_G₁
      rcases hsp_dvd_G₁ with ⟨G, hG⟩
      have hF_fac : F = (p * swapAdjPoly5 a p) * G := by rw [hG₁, hG]; ring
      have hG_ne : G ≠ 0 := right_ne_zero_of_mul (hF_fac ▸ hF)
      have hps_ne : p * swapAdjPoly5 a p ≠ 0 := mul_ne_zero hp_irr.ne_zero hsp_irr.ne_zero
      have hG_anti : swapAdjPoly5 a G = -G := by
        have h1 := congrArg (swapAdjPoly5 a) hF_fac
        rw [hanti, map_mul, map_mul, swapAdjPoly5_involutive, hF_fac] at h1
        have h2 : (p * swapAdjPoly5 a p) * (swapAdjPoly5 a G + G) = 0 := by linear_combination -h1
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h2).resolve_left hps_ne)
      have hG_deg : G.totalDegree < n := by
        have hd1 := totalDegree_mul_of_isDomain hps_ne hG_ne
        have hd2 := totalDegree_mul_of_isDomain hp_irr.ne_zero hsp_irr.ne_zero
        rw [← hF_fac] at hd1; omega
      obtain ⟨q, hq_irr, hq_dvd, hq_anti⟩ := ih G.totalDegree hG_deg G le_rfl hG_ne hG_anti
      exact ⟨q, hq_irr, hq_dvd.trans ⟨p * swapAdjPoly5 a p, by rw [hF_fac, mul_comm]⟩, hq_anti⟩

private theorem degreeOf_lowFaceEmbed_eq_zero_of_true (m : Fin 5)
    (D : MvPolynomial (Vertex 4) K) {u : Vertex 5} (hu : u m = true) :
    (lowFaceEmbed (K := K) m D).degreeOf u = 0 := by
  classical
  unfold lowFaceEmbed
  rw [degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
  have hne : (rename (fun v : Vertex 4 ↦ (Fin.insertNth m false v : Vertex 5)) D).coeff s ≠ 0 :=
    mem_support_iff.mp hs
  by_contra hpos
  have hnot : ∀ t ∈ D.support, mapMon5 m t ≠ s := by
    intro t _ heq
    have hval := congrArg (fun f : Vertex 5 →₀ ℕ ↦ f u) heq
    have h0 : mapMon5 m t u = 0 := by
      unfold mapMon5
      refine Finsupp.mapDomain_of_notMem_range t u ?_
      rintro ⟨v, hv⟩
      have hbit := congrArg (fun f : Vertex 5 ↦ f m) hv
      simp [hu] at hbit
    omega
  exact hne (coeff_lowFaceEmbed_eq_zero_of_not_mem m D s hnot)

private theorem degreeOf_swapAdjPoly5 (a : Fin 4) (q : MvPolynomial (Vertex 5) K) (u : Vertex 5) :
    (swapAdjPoly5 a q).degreeOf (swapAdj5 a u) = q.degreeOf u := by
  have hle (G : MvPolynomial (Vertex 5) K) (w : Vertex 5) :
      (swapAdjPoly5 a G).degreeOf (swapAdj5 a w) ≤ G.degreeOf w := by
    classical
    unfold swapAdjPoly5
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ ?_
    have hne : (rename (swapAdj5 a) G).coeff s ≠ 0 := mem_support_iff.mp hs
    have hinv := swapAdj5_involutive a
    have hinj := hinv.injective
    have hc : (rename (swapAdj5 a) G).coeff s = G.coeff (s.mapDomain (swapAdj5 a)) := by
      have h1 : ∀ t : Vertex 5 →₀ ℕ,
          t.mapDomain (swapAdj5 a) = s ↔ t = s.mapDomain (swapAdj5 a) := fun t ↦ by
        constructor <;> intro h
        · have := congrArg (Finsupp.mapDomain (swapAdj5 a)) h
          rw [← Finsupp.mapDomain_comp, show swapAdj5 a ∘ swapAdj5 a = id from funext hinv,
            Finsupp.mapDomain_id] at this; exact this
        · rw [h, ← Finsupp.mapDomain_comp, show swapAdj5 a ∘ swapAdj5 a = id from funext hinv,
            Finsupp.mapDomain_id]
      nth_rw 1 [G.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      simp_rw [rename_monomial, coeff_monomial]
      by_cases hmem : s.mapDomain (swapAdj5 a) ∈ G.support
      · rw [Finset.sum_eq_single (s.mapDomain (swapAdj5 a))]
        · exact ite_eq_left ((h1 _).mpr rfl)
        · intro t _ hne'; exact ite_eq_right (fun h ↦ hne' ((h1 t).mp h))
        · intro h; exact absurd hmem h
      · rw [show G.coeff (s.mapDomain (swapAdj5 a)) = 0 from
          Classical.not_not.mp (by simpa [mem_support_iff] using hmem)]
        exact Finset.sum_eq_zero fun t ht ↦ ite_eq_right (fun h ↦ hmem ((h1 t).mp h ▸ ht))
    rw [hc] at hne
    have hval : (s.mapDomain (swapAdj5 a)) w = s (swapAdj5 a w) := by
      have := Finsupp.mapDomain_apply_of_injective hinj s (swapAdj5 a w)
      rwa [hinv w] at this
    rw [← hval]
    exact monomial_le_degreeOf w (mem_support_iff.mpr hne)
  refine le_antisymm (hle q u) ?_
  have h2 := hle (swapAdjPoly5 a q) (swapAdj5 a u)
  rw [swapAdjPoly5_involutive, swapAdj5_involutive] at h2
  exact h2

/-- **Theorem S (Non-Divisibility Corollary):** no nonzero `σ_{a, a+1}`-antisymmetric polynomial `q`
can divide `lowFaceEmbed a.castSucc D` or `lowFaceEmbed a.succ D` for any nonzero `D`! -/
theorem antisym_not_dvd_lowFaceEmbed [CharZero K] {a : Fin 4}
    {q : MvPolynomial (Vertex 5) K} (hq_ne : q ≠ 0) (hanti : swapAdjPoly5 a q = -q)
    {D : MvPolynomial (Vertex 4) K} (hD : D ≠ 0) :
    ¬ (q ∣ lowFaceEmbed (K := K) a.castSucc D) ∧ ¬ (q ∣ lowFaceEmbed (K := K) a.succ D) := by
  have hkill : ∀ (m : Fin 5), m = a.castSucc ∨ m = a.succ → ¬ (q ∣ lowFaceEmbed (K := K) m D) := by
    intro m hm ⟨R, hR⟩
    have hEmb_ne : lowFaceEmbed (K := K) m D ≠ 0 := by
      intro h0
      exact hD (MvPolynomial.rename_injective _ (ins_false_injective_rig m) (h0.trans (map_zero _).symm))
    have hR_ne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hEmb_ne)
    have hdeg_m : ∀ u : Vertex 5, u m = true → q.degreeOf u = 0 := fun u hu ↦ by
      have h0 := degreeOf_lowFaceEmbed_eq_zero_of_true m D hu
      rw [hR, degreeOf_mul_eq hq_ne hR_ne] at h0
      omega
    have hdeg_both : ∀ u : Vertex 5, u a.castSucc = true ∨ u a.succ = true → q.degreeOf u = 0 := by
      intro u hu
      have hswap_deg : ∀ w : Vertex 5, q.degreeOf (swapAdj5 a w) = q.degreeOf w := fun w ↦ by
        have h := degreeOf_swapAdjPoly5 a q w
        rwa [hanti, degreeOf_neg] at h
      rcases hm with rfl | rfl
      · rcases hu with h1 | h2
        · exact hdeg_m u h1
        · rw [← hswap_deg u]
          exact hdeg_m (swapAdj5 a u) (by simp [swapAdj5, h2])
      · rcases hu with h1 | h2
        · rw [← hswap_deg u]
          exact hdeg_m (swapAdj5 a u) (by simp [swapAdj5, h1])
        · exact hdeg_m u h2
    -- Every variable appearing in q has u a.castSucc = false and u a.succ = false, so swapAdj5 a fixes it!
    have hfix : swapAdjPoly5 a q = q := by
      unfold swapAdjPoly5
      conv_lhs => rw [q.as_sum]
      conv_rhs => rw [q.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [rename_monomial]
      refine congrArg (fun M ↦ monomial M (q.coeff s)) ?_
      have hpt : ∀ u ∈ s.support, swapAdj5 a u = u := fun u hu ↦ by
        have hdeg_pos : q.degreeOf u ≠ 0 := by
          have hle := monomial_le_degreeOf u hs
          have hsu : s u ≠ 0 := Finsupp.mem_support_iff.mp hu
          omega
        have hc0 : u a.castSucc = false := by
          cases h : u a.castSucc
          · rfl
          · exact absurd (hdeg_both u (Or.inl h)) hdeg_pos
        have hs0 : u a.succ = false := by
          cases h : u a.succ
          · rfl
          · exact absurd (hdeg_both u (Or.inr h)) hdeg_pos
        funext i
        unfold swapAdj5
        simp only [Function.comp_apply]
        by_cases h1 : i = a.castSucc
        · subst h1; simp [hc0, hs0]
        · by_cases h2 : i = a.succ
          · subst h2; simp [hc0, hs0]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      ext u
      have hinv := swapAdj5_involutive a
      have hval := Finsupp.mapDomain_apply_of_injective hinv.injective s (swapAdj5 a u)
      rw [hinv u] at hval
      rw [hval]
      by_cases hu : u ∈ s.support
      · rw [hpt u hu]
      · by_cases hsu : swapAdj5 a u ∈ s.support
        · have hfix_su := hpt (swapAdj5 a u) hsu
          rw [hinv u] at hfix_su
          exact absurd (hfix_su ▸ hsu) hu
        · have h1 : s (swapAdj5 a u) = 0 :=
            Classical.not_not.mp (by simpa [Finsupp.mem_support_iff] using hsu)
          have h2 : s u = 0 :=
            Classical.not_not.mp (by simpa [Finsupp.mem_support_iff] using hu)
          rw [h1, h2]
    have h2C : C (2 : K) * q = 0 := by
      have h2 : C (2 : K) = (1 + 1 : MvPolynomial (Vertex 5) K) := by
        rw [show (2 : K) = 1 + 1 by ring, C_add, C_1]
      rw [h2]; linear_combination hanti - hfix
    exact hq_ne ((mul_eq_zero.mp h2C).resolve_left (fun h0 ↦
      (two_ne_zero : (2 : K) ≠ 0) (C_injective _ _ (h0.trans C_0.symm))))
  exact ⟨hkill a.castSucc (Or.inl rfl), hkill a.succ (Or.inr rfl)⟩

/-- **Theorem S (Bundled Form):** for any `ψ, D : MvPolynomial (Vertex 4) K` with
`lowFaceEmbed a.castSucc ψ - lowFaceEmbed a.succ ψ ≠ 0` and `D ≠ 0`, there exists an irreducible
factor `q` of `lowFaceEmbed a.castSucc ψ - lowFaceEmbed a.succ ψ` that divides neither
`lowFaceEmbed a.castSucc D` nor `lowFaceEmbed a.succ D`! -/
theorem theorem_S_antisym_factor_not_dvd [CharZero K] (a : Fin 4)
    {ψ D : MvPolynomial (Vertex 4) K}
    (hψ : lowFaceEmbed (K := K) a.castSucc ψ - lowFaceEmbed (K := K) a.succ ψ ≠ 0)
    (hD : D ≠ 0) :
    ∃ q : MvPolynomial (Vertex 5) K,
      Irreducible q ∧
      q ∣ (lowFaceEmbed (K := K) a.castSucc ψ - lowFaceEmbed (K := K) a.succ ψ) ∧
      swapAdjPoly5 a q = -q ∧
      ¬ (q ∣ lowFaceEmbed (K := K) a.castSucc D) ∧
      ¬ (q ∣ lowFaceEmbed (K := K) a.succ D) := by
  obtain ⟨q, hq_irr, hq_dvd, hq_anti⟩ :=
    exists_irreducible_antisym_factor hψ (swapAdjPoly5_sub_eq_neg a ψ)
  have hnd := antisym_not_dvd_lowFaceEmbed hq_irr.ne_zero hq_anti hD
  exact ⟨q, hq_irr, hq_dvd, hq_anti, hnd.1, hnd.2⟩

/-! ### Section 5: Theorem P (Pair-Invariance Rigidity) & Theorem 3.2 (Rank-3 Support on `{2, 3, 4}`) -/

private theorem degreeOf_lowFaceEmbed_self (m : Fin 5) (D : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (lowFaceEmbed (K := K) m D).degreeOf (Fin.insertNth m false v) = D.degreeOf v := by
  classical
  have hinj := ins_false_injective_rig m
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun M hM ↦ ?_
    have hne : (lowFaceEmbed (K := K) m D).coeff M ≠ 0 := mem_support_iff.mp hM
    have hex : ∃ s ∈ D.support, mapMon5 m s = M := by
      by_contra hnot; push Not at hnot
      exact hne (coeff_lowFaceEmbed_eq_zero_of_not_mem m D M hnot)
    rcases hex with ⟨s, hs, rfl⟩
    have hval : mapMon5 m s (Fin.insertNth m false v) = s v :=
      Finsupp.mapDomain_apply_of_injective hinj s v
    rw [hval]
    exact Finset.le_sup (f := fun t : Vertex 4 →₀ ℕ ↦ t v) hs
  · refine Finset.sup_le fun s hs ↦ ?_
    have hM_mem : mapMon5 m s ∈ (lowFaceEmbed (K := K) m D).support := by
      rw [mem_support_iff, coeff_lowFaceEmbed]
      exact mem_support_iff.mp hs
    have hval : mapMon5 m s (Fin.insertNth m false v) = s v :=
      Finsupp.mapDomain_apply_of_injective hinj s v
    rw [← hval]
    exact Finset.le_sup (f := fun M : Vertex 5 →₀ ℕ ↦ M (Fin.insertNth m false v)) hM_mem

private theorem ins_false_castSucc_succ_eq_true (q : Fin 4) (v : Vertex 4) (hv : v q = true) :
    (Fin.insertNth q.castSucc false v : Vertex 5) q.succ = true := by
  revert q v hv; decide

/-- **Scaled Pair-Invariance Coordinate-Killing Lemma:** for ANY scalar `c : K`,
`lowFaceEmbed q.castSucc D = C c * lowFaceEmbed q.succ D` forces `D.degreeOf v = 0` for every
vertex `v` with `v q = true`! -/
theorem degreeOf_eq_zero_of_lowFaceEmbed_castSucc_eq_mul_succ {q : Fin 4}
    {D : MvPolynomial (Vertex 4) K} {c : K}
    (heq : lowFaceEmbed (K := K) q.castSucc D = C c * lowFaceEmbed (K := K) q.succ D)
    {v : Vertex 4} (hv : v q = true) :
    D.degreeOf v = 0 := by
  rw [← degreeOf_lowFaceEmbed_self q.castSucc D v, heq]
  refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
  rw [degreeOf_C, zero_add]
  exact (degreeOf_lowFaceEmbed_eq_zero_of_true q.succ D
    (ins_false_castSucc_succ_eq_true q v hv)).le

private theorem dual_pair_exact_four_vertices (jR jQ : Fin 4) (hne : jR ≠ jQ) :
    ∃ (u₁ w₁ w₂ u₃ : Vertex 4),
      w₁ ≠ w₂ ∧
      Cube.weight u₁ = 1 ∧ Cube.weight w₁ = 2 ∧ Cube.weight w₂ = 2 ∧ Cube.weight u₃ = 3 ∧
      w₁ jR = false ∧ w₂ jR = false ∧ w₁ jQ = true ∧ w₂ jQ = true ∧
      ∀ v : Vertex 4, v ≠ bot4V → v ≠ top4V → v jR = false → v jQ = true →
        v = u₁ ∨ v = w₁ ∨ v = w₂ ∨ v = u₃ := by
  fin_cases jR <;> fin_cases jQ
  · exact absurd rfl hne
  · exact ⟨singV 1, pairV 1 2, pairV 1 3, lagW3 0, by decide⟩
  · exact ⟨singV 2, pairV 2 1, pairV 2 3, lagW3 0, by decide⟩
  · exact ⟨singV 3, pairV 3 1, pairV 3 2, lagW3 0, by decide⟩
  · exact ⟨singV 0, pairV 0 2, pairV 0 3, lagW3 1, by decide⟩
  · exact absurd rfl hne
  · exact ⟨singV 2, pairV 2 0, pairV 2 3, lagW3 1, by decide⟩
  · exact ⟨singV 3, pairV 3 0, pairV 3 2, lagW3 1, by decide⟩
  · exact ⟨singV 0, pairV 0 1, pairV 0 3, lagW3 2, by decide⟩
  · exact ⟨singV 1, pairV 1 0, pairV 1 3, lagW3 2, by decide⟩
  · exact absurd rfl hne
  · exact ⟨singV 3, pairV 3 0, pairV 3 1, lagW3 2, by decide⟩
  · exact ⟨singV 0, pairV 0 1, pairV 0 2, lagW3 3, by decide⟩
  · exact ⟨singV 1, pairV 1 0, pairV 1 2, lagW3 3, by decide⟩
  · exact ⟨singV 2, pairV 2 0, pairV 2 1, lagW3 3, by decide⟩
  · exact absurd rfl hne

private theorem degreeOf_X_sub_X_pow {σ : Type*} [DecidableEq σ] {w₁ w₂ : σ} (hne : w₁ ≠ w₂) :
    ∀ r : ℕ, ((X w₁ - X w₂ : MvPolynomial σ K) ^ r).degreeOf w₁ = r := by
  have hbase_ne : (X w₁ - X w₂ : MvPolynomial σ K) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (Finsupp.single w₁ 1)) h0
    rw [coeff_sub, coeff_X, coeff_X, coeff_zero_at_rig, ite_eq_left rfl,
      ite_eq_right (fun h ↦ hne ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp h).symm)] at hc
    simp at hc
  have hbase_deg : (X w₁ - X w₂ : MvPolynomial σ K).degreeOf w₁ = 1 := by
    refine le_antisymm ?_ ?_
    · exact (degreeOf_sub_le w₁ _ _).trans (max_le (by rw [degreeOf_X, ite_eq_left rfl])
        (by rw [degreeOf_X, ite_eq_right hne]; omega))
    · have hmem : Finsupp.single w₁ 1 ∈ (X w₁ - X w₂ : MvPolynomial σ K).support := by
        rw [mem_support_iff, coeff_sub, coeff_X, coeff_X, ite_eq_left rfl,
          ite_eq_right (fun h ↦ hne ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp h).symm)]
        simp
      have hle := monomial_le_degreeOf w₁ hmem
      simpa using hle
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, degreeOf_mul_eq (pow_ne_zero r hbase_ne) hbase_ne, ih, hbase_deg]

private theorem degreeOf_C_mul_pow_eq {σ : Type*} [DecidableEq σ] {c : K} (hc : c ≠ 0)
    {ℓ : MvPolynomial σ K} {v : σ} (hdeg : ℓ.degreeOf v = 1) (r : ℕ) :
    (C c * ℓ ^ r).degreeOf v = r := by
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by rw [h0, degreeOf_zero] at hdeg; omega
  have hpow : ∀ n : ℕ, (ℓ ^ n).degreeOf v = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, degreeOf_mul_eq (pow_ne_zero n hℓ_ne) hℓ_ne, ih, hdeg]
  rw [degreeOf_mul_eq (fun h0 ↦ hc (C_injective _ _ (h0.trans C_0.symm))) (pow_ne_zero r hℓ_ne),
    degreeOf_C, zero_add, hpow r]

private theorem degreeOf_rename_vertexComplement_rig (F : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (rename vertexComplement F).degreeOf (vertexComplement v) = F.degreeOf v := by
  have hinv : Function.Involutive (vertexComplement : Vertex 4 → Vertex 4) := by
    intro w; funext i; simp [vertexComplement]
  have hinj := hinv.injective
  have hle (G : MvPolynomial (Vertex 4) K) (u : Vertex 4) :
      (rename vertexComplement G).degreeOf (vertexComplement u) ≤ G.degreeOf u := by
    classical
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun s hs ↦ ?_
    have hne : (rename vertexComplement G).coeff s ≠ 0 := mem_support_iff.mp hs
    have hc : (rename vertexComplement G).coeff s = G.coeff (s.mapDomain vertexComplement) := by
      have h1 : ∀ t : Vertex 4 →₀ ℕ,
          t.mapDomain vertexComplement = s ↔ t = s.mapDomain vertexComplement := fun t ↦ by
        constructor <;> intro h
        · have := congrArg (Finsupp.mapDomain vertexComplement) h
          rw [← Finsupp.mapDomain_comp, show vertexComplement ∘ vertexComplement = id from funext hinv,
            Finsupp.mapDomain_id] at this; exact this
        · rw [h, ← Finsupp.mapDomain_comp, show vertexComplement ∘ vertexComplement = id from funext hinv,
            Finsupp.mapDomain_id]
      nth_rw 1 [G.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      simp_rw [rename_monomial, coeff_monomial]
      by_cases hmem : s.mapDomain vertexComplement ∈ G.support
      · rw [Finset.sum_eq_single (s.mapDomain vertexComplement)]
        · exact ite_eq_left ((h1 _).mpr rfl)
        · intro t _ hne'; exact ite_eq_right (fun h ↦ hne' ((h1 t).mp h))
        · intro h; exact absurd hmem h
      · rw [show G.coeff (s.mapDomain vertexComplement) = 0 from
          Classical.not_not.mp (by simpa [mem_support_iff] using hmem)]
        exact Finset.sum_eq_zero fun t ht ↦ ite_eq_right (fun h ↦ hmem ((h1 t).mp h ▸ ht))
    rw [hc] at hne
    have hval : (s.mapDomain vertexComplement) u = s (vertexComplement u) := by
      have := Finsupp.mapDomain_apply_of_injective hinj s (vertexComplement u)
      rwa [hinv u] at this
    rw [← hval]
    exact monomial_le_degreeOf u (mem_support_iff.mpr hne)
  refine le_antisymm (hle F v) ?_
  have h2 := hle (rename vertexComplement F) (vertexComplement v)
  rw [rename_rename, show vertexComplement ∘ vertexComplement = id from funext hinv,
    rename_id, AlgHom.id_apply, hinv v] at h2
  exact h2

/-- **Theorem P (All-Degree Pair-Invariance Rigidity):**
Let `D : MvPolynomial (Vertex 4) K` (`[CharZero K]`) be nonzero, homogeneous of degree `r ≥ 1`,
`bot4V, top4V`-free, `midProf`-translation-invariant, with `∀ v, D.degreeOf v ≤ 2`.
If `D` satisfies pair-invariance at `jR` (`lowFaceEmbed jR.castSucc D = C λR * lowFaceEmbed jR.succ D`)
AND its `vertexComplement` dual satisfies pair-invariance at `jQ`, then:
1. `jR ≠ jQ`,
2. `r ≤ 2` (in particular, **`3 ≤ r → False`**!), and
3. `D = C c * (X w₁ - X w₂)^r` (`c ≠ 0`) for the unique two `W₂`-vertices `w₁, w₂` with
   `w_i jR = false ∧ w_i jQ = true`! -/
theorem theorem_P_pair_invariance_rigidity [CharZero K]
    {D : MvPolynomial (Vertex 4) K} {r : ℕ} (hr : 1 ≤ r)
    (hD_ne : D ≠ 0) (hD_hom : D.IsHomogeneous r)
    (hD_bot : D.degreeOf bot4V = 0) (hD_top : D.degreeOf top4V = 0)
    (hD_deg2 : ∀ v : Vertex 4, D.degreeOf v ≤ 2)
    (hD_trans : ∀ (Δ : Fin 3 → K) (w : Vertex 4 → K),
      eval (fun v ↦ w v + midProf Δ v) D = eval w D)
    {jR jQ : Fin 4} {lamR lamQ : K}
    (hR : lowFaceEmbed (K := K) jR.castSucc D = C lamR * lowFaceEmbed (K := K) jR.succ D)
    (hQ : lowFaceEmbed (K := K) jQ.castSucc (rename vertexComplement D) =
      C lamQ * lowFaceEmbed (K := K) jQ.succ (rename vertexComplement D)) :
    jR ≠ jQ ∧ r ≤ 2 ∧
      ∃ (w₁ w₂ : Vertex 4) (c : K),
        w₁ ≠ w₂ ∧ Cube.weight w₁ = 2 ∧ Cube.weight w₂ = 2 ∧
        w₁ jR = false ∧ w₂ jR = false ∧ w₁ jQ = true ∧ w₂ jQ = true ∧
        c ≠ 0 ∧ D = C c * (X w₁ - X w₂) ^ r := by
  have hkillR : ∀ v : Vertex 4, v jR = true → D.degreeOf v = 0 := fun v hv ↦
    degreeOf_eq_zero_of_lowFaceEmbed_castSucc_eq_mul_succ hR hv
  have hkillQ : ∀ v : Vertex 4, v jQ = false → D.degreeOf v = 0 := fun v hv ↦ by
    have hcomp : (vertexComplement v) jQ = true := by simp [vertexComplement, hv]
    have h0 := degreeOf_eq_zero_of_lowFaceEmbed_castSucc_eq_mul_succ hQ hcomp
    rwa [degreeOf_rename_vertexComplement_rig] at h0
  have hne : jR ≠ jQ := by
    intro heq
    subst heq
    have hD_all0 : ∀ v : Vertex 4, D.degreeOf v = 0 := fun v ↦ by
      cases hv : v jR
      · exact hkillQ v hv
      · exact hkillR v hv
    have htd : D.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
      refine Nat.le_of_eq (Finset.sum_eq_zero fun v _ ↦ ?_)
      exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hs).trans_eq (hD_all0 v))
    have hC := totalDegree_eq_zero_iff_eq_C.mp htd
    have h0 : D.coeff 0 = 0 := by
      by_contra hne0
      have hsum := hD_hom hne0
      simp [Finsupp.weight_apply] at hsum
      omega
    exact hD_ne (by rw [hC, h0, C_0])
  obtain ⟨u₁, w₁, w₂, u₃, hw_ne, hu₁_wt, hw₁_wt, hw₂_wt, hu₃_wt,
      hw₁R, hw₂R, hw₁Q, hw₂Q, hcover⟩ := dual_pair_exact_four_vertices jR jQ hne
  have hD_out : ∀ v : Vertex 4, v ≠ u₁ → v ≠ w₁ → v ≠ w₂ → v ≠ u₃ → D.degreeOf v = 0 := by
    intro v h1 h2 h3 h4
    by_cases hb : v = bot4V
    · subst hb; exact hD_bot
    · by_cases ht : v = top4V
      · subst ht; exact hD_top
      · cases hvR : v jR
        · cases hvQ : v jQ
          · exact hkillQ v hvQ
          · rcases hcover v hb ht hvR hvQ with rfl | rfl | rfl | rfl
            · exact absurd rfl h1
            · exact absurd rfl h2
            · exact absurd rfl h3
            · exact absurd rfl h4
        · exact hkillR v hvR
  let c : K := eval (fun v ↦ if v = w₁ then (1 : K) else 0) D
  have hD_eq : D = C c * (X w₁ - X w₂) ^ r := by
    refine MvPolynomial.funext fun y ↦ ?_
    let Δ : Fin 3 → K := ![-y u₁, -y w₂, -y u₃]
    have htr := (hD_trans Δ y).symm
    have hev_eq :
        eval (fun v ↦ y v + midProf Δ v) D =
        eval (fun v ↦ if v = w₁ then y w₁ - y w₂ else 0) D := by
      rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hv : v = u₁ ∨ v = w₁ ∨ v = w₂ ∨ v = u₃
      · rcases hv with rfl | rfl | rfl | rfl
        · have hwf : weightFin5 v = 1 := Fin.ext (by simp [weightFin5, hu₁_wt])
          have hne1 : v ≠ w₁ := fun h ↦ by rw [h, hw₁_wt] at hu₁_wt; omega
          simp [midProf, hwf, Δ, hne1]
        · have hwf : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, hw₁_wt])
          simp [midProf, hwf, Δ, sub_eq_add_neg]
        · have hwf : weightFin5 v = 2 := Fin.ext (by simp [weightFin5, hw₂_wt])
          simp [midProf, hwf, Δ, hw_ne.symm]
        · have hwf : weightFin5 v = 3 := Fin.ext (by simp [weightFin5, hu₃_wt])
          have hne3 : v ≠ w₁ := fun h ↦ by rw [h, hw₁_wt] at hu₃_wt; omega
          simp [midProf, hwf, Δ, hne3]
      · push Not at hv
        have hle := (monomial_le_degreeOf v hs).trans_eq (hD_out v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2)
        rw [Nat.eq_zero_of_le_zero hle]; simp
    have hhom_ev :
        eval (fun v ↦ if v = w₁ then y w₁ - y w₂ else 0) D =
        c * (y w₁ - y w₂) ^ r := by
      dsimp only [c]
      conv_lhs => rw [D.as_sum]
      conv_rhs => rw [D.as_sum]
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hdeg_s : ∑ v : Vertex 4, s v = r := by
        have h1 := hD_hom (MvPolynomial.mem_support_iff.mp hs)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
      simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hfac : (∏ v : Vertex 4, (if v = w₁ then y w₁ - y w₂ else 0) ^ s v) =
          (∏ v : Vertex 4, (if v = w₁ then (1 : K) else 0) ^ s v) * (y w₁ - y w₂) ^ r := by
        rw [← hdeg_s, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hv : v = w₁ <;> simp [hv, ← mul_pow]
      rw [hfac]; ring
    rw [htr, hev_eq, hhom_ev]
    simp [map_mul, map_pow, map_sub, eval_C, eval_X]
  have hc_ne : c ≠ 0 := by
    intro hc0
    exact hD_ne (by rw [hD_eq, hc0, C_0, zero_mul])
  have hr_le : r ≤ 2 := by
    have hdw := hD_deg2 w₁
    rw [hD_eq, degreeOf_mul_eq (fun h0 ↦ hc_ne (C_injective _ _ (h0.trans C_0.symm)))
      (pow_ne_zero r (by
        intro h0
        have := degreeOf_X_sub_X_pow (K := K) hw_ne 1
        rw [pow_one, h0, degreeOf_zero] at this; omega)),
      degreeOf_C, zero_add, degreeOf_X_sub_X_pow hw_ne r] at hdw
    exact hdw
  exact ⟨hne, hr_le, w₁, w₂, c, hw_ne, hw₁_wt, hw₂_wt, hw₁R, hw₂R, hw₁Q, hw₂Q, hc_ne, hD_eq⟩

/-! #### Theorem 3.2 (Algebraic Backbone of Rank-3 Rigidity on `{2, 3, 4}`) -/

/-- **Private-Variable Disjointness on `{2, 3, 4}`:** for every vertex `v` with
`v 2 = true ∧ v 3 = true` (the exact 3 mid-vertices `a₀ = w2V 0`, `g₀ = lagW3 0`, `g₁ = lagW3 1`),
the three 5-cube images `L₂(v), L₃(v), L₄(v)` are strictly private to their respective faces. -/
theorem ins_false_234_private {v : Vertex 4} (hv2 : v 2 = true) (hv3 : v 3 = true)
    {i j : Fin 5} (hi : i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4) (hij : i ≠ j)
    (w : Vertex 4) :
    (Fin.insertNth i false v : Vertex 5) ≠ Fin.insertNth j false w := by
  revert v hv2 hv3 i j hi hj hij w; decide

private theorem ins_false_234_private_bit {v : Vertex 4} (hv2 : v 2 = true) (hv3 : v 3 = true)
    {i j : Fin 5} (hi : i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4) (hij : i ≠ j) :
    (Fin.insertNth i false v : Vertex 5) j = true := by
  revert v hv2 hv3 i j hi hj hij; decide

/-- If `D.degreeOf v ≠ 0` for any `v` with `v 2 = true ∧ v 3 = true`, then `L₂(D), L₃(D), L₄(D)`
each possess a strictly private 5-cube variable `u_i = Fin.insertNth i false v` of positive degree
that does not appear in either of the other two faces! -/
theorem lowFaceEmbed_234_private_degreeOf {D : MvPolynomial (Vertex 4) K}
    {v : Vertex 4} (hv2 : v 2 = true) (hv3 : v 3 = true)
    {i j : Fin 5} (hi : i = 2 ∨ i = 3 ∨ i = 4) (hj : j = 2 ∨ j = 3 ∨ j = 4) (hij : i ≠ j) :
    (lowFaceEmbed (K := K) i D).degreeOf (Fin.insertNth i false v) = D.degreeOf v ∧
    (lowFaceEmbed (K := K) j D).degreeOf (Fin.insertNth i false v) = 0 := by
  constructor
  · exact degreeOf_lowFaceEmbed_self i D v
  · exact degreeOf_lowFaceEmbed_eq_zero_of_true j D
      (ins_false_234_private_bit hv2 hv3 hi hj hij)

private theorem lowFaceEmbed_234_syzygy_typeA (u w : Vertex 4)
    (h1 : (Fin.insertNth (4 : Fin 5) false u : Vertex 5) = Fin.insertNth (3 : Fin 5) false u)
    (h2 : (Fin.insertNth (4 : Fin 5) false w : Vertex 5) = Fin.insertNth (2 : Fin 5) false u)
    (h3 : (Fin.insertNth (3 : Fin 5) false w : Vertex 5) = Fin.insertNth (2 : Fin 5) false w) :
    lowFaceEmbed (K := K) 4 (X u - X w) =
      lowFaceEmbed (K := K) 3 (X u - X w) - lowFaceEmbed (K := K) 2 (X u - X w) := by
  simp only [lowFaceEmbed, map_sub, rename_X]
  rw [h1, h2, h3]; ring

private theorem lowFaceEmbed_234_syzygy_typeB (u w : Vertex 4)
    (h1 : (Fin.insertNth (4 : Fin 5) false u : Vertex 5) = Fin.insertNth (2 : Fin 5) false w)
    (h2 : (Fin.insertNth (4 : Fin 5) false w : Vertex 5) = Fin.insertNth (3 : Fin 5) false w)
    (h3 : (Fin.insertNth (3 : Fin 5) false u : Vertex 5) = Fin.insertNth (2 : Fin 5) false u) :
    lowFaceEmbed (K := K) 4 (X u - X w) =
      lowFaceEmbed (K := K) 3 (X u - X w) - lowFaceEmbed (K := K) 2 (X u - X w) := by
  simp only [lowFaceEmbed, map_sub, rename_X]
  rw [h1, h2, h3]; ring

/-- **Exact 3-Term Syzygy Identity on `{2, 3, 4}`:** for each of the four difference pairs
`(c₂, c₃)`, `(a₁, a₂)`, `(a₃, a₄)`, `(g₂, g₃)`, `L₄(X u - X w) = L₃(X u - X w) - L₂(X u - X w)`. -/
theorem lowFaceEmbed_234_three_term_syzygy :
    ∀ p ∈ ([ (singV 2, singV 3),
             (pairV 1 3, pairV 1 2),
             (pairV 0 3, pairV 0 2),
             (lagW3 2, lagW3 3) ] : List (Vertex 4 × Vertex 4)),
      lowFaceEmbed (K := K) 4 (X p.1 - X p.2) =
        lowFaceEmbed (K := K) 3 (X p.1 - X p.2) - lowFaceEmbed (K := K) 2 (X p.1 - X p.2) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact lowFaceEmbed_234_syzygy_typeA (singV 2) (singV 3) (by decide) (by decide) (by decide)
  · exact lowFaceEmbed_234_syzygy_typeB (pairV 1 3) (pairV 1 2) (by decide) (by decide) (by decide)
  · exact lowFaceEmbed_234_syzygy_typeB (pairV 0 3) (pairV 0 2) (by decide) (by decide) (by decide)
  · exact lowFaceEmbed_234_syzygy_typeB (lagW3 2) (lagW3 3) (by decide) (by decide) (by decide)

/-- **No `r ≥ 3` Power of a Nonconstant Linear Form:** if `3 ≤ r`, `D ≠ 0`, `∀ v, D.degreeOf v ≤ 2`,
and `ℓ` has `ℓ.degreeOf v = 1` for some `v`, then `D ≠ C c * ℓ ^ r`. -/
theorem not_C_mul_pow_of_degreeOf_le_two {σ : Type*} [DecidableEq σ]
    {D ℓ : MvPolynomial σ K} {r : ℕ} (hr : 3 ≤ r) (hD_ne : D ≠ 0)
    (hD_deg2 : ∀ v : σ, D.degreeOf v ≤ 2) {v : σ} (hℓ : ℓ.degreeOf v = 1) (c : K) :
    D ≠ C c * ℓ ^ r := by
  intro heq
  have hc_ne : c ≠ 0 := fun hc0 ↦ hD_ne (by rw [heq, hc0, C_0, zero_mul])
  have hd := hD_deg2 v
  rw [heq, degreeOf_C_mul_pow_eq hc_ne hℓ r] at hd
  omega

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
